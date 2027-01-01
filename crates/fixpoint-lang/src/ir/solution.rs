//! The solutions of the kvars as expressions of the arena ([`Task::solutions`]).
//!
//! The solution of a cut kvar is the conjunction of its candidates: the bodies of qualifiers, over the kvar's parameters
//! instead of the qualifier's. That of an eliminated kvar is the disjunction of its cubes:
//!
//! ```text
//! (or (exists (x..) (and guards.. (= z t)..)) ..)
//! ```
//!
//! A variable that an argument `t` of the cube's head is becomes the parameter `z` itself, rather than being
//! quantified and equated to it, and a variable that the cube doesn't mention isn't quantified.
//!
//! The solution of an eliminated kvar may have free variables: those of the `forall`s above its scope. And it may apply
//! other kvars, with [`NodeKind::KVar`], so the solutions together are linear in the size of the constraint. Such an
//! application may be under an `exists` that binds a free variable of the solution of the kvar it applies, so it says
//! what each of them stands for.
//!
//! Only leaves are renamed, so the subexpressions of a solution that mention nothing renamed are those of the task. The
//! nodes that only the solution has, such as its conjunctions, are written nowhere: their span is empty, at 0.

use std::{fmt, iter};

use fixpoint_core::{
    AcyclicSolution, Candidate, Constraint, Cube, KVarApp, KVarId, Lang as _, Outcome, Pred,
    Solution,
};
use fixpoint_data_structures::IndexVec;
use indexmap::IndexSet;
use rustc_hash::{FxBuildHasher, FxHashMap};

use super::{Arena, ExprId, Lit, LocalVar, NodeKind, Qualifier, Sort, Task, VarId};
use crate::symbol::Symbol;
use crate::syntax::{Quantifier, Span};

#[cfg(test)]
mod tests;

/// The solution of a kvar, as an expression over its parameters.
#[derive(Debug)]
pub struct KVarSolution {
    /// The parameters of the kvar, named `z0`, `z1`.. by position, since a kvar's declaration doesn't name them. Their
    /// sorts are those of the declaration, which may mention the kvar's sort parameters; those of an eliminated kvar are
    /// at its only instance. Unlike those of other local variables they may be polymorphic, but then `body` doesn't
    /// mention them.
    pub params: Vec<LocalVar>,
    /// The solution, a Boolean. The parameters are bound in it, the last innermost.
    pub body: ExprId,
}

impl KVarSolution {
    /// The body, written in the syntax of the source. The bound variables are numbered: the parameters are `z0`, `z1`.., and
    /// those bound in the body go on from there. The free variables have the names they have in the source, even if it
    /// uses a name for several of them, or for something called `z0` too.
    ///
    /// The applications of kvars are written as in constraints, followed by what the free variables of the kvar's solution
    /// stand for if they are bound here, as in `($k z0)[x := z1]`.
    pub fn display<'a>(&'a self, arena: &'a Arena) -> impl fmt::Display + 'a {
        arena.display_numbered(self.body, self.params.len())
    }
}

/// The free variables of an expression, in the order they are first mentioned.
type FreeVars = IndexSet<VarId, FxBuildHasher>;

impl Task {
    /// Builds the solution of each kvar found by `outcome`, which must be the outcome of this task. Adds their nodes to
    /// the arena.
    ///
    /// It is `None` for an eliminated kvar whose solution can't be written as an expression: one that quantifies over a
    /// variable of a polymorphic sort, or equates a parameter of a polymorphic sort to an argument.
    pub fn solutions(
        &mut self,
        outcome: &Outcome<Arena>,
    ) -> IndexVec<KVarId, Option<KVarSolution>> {
        let n = self.constraint.kvars().len();
        let mut builder = Builder {
            arena: &mut self.arena,
            cstr: &self.constraint,
            quals: &self.qualifiers,
            free: IndexVec::from_elem_n(FreeVars::default(), n),
        };
        let mut bodies = IndexVec::from_elem_n(None, n);
        // Each eliminated kvar goes after those its solution applies, whose free variables must be known.
        let acyclic = outcome.partition.acyclic().iter().copied();
        let others = self
            .constraint
            .kvars()
            .filter(|&k| outcome.partition.is_cut(k) || !outcome.dep.is_live_kvar(k));
        for k in others.chain(acyclic) {
            bodies[k] = builder.solution(k, &outcome.solution(&self.constraint, k));
        }
        let solutions = iter::zip(self.constraint.kvars(), bodies);
        let solutions = solutions.map(|(k, body)| {
            let params = self.solution_params(outcome, k);
            Some(KVarSolution {
                params,
                body: body?,
            })
        });
        solutions.collect()
    }

    /// The parameters of the solution of `k`.
    fn solution_params(&self, outcome: &Outcome<Arena>, k: KVarId) -> Vec<LocalVar> {
        let sig = self.arena.kvar_sig(self.constraint.kvar(k).name).clone();
        let sorts = match outcome.solution(&self.constraint, k) {
            Solution::Acyclic(AcyclicSolution { cubes }) if !cubes.is_empty() => {
                let app = head_app(&self.constraint, &cubes[0]);
                sig.instantiate(&self.arena, &app.inst)
            }
            _ => sig.skip_binder(),
        };
        let params = sorts.iter().enumerate().map(|(i, &sort)| LocalVar {
            name: Symbol::intern(&format!("z{i}")),
            sort,
        });
        params.collect()
    }
}

/// The application of the kvar at the head that `cube` comes from.
fn head_app<'a>(cstr: &'a Constraint<Arena>, cube: &Cube<'_, Arena>) -> &'a KVarApp<Arena> {
    match &cstr.head(cube.head).pred {
        Pred::KVar(app) => app,
        Pred::Expr(_) => unreachable!("a cube comes from a head that applies the kvar"),
    }
}

/// Builds the bodies of the solutions.
struct Builder<'a> {
    arena: &'a mut Arena,
    cstr: &'a Constraint<Arena>,
    quals: &'a [Qualifier],
    /// The free variables of the solution of each kvar built so far.
    free: IndexVec<KVarId, FreeVars>,
}

impl Builder<'_> {
    /// The body of the solution `solution` of `k`, if it can be written.
    fn solution(&mut self, k: KVarId, solution: &Solution<'_, Arena>) -> Option<ExprId> {
        match solution {
            &Solution::Pruned(b) => Some(self.bool(b)),
            Solution::Cut(candidates) => {
                let arity = self.cstr.kvar(k).arity;
                let conjuncts = candidates.iter().map(|cand| self.candidate(cand, arity));
                let conjuncts = conjuncts.collect::<Option<Vec<_>>>()?;
                Some(self.and(&conjuncts))
            }
            Solution::Acyclic(AcyclicSolution { cubes }) => {
                // Even if some cube can't be written, the free variables of all of them are those of the solution.
                let disjuncts: Vec<_> = cubes.iter().map(|cube| self.cube(k, cube)).collect();
                let disjuncts = disjuncts.into_iter().collect::<Option<Vec<_>>>()?;
                Some(self.or(&disjuncts))
            }
        }
    }

    /// The candidate `cand` of a kvar of `arity` parameters.
    fn candidate(&mut self, cand: &Candidate<Arena>, arity: usize) -> Option<ExprId> {
        let Candidate::Qual { qual, args, subst } = cand else {
            return Some(self.bool(false));
        };
        let qual = &self.quals[fixpoint_data_structures::Idx::index(*qual)];
        let sorts = (0..qual.sort_params.len() as u32).map(|n| subst.get(n));
        let renaming = Renaming {
            // The last parameter is the innermost, of the qualifier and of the kvar.
            bound: args
                .iter()
                .rev()
                .map(|&i| index(arity, i as usize))
                .collect(),
            vars: FxHashMap::default(),
            sorts: sorts.collect::<Option<_>>()?,
        };
        renaming.apply(self.arena, qual.body, 0)
    }

    /// The cube `cube` of the solution of `k`. Adds its free variables to those of `k`.
    fn cube(&mut self, k: KVarId, cube: &Cube<'_, Arena>) -> Option<ExprId> {
        let arity = cube.args.len();
        let arg_vars: Vec<_> = cube.args.iter().map(|e| self.arena.as_var(e)).collect();
        let mut mentioned = FreeVars::default();
        for &guard in &cube.guards {
            match guard {
                Pred::Expr(e) => self.arena.free_vars(*e, &mut mentioned),
                Pred::KVar(app) => {
                    mentioned.extend(&self.free[app.kvar]);
                    for &arg in &app.args {
                        self.arena.free_vars(arg, &mut mentioned);
                    }
                }
            }
        }

        // The parameter that each variable becomes, if any: the first one it is passed as.
        let mut fixed = FxHashMap::default();
        for b in &cube.exists {
            if let Some(i) = arg_vars.iter().position(|&v| v == Some(b.var)) {
                fixed.insert(b.var, i);
            }
        }
        // The arguments that the cube equates to their parameters.
        let equated: Vec<_> = (0..arity)
            .filter(|&i| arg_vars[i].is_none_or(|v| fixed.get(&v) != Some(&i)))
            .collect();
        for &i in &equated {
            self.arena.free_vars(cube.args[i], &mut mentioned);
        }

        let exists: Vec<_> = cube.exists.iter().map(|b| b.var).collect();
        let quantified: Vec<_> = exists
            .iter()
            .copied()
            .filter(|v| mentioned.contains(v) && !fixed.contains_key(v))
            .collect();
        let free = mentioned.iter().filter(|v| !exists.contains(v));
        self.free[k].extend(free);

        let n = quantified.len();
        let params = fixed.iter().map(|(&v, &i)| (v, n as u32 + index(arity, i)));
        let binders = quantified.iter().enumerate();
        let renaming = Renaming {
            bound: Vec::new(),
            vars: params
                .chain(binders.map(|(j, &v)| (v, index(n, j))))
                .collect(),
            sorts: Vec::new(),
        };
        let mut conjuncts = Vec::new();
        for &guard in &cube.guards {
            match guard {
                Pred::Expr(e) if self.arena.is_true(e) => {}
                Pred::Expr(e) => conjuncts.push(renaming.apply(self.arena, *e, 0)?),
                Pred::KVar(app) => conjuncts.push(self.kvar(app, &renaming)?),
            }
        }
        for i in equated {
            let arg = renaming.apply(self.arena, cube.args[i], 0)?;
            let sort = self.arena.sort(arg);
            if self.arena.is_polymorphic(sort) {
                return None;
            }
            let param = NodeKind::Bound(n as u32 + index(arity, i));
            let param = self.push(param, &[], sort);
            conjuncts.push(self.push(NodeKind::Eq, &[param, arg], Sort::BOOL));
        }
        let body = self.and(&conjuncts);
        if quantified.is_empty() {
            return Some(body);
        }
        let binders = quantified.iter().map(|&v| {
            let var = self.arena.var(v);
            let ground = !self.arena.is_polymorphic(var.sort);
            ground.then_some(LocalVar {
                name: var.name,
                sort: var.sort,
            })
        });
        let binders = binders.collect::<Option<Vec<_>>>()?;
        let binders = self.arena.push_binders(&binders);
        let kind = NodeKind::Quant(Quantifier::Exists, binders);
        Some(self.push(kind, &[body], Sort::BOOL))
    }

    /// The application `app`, renamed by `renaming`, which also says what the free variables of its solution stand for.
    fn kvar(&mut self, app: &KVarApp<Arena>, renaming: &Renaming) -> Option<ExprId> {
        let mut ops = Vec::new();
        for &arg in &app.args {
            ops.push(renaming.apply(self.arena, arg, 0)?);
        }
        let vars: Vec<_> = self.free[app.kvar].iter().copied().collect();
        for &var in &vars {
            let kind = match renaming.vars.get(&var) {
                Some(&n) => NodeKind::Bound(n),
                None => NodeKind::Var {
                    var,
                    inst: self.arena.push_sorts(&[]),
                },
            };
            let sort = self.arena.var(var).sort;
            ops.push(self.push(kind, &[], sort));
        }
        let kind = NodeKind::KVar {
            kvar: self.cstr.kvar(app.kvar).name,
            inst: self.arena.push_sorts(&app.inst),
            free: self.arena.push_free(&vars),
        };
        Some(self.push(kind, &ops, Sort::BOOL))
    }

    /// The conjunction of `es`.
    fn and(&mut self, es: &[ExprId]) -> ExprId {
        match es {
            [] => self.bool(true),
            &[e] => e,
            _ => self.push(NodeKind::And, es, Sort::BOOL),
        }
    }

    /// The disjunction of `es`.
    fn or(&mut self, es: &[ExprId]) -> ExprId {
        match es {
            [] => self.bool(false),
            &[e] => e,
            _ => self.push(NodeKind::Or, es, Sort::BOOL),
        }
    }

    fn bool(&mut self, b: bool) -> ExprId {
        self.push(NodeKind::Lit(Lit::Bool(b)), &[], Sort::BOOL)
    }

    /// Pushes a node that is written nowhere.
    fn push(&mut self, kind: NodeKind, operands: &[ExprId], sort: Sort) -> ExprId {
        self.arena.push_node(kind, operands, sort, Span::new(0, 0))
    }
}

/// The de Bruijn index of the `i`th of `n` variables bound together, the last innermost.
fn index(n: usize, i: usize) -> u32 {
    u32::try_from(n - 1 - i).expect("fewer than 2^32 variables")
}

/// What to replace in an expression: variables, by variables bound around it, and sort parameters.
struct Renaming {
    /// The index of the variable that replaces `Bound(n)`, for an expression under as many binders as this has items.
    bound: Vec<u32>,
    /// The index of the variable that replaces each of these free variables. The others stay.
    vars: FxHashMap<VarId, u32>,
    /// The sort that replaces each sort parameter.
    sorts: Vec<Sort>,
}

impl Renaming {
    /// Returns `e`, which is under `depth` binders of the expression that is being renamed, renamed: `e` itself if
    /// nothing in it is replaced. Returns `None` if it replaces a variable of a polymorphic sort, since a local variable
    /// can't be instantiated.
    fn apply(&self, arena: &mut Arena, e: ExprId, depth: u32) -> Option<ExprId> {
        let old = arena.kind(e);
        let kind = match old {
            NodeKind::Bound(n) if n >= depth => {
                NodeKind::Bound(self.bound[(n - depth) as usize] + depth)
            }
            NodeKind::Var { var, .. } if let Some(&n) = self.vars.get(&var) => {
                if arena.is_polymorphic(arena.var(var).sort) {
                    return None;
                }
                NodeKind::Bound(n + depth)
            }
            NodeKind::Global { global, inst } if self.changes(arena, arena.sorts(inst)) => {
                let sorts = self.sorts(arena, arena.sorts(inst));
                let inst = arena.push_sorts(&sorts);
                NodeKind::Global { global, inst }
            }
            NodeKind::Lam(b) => NodeKind::Lam(self.binder(arena, b)),
            NodeKind::Quant(q, binders) => {
                let olds = arena.binders(binders);
                let news: Vec<_> = olds.iter().map(|&b| self.binder(arena, b)).collect();
                if news == olds {
                    old
                } else {
                    NodeKind::Quant(q, arena.push_binders(&news))
                }
            }
            kind => kind,
        };
        let old_ops = arena.operands(e).to_vec();
        let mut ops = Vec::with_capacity(old_ops.len());
        for (i, &op) in old_ops.iter().enumerate() {
            ops.push(self.apply(arena, op, depth + arena.binders_over(e, i))?);
        }
        let sort = arena.substitute(arena.sort(e), &self.sorts);
        if kind == old && ops == old_ops && sort == arena.sort(e) {
            return Some(e);
        }
        Some(arena.push_node(kind, &ops, sort, arena.span(e)))
    }

    fn binder(&self, arena: &Arena, b: LocalVar) -> LocalVar {
        LocalVar {
            sort: arena.substitute(b.sort, &self.sorts),
            ..b
        }
    }

    fn sorts(&self, arena: &Arena, sorts: &[Sort]) -> Vec<Sort> {
        let sorts = sorts.iter();
        sorts.map(|&s| arena.substitute(s, &self.sorts)).collect()
    }

    fn changes(&self, arena: &Arena, sorts: &[Sort]) -> bool {
        self.sorts(arena, sorts) != sorts
    }
}

impl Arena {
    /// The number of variables that the node `e` binds in its `i`th operand.
    pub(super) fn binders_over(&self, e: ExprId, i: usize) -> u32 {
        match self.kind(e) {
            NodeKind::Quant(_, binders) => binders.len() as u32,
            NodeKind::Lam(_) => 1,
            NodeKind::Let(_) if i == 1 => 1,
            _ => 0,
        }
    }

    /// Adds the free variables of `e` to `out`.
    pub(super) fn free_vars(&self, e: ExprId, out: &mut FreeVars) {
        if let NodeKind::Var { var, .. } = self.kind(e) {
            out.insert(var);
        }
        for &op in self.operands(e) {
            self.free_vars(op, out);
        }
    }
}
