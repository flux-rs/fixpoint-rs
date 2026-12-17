"""Generate the chain family used to compare encodings of eliminated kvars.

k0(z) holds for z = 0, and for i >= 1 there are two clauses
    k(i-1)(y) => k(i)(y + 1)        k(i-1)(y) => k(i)(y + 2)
The check is k(n)(y) => y <= BOUND. It is valid for BOUND = 2n and invalid
for BOUND = 2n - 1. Every kvar is acyclic and gets eliminated. Expanding the
solutions as trees gives 2^n cubes; any shared encoding stays linear in n.

Usage: python3 -I gen.py MODE N BOUND, with MODE one of
  fixpoint  the Horn problem, for liquid-fixpoint
  defs-z3, defs-cvc5    one define-fun per kvar, with exists over the cube binders
  inst-z3, inst-cvc5    shared instances: existentials replaced by constants,
                        each kvar used through one Boolean guard (PLAN.md 1.6)
"""
import sys

mode, n, bound = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
out = []

if mode == 'fixpoint':
    out += [f'(var $k{i} (Int))' for i in range(n + 1)]
    cs = ['(forall ((v Int) ((= v 0))) ($k0 v))']
    for i in range(1, n + 1):
        for d in (1, 2):
            cs.append(f'(forall ((y Int) ($k{i-1} y)) (forall ((v Int) ((= v (+ y {d})))) ($k{i} v)))')
    cs.append(f'(forall ((y Int) ($k{n} y)) ((<= y {bound})))')
    out.append('(constraint (and\n  ' + '\n  '.join(cs) + '))')
else:
    enc, solver = mode.split('-')
    # Options liquid-fixpoint uses for each solver.
    if solver == 'cvc5':
        out.append('(set-logic ALL)\n(set-option :incremental true)')
    else:
        out.append('(set-option :auto-config false)\n(set-option :smt.mbqi false)')
    if enc == 'defs':
        out.append('(define-fun k0 ((z Int)) Bool (= z 0))')
        for i in range(1, n + 1):
            cubes = ' '.join(f'(exists ((y Int)) (and (k{i-1} y) (= z (+ y {d}))))' for d in (1, 2))
            out.append(f'(define-fun k{i} ((z Int)) Bool (or {cubes}))')
        out.append(f'(declare-const y Int)\n(push 1)\n(assert (k{n} y))\n(assert (not (<= y {bound})))\n(check-sat)\n(pop 1)')
    elif enc == 'inst':
        # Both cubes of k(i) use k(i-1). They are alternatives, so they can
        # share one instance of k(i-1): guard g(i-1), argument y(i-1).
        out.append('(push 1)')
        for i in range(n + 1):
            out.append(f'(declare-const y{i} Int)\n(declare-const g{i} Bool)')
        out.append('(assert (=> g0 (= y0 0)))')
        for i in range(1, n + 1):
            cubes = ' '.join(f'(and g{i-1} (= y{i} (+ y{i-1} {d})))' for d in (1, 2))
            out.append(f'(assert (=> g{i} (or {cubes})))')
        out.append(f'(assert g{n})\n(assert (not (<= y{n} {bound})))\n(check-sat)\n(pop 1)')
    else:
        sys.exit(f'unknown mode {mode}')

print('\n'.join(out))
