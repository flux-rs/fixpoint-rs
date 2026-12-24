"""How should repeated subterms be shared in what we send to the solver?

Compares let, define-fun and :named (and plain tree expansion as a baseline):
  A. within one assertion, on DAGs whose tree expansion is exponential;
  B. across many queries (push/pop) over one shared hypothesis: resending the shared terms in every query versus
     introducing them once and keeping them across pop with :global-declarations;
  C. many queries that each introduce new names: do names kept across pop slow the solver down as they pile up?

Usage: python3 -I run.py [--quick]. Prints a table per part. Times are the median of REPS runs, in seconds.
"""

import os
import statistics
import subprocess
import sys
import tempfile
import time

TIMEOUT = float(os.environ.get("TIMEOUT", "60"))
REPS = int(os.environ.get("REPS", "3"))
QUICK = "--quick" in sys.argv

# The options fixpoint-rs starts each solver with.
SOLVERS = {
    "z3": ["z3", "-smt2", "auto_config=false", "smt.mbqi=false"],
    "cvc5": ["cvc5", "--lang", "smt2", "--incremental", "--arrays-exp", "--term-db-mode=relevant",
             "--decision=internal"],
}

WORK = tempfile.mkdtemp()


# ---------------------------------------------------------------------------------------------------------------
# DAG families. Node i (1..n) is a template over the previous node, written `@`, which occurs several times, so the
# tree expansion of node n is exponential. Node 0 is an atom.

def fam_dbl(n, valid):
    """Arithmetic doubling: t_i = t_{i-1} + t_{i-1}, so t_n = 2^n x."""
    decls = ["(declare-const x Int)"]
    nodes = ["x"] + ["(+ @ @)"] * n
    k = 2 ** n if valid else 2 ** n + 1
    query = lambda top: f"(and (= x 1) (not (= {top} {k})))"  # noqa: E731
    return "Int", decls, nodes, query


def fam_bool(n, valid):
    """Boolean multiplexer chain b_i = (b_{i-1} and p_i) or (not b_{i-1} and q_i), checked against the linear chain
    c_i = ite(c_{i-1}, p_i, q_i) (valid) or ite(c_{i-1}, q_i, p_i) (invalid)."""
    decls = [f"(declare-const {v}{i} Bool)" for i in range(n + 1) for v in "pq"]
    nodes = ["p0"] + [f"(or (and @ p{i}) (and (not @) q{i}))" for i in range(1, n + 1)]
    c = "p0"
    for i in range(1, n + 1):
        a, b = (f"p{i}", f"q{i}") if valid else (f"q{i}", f"p{i}")
        c = f"(ite {c} {a} {b})"
    query = lambda top: f"(not (= {top} {c}))"  # noqa: E731
    return "Bool", decls, nodes, query


def fam_ite(n, valid):
    """Arithmetic with case splits: t_i = ite(t_{i-1} > c_i, t_{i-1} - 1, t_{i-1} + 2), so t_n >= x - n."""
    decls = ["(declare-const x Int)"] + [f"(declare-const c{i} Int)" for i in range(1, n + 1)]
    nodes = ["x"] + [f"(ite (> @ c{i}) (- @ 1) (+ @ 2))" for i in range(1, n + 1)]
    m = n if valid else n - 1
    query = lambda top: f"(not (>= {top} (- x {m})))"  # noqa: E731
    return "Int", decls, nodes, query


FAMILIES = {"dbl": fam_dbl, "bool": fam_bool, "ite": fam_ite}


# ---------------------------------------------------------------------------------------------------------------
# Encodings of node n. Each returns (definitions to emit before the assertion, the term for node n).

def name(i, tag=""):
    return f"t{tag}_{i}"


def enc_tree(sort, nodes, tag=""):
    s = nodes[0]
    for tpl in nodes[1:]:
        s = tpl.replace("@", s)
    return [], s


def enc_define(sort, nodes, tag=""):
    defs = []
    for i in range(1, len(nodes)):
        prev = nodes[0] if i == 1 else name(i - 1, tag)
        defs.append(f"(define-fun {name(i, tag)} () {sort} {nodes[i].replace('@', prev)})")
    return defs, name(len(nodes) - 1, tag)


def enc_named(sort, nodes, tag="", known=False):
    """First occurrence of each node is (! .. :named t_i), later ones use the name. With known=True all names were
    introduced earlier, so the term is just the name of node n."""
    n = len(nodes) - 1
    if known:
        return [], name(n, tag)
    s = nodes[0]
    for i in range(1, n + 1):
        prev = nodes[0] if i == 1 else name(i - 1, tag)
        first, rest = nodes[i].split("@", 1)
        s = f"(! {first}{s}{rest.replace('@', prev)} :named {name(i, tag)})"
    return [], s


def let_wrap(nodes, body_of, tag=""):
    """(let ((t_1 ..)) (let ((t_2 ..)) .. body)), one let per node."""
    n = len(nodes) - 1
    opens = []
    for i in range(1, n + 1):
        prev = nodes[0] if i == 1 else name(i - 1, tag)
        opens.append(f"(let (({name(i, tag)} {nodes[i].replace('@', prev)})) ")
    return "".join(opens) + body_of(name(n, tag)) + ")" * n


def header(global_decls=False):
    h = ["(set-option :global-declarations true)"] if global_decls else []
    return h + ["(set-logic ALL)"]


# ---------------------------------------------------------------------------------------------------------------
# Running

def run(solver, text):
    path = os.path.join(WORK, "q.smt2")
    with open(path, "w") as f:
        f.write(text)
    times, out = [], None
    for _ in range(REPS):
        t0 = time.perf_counter()
        try:
            p = subprocess.run(SOLVERS[solver] + [path], capture_output=True, text=True, timeout=TIMEOUT)
            out = (p.stdout + p.stderr).split()
        except subprocess.TimeoutExpired:
            return None, ["timeout"]
        times.append(time.perf_counter() - t0)
    return statistics.median(times), out


def show(t, out, expected):
    if t is None:
        return "timeout"
    if out != expected:
        bad = next((w for w, e in zip(out, expected) if w != e), out[:1])
        return f"WRONG({bad})" if bad in ("sat", "unsat", "unknown") else "ERROR"
    return f"{t:.3f}"


def size(text):
    b = len(text.encode())
    return f"{b / 1e6:.1f}M" if b >= 1e6 else f"{b / 1e3:.0f}K" if b >= 1e3 else f"{b}B"


# ---------------------------------------------------------------------------------------------------------------
# A. One assertion.

def part_a():
    print("## A. One assertion over an exponential-tree DAG")
    print("# family | n | encoding | bytes | z3 valid | z3 invalid | cvc5 valid | cvc5 invalid")
    ns = [10, 100, 1000] if QUICK else [10, 20, 100, 1000, 5000]
    for fam in os.environ.get("A_FAMILIES", " ".join(FAMILIES)).split():
        for n in ns:
            for enc in ["tree", "let", "define-fun", "named"]:
                if enc == "tree" and n > 20:
                    continue
                if enc == "tree" and fam in ("bool", "ite") and n > 16:
                    continue  # 2^n resp. 3^n nodes
                cells, nbytes = [], None
                for solver in SOLVERS:
                    for valid in (True, False):
                        sort, decls, nodes, query = FAMILIES[fam](n, valid)
                        if enc == "let":
                            body = [f"(assert {let_wrap(nodes, query)})"]
                        else:
                            f = {"tree": enc_tree, "define-fun": enc_define, "named": enc_named}[enc]
                            defs, top = f(sort, nodes)
                            body = defs + [f"(assert {query(top)})"]
                        text = "\n".join(header() + decls + body + ["(check-sat)"]) + "\n"
                        nbytes = size(text)
                        t, out = run(solver, text)
                        cells.append(show(t, out, ["unsat" if valid else "sat"]))
                print(f"{fam} | {n} | {enc} | {nbytes} | " + " | ".join(cells))
                sys.stdout.flush()
    print()


# ---------------------------------------------------------------------------------------------------------------
# B. Many queries over one shared hypothesis.
#
# The hypothesis is node n of a Boolean chain b_i = (b_{i-1} and p_i) or (not b_{i-1} and q_i): large, but cheap to
# solve, so the times measure sending and internalizing it rather than solving. Query j asserts
# b_n and not (p_n or q_n) and y >= j, which is unsat, inside its own push/pop.

def chain(n, node0="p0"):
    return [node0] + [f"(or (and @ p{i}) (and (not @) q{i}))" for i in range(1, n + 1)]


def chain_decls(n):
    return [f"(declare-const {v}{i} Bool)" for i in range(n + 1) for v in "pq"] + ["(declare-const y Int)"]


B_VARIANTS = {
    "let, resent every query": dict(enc="let"),
    "let, resent every query, :global-declarations on": dict(enc="let", g=True),
    "named, reintroduced every query": dict(enc="named"),
    "named, kept across pop (:global-declarations)": dict(enc="named", g=True, keep=True),
    "define-fun inside each push, resent every query": dict(enc="define-fun"),
    "define-fun in the first push, kept (:global-declarations)": dict(enc="define-fun", g=True, keep=True),
    "define-fun at top level, before any push": dict(enc="define-fun", top=True),
}


def b_text(n, m, enc, g=False, keep=False, top=False):
    nodes = chain(n)
    lines = header(g) + chain_decls(n)
    if top:
        lines += enc_define("Bool", nodes)[0]
    for j in range(m):
        def q(t):
            return f"(and {t} (not (or p{n} q{n})) (>= y {j}))"
        lines.append("(push 1)")
        if enc == "let":
            lines.append(f"(assert {let_wrap(nodes, q)})")
        elif enc == "named":
            lines.append(f"(assert {q(enc_named('Bool', nodes, known=keep and j > 0)[1])})")
        else:
            if not top and not (keep and j > 0):
                lines += enc_define("Bool", nodes)[0]
            lines.append(f"(assert {q(name(n))})")
        lines += ["(check-sat)", "(pop 1)"]
    return "\n".join(lines) + "\n"


def part_b():
    print("## B. m queries (push/pop) over one shared hypothesis (Boolean chain, node n); every answer unsat")
    print("# n | m | variant | bytes | z3 | cvc5")
    cases = [(1000, 100)] if QUICK else [(1000, 100), (1000, 1000), (5000, 100)]
    for n, m in cases:
        for label, opts in B_VARIANTS.items():
            text = b_text(n, m, **opts)
            cells = [show(*run(s, text), ["unsat"] * m) for s in SOLVERS]
            print(f"{n} | {m} | {label} | {size(text)} | " + " | ".join(cells))
            sys.stdout.flush()
    print()


# ---------------------------------------------------------------------------------------------------------------
# C. Names piling up. Query j introduces its own k-node Boolean chain, rooted at (= y j) so that its terms are new,
# and checks it; with :global-declarations its definitions survive the pop and accumulate over the m queries.

def c_text(m, k, enc, g):
    lines = header(g) + chain_decls(k)
    for j in range(m):
        nodes = chain(k, node0=f"(= y {j})")
        lines.append("(push 1)")
        if enc == "named":
            top = enc_named("Bool", nodes, tag=str(j))[1]
        else:
            lines += enc_define("Bool", nodes, tag=str(j))[0]
            top = name(k, str(j))
        lines += [f"(assert (and {top} (not (or p{k} q{k}))))", "(check-sat)", "(pop 1)"]
    return "\n".join(lines) + "\n"


def part_c():
    print("## C. m queries, each introducing k new names; kept across pop or dropped. Every answer unsat")
    print("# m | k | encoding | names | bytes | z3 | cvc5")
    cases = [(500, 20)] if QUICK else [(1000, 20), (4000, 20), (16000, 20)]
    for m, k in cases:
        for enc in ["named", "define-fun"]:
            for g in (False, True):
                text = c_text(m, k, enc, g)
                cells = [show(*run(s, text), ["unsat"] * m) for s in SOLVERS]
                kept = "kept (:global-declarations)" if g else "dropped at pop"
                print(f"{m} | {k} | {enc} | {kept} | {size(text)} | " + " | ".join(cells))
                sys.stdout.flush()
    print()


# ---------------------------------------------------------------------------------------------------------------
# D. cvc5 on the doubling chain, as n grows. Part A shows it timing out from n=100 with every encoding.

def part_d():
    print("## D. Doubling chain (define-fun encoding, valid variant) as n grows")
    print("# n | z3 | cvc5")
    for n in [16, 18, 20, 22, 24]:
        sort, decls, nodes, query = fam_dbl(n, True)
        defs, top = enc_define(sort, nodes)
        text = "\n".join(header() + decls + defs + [f"(assert {query(top)})", "(check-sat)"]) + "\n"
        print(f"{n} | " + " | ".join(show(*run(s, text), ["unsat"]) for s in SOLVERS))
        sys.stdout.flush()
    print()


if __name__ == "__main__":
    print(f"# reps: {REPS} (median shown), seconds")
    print(f"# z3 options: {' '.join(SOLVERS['z3'][1:])}")
    print(f"# cvc5 options: {' '.join(SOLVERS['cvc5'][1:])}")
    print()
    parts = [a for a in sys.argv[1:] if a in ("A", "B", "C", "D")] or ["A", "B", "C", "D"]
    for p in parts:
        {"A": part_a, "B": part_b, "C": part_c, "D": part_d}[p]()
        sys.stdout.flush()
