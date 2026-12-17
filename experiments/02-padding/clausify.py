"""Rewrite a Horn .smt2 file so that no two heads share a binder.

The constraint is put in clause form: every head gets its own copy of the
binders and guards on its path, with fresh names. Under the standard
(explicit) semantics of Horn clauses this does not change the meaning. It does
remove liquid-fixpoint's implicit padding, which lets an eliminated kvar see
binders in scope at all of its occurrences: after clausification no binder is
shared between two occurrences. A verdict that changes therefore depends on
padding.

Usage: python3 -I clausify.py FILE > OUT
"""
import re
import sys

TOKEN = re.compile(r'\s+|;[^\n]*|/\*.*?\*/|("(?:[^"\\]|\\.)*"|@\(\d+\)|[()]|[^\s()";]+)', re.S)


def tokenize(src):
    return [m.group(1) for m in TOKEN.finditer(src) if m.group(1)]


def parse(toks):
    stack = [[]]
    for t in toks:
        if t == '(':
            stack.append([])
        elif t == ')':
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(t)
    return stack[0]


def show(x):
    return x if isinstance(x, str) else '(' + ' '.join(show(y) for y in x) + ')'


def is_binder(c):
    """(forall ((x sort) guard) body) at the constraint level."""
    return (isinstance(c, list) and len(c) == 3 and c[0] == 'forall'
            and isinstance(c[1], list) and len(c[1]) == 2
            and isinstance(c[1][0], list) and len(c[1][0]) == 2
            and isinstance(c[1][0][0], str))


def rename(e, m):
    """Rename free variables of an expression or guard; respects let/exists/forall/lam."""
    if isinstance(e, str):
        return m.get(e, e)
    if not e:
        return e
    head = e[0]
    if head == 'let' and len(e) == 3:
        binds = e[1]
        inner = {k: v for k, v in m.items() if k not in {b[0] for b in binds}}
        return ['let', [[b[0], rename(b[1], m)] for b in binds], rename(e[2], inner)]
    if head in ('exists', 'forall', 'lam') and len(e) == 3 and isinstance(e[1], list):
        names = {b[0] for b in e[1] if isinstance(b, list) and b}
        inner = {k: v for k, v in m.items() if k not in names}
        return [head, e[1], rename(e[2], inner)]
    return [rename(x, m) for x in e]


def clausify(c):
    leaves = []

    def walk(c, path):
        if isinstance(c, list) and c and c[0] == 'and':
            for d in c[1:]:
                walk(d, path)
        elif is_binder(c):
            walk(c[2], path + [c[1]])
        else:
            leaves.append((path, c))

    walk(c, [])
    fresh = 0
    clauses = []
    for path, head in leaves:
        m = {}
        binders = []
        for (name, sort), guard in path:
            fresh += 1
            new = f'cl{fresh}'
            m = {**m, name: new}
            binders.append([[new, sort], rename(guard, m)])
        out = rename(head, m)
        for b in reversed(binders):
            out = ['forall', b, out]
        clauses.append(out)
    return ['and'] + clauses


def main():
    items = parse(tokenize(open(sys.argv[1]).read()))
    for item in items:
        if isinstance(item, list) and item and item[0] == 'constraint':
            item = ['constraint', clausify(item[1])]
        print(show(item))


main()
