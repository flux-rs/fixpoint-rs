#!/usr/bin/env python3
"""Rewrites a liquid-fixpoint Horn query, as flux and LF write it, in fixpoint-rs's syntax.

Usage: lf2smt.py IN OUT [DIRECTIVE] [--infer]

The rewrites are the ones tests/horn/README.md lists. A form this script doesn't know is an error (exit 2), so no
query is silently half-converted. DIRECTIVE, e.g. `safe`, becomes the file's first line, `;@ safe`.
"""
import re
import sys

sys.setrecursionlimit(1_000_000)


class Unsupported(Exception):
    pass


# --- Reading -------------------------------------------------------------------------------------------------------

TOKEN = re.compile(r'\s+|;[^\n]*|"(?:[^"\\]|\\.)*"|@\(\d+\)|\(|\)|[^\s()";]+')


def read(text):
    stack, top = [], []
    cur = top
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise Unsupported(f"can't read at offset {pos}: {text[pos:pos + 20]!r}")
        tok, pos = m.group(), m.end()
        if tok[0].isspace() or tok[0] == ';':
            continue
        if tok == '(':
            stack.append(cur)
            cur.append([])
            cur = cur[-1]
        elif tok == ')':
            if not stack:
                raise Unsupported("unbalanced `)`")
            cur = stack.pop()
        else:
            cur.append(tok)
    if stack:
        raise Unsupported("unbalanced `(`")
    return top


# --- Rewriting -----------------------------------------------------------------------------------------------------

SET_FUNS = {
    'Set_sng': 'set.singleton', 'Set_cup': 'set.union', 'Set_cap': 'set.inter', 'Set_dif': 'set.minus',
    'Set_mem': 'set.member', 'Set_sub': 'set.subset',
}
MAP_FUNS = {'Map_select': 'select', 'Map_store': 'store'}
STR_FUNS = {
    'strLen': 'str.len', 'strConcat': 'str.++', 'strPrefixOf': 'str.prefixof', 'strSuffixOf': 'str.suffixof',
    'strContains': 'str.contains', 'strSubstr': 'str.substr', 'strIndexOf': 'str.indexof',
}
RENAMED = {**SET_FUNS, **MAP_FUNS, **STR_FUNS}
# Names that LF has and that would mean something else here, or nothing.
LF_ONLY = re.compile(r'^(Set_|Map_|Str$|BitVec$|Size\d+$|lit$|app$|coerce$|lambda$|bv\d+_to_int$|int_to_bv\d+$)')
IS_BV = re.compile(r'^bv[a-z]+$')


def atom(a):
    if a == '_':
        return '_$'
    return a


def sort(s, params=None):
    if isinstance(s, str):
        if params is not None and (m := re.fullmatch(r'@\((\d+)\)', s)):
            if int(m.group(1)) >= len(params):
                raise Unsupported(f"a constructor's own sort variable, `{s}`")
            return params[int(m.group(1))]
        if s == 'Str':
            return 'String'
        if LF_ONLY.match(s):
            raise Unsupported(f"sort `{s}`")
        return s
    if not s:
        raise Unsupported("empty sort")
    head = s[0]
    if head == 'Map_t' and len(s) == 3:
        return ['Array', sort(s[1], params), sort(s[2], params)]
    if head == 'Set_Set' and len(s) == 2:
        return ['Set', sort(s[1], params)]
    if head == 'BitVec' and len(s) == 2 and isinstance(s[1], str) and (m := re.fullmatch(r'Size(\d+)', s[1])):
        return ['_', 'BitVec', m.group(1)]
    if head == 'func' and len(s) == 4:
        return ['func', s[1], [sort(x, params) for x in s[2]], sort(s[3], params)]
    if isinstance(head, str) and LF_ONLY.match(head):
        raise Unsupported(f"sort `{head}`")
    return [sort(x, params) for x in s]


def binders(bs):
    return [[atom(b[0]), sort(b[1])] for b in bs]


def spine(e):
    """Flattens a curried application `((f a) b)` into `[f, a, b]`."""
    args = []
    while isinstance(e, list) and len(e) >= 2:
        args = e[1:] + args
        e = e[0]
    return [e] + args


def expr(e):
    if isinstance(e, str):
        if LF_ONLY.match(e):
            raise Unsupported(f"`{e}`")
        return atom(e)
    if not e:
        raise Unsupported("empty list")
    head = e[0]
    if head in ('forall', 'exists') and len(e) == 3:
        return [head, binders(e[1]), expr(e[2])]
    if head == '!':
        return ['!', expr(e[1])] + [x if isinstance(x, str) else [expr(p) for p in x] for x in e[2:]]
    if head == 'cast' and len(e) == 3:
        # LF's sort annotation `(cast e sort)`, which LF's encoding erases; LH's are all on values of that sort.
        return expr(e[1])
    if head == 'Set_empty' and len(e) == 2:
        return 'set.empty'
    if head == 'Set_emp' and len(e) == 2:
        return ['=', expr(e[1]), 'set.empty']
    if head == 'lit' and len(e) == 3 and isinstance(e[1], str) and re.fullmatch(r'"#[xb][0-9a-fA-F]+"', e[1]):
        return e[1][1:-1]
    if head == 'app' and len(e) == 3 and isinstance(e[1], list) and e[1][:1] == ['_']:
        return [e[1], expr(e[2])]
    if isinstance(head, str):
        if m := re.fullmatch(r'int_to_bv(\d+)', head):
            return [['_', 'int_to_bv', m.group(1)]] + [expr(x) for x in e[1:]]
        if re.fullmatch(r'bv\d+_to_int', head):
            return ['ubv_to_int'] + [expr(x) for x in e[1:]]
        if head in RENAMED:
            return [RENAMED[head]] + [expr(x) for x in e[1:]]
    # A curried call of a theory function: uncurry it.
    sp = spine(e)
    if isinstance(head, list) and isinstance(sp[0], str) and (IS_BV.match(sp[0]) or sp[0] in RENAMED):
        return expr(sp)
    return [expr(x) for x in e]


def is_true(p):
    while isinstance(p, list) and len(p) == 1:
        p = p[0]
    return p == 'true'


def constraint(c):
    if isinstance(c, list) and c:
        head = c[0]
        if head == 'and':
            return ['and'] + [constraint(x) for x in c[1:]]
        if head == 'forall' and len(c) == 3:
            b = c[1]
            if len(b) != 2:
                raise Unsupported(f"constraint binder of {len(b)} items")
            body = constraint(c[2])
            fa = ['forall', [[atom(b[0][0]), sort(b[0][1])]]]
            return fa + [body] if is_true(b[1]) else fa + [['=>', expr(b[1]), body]]
        if head == 'tag' and len(c) == 3:
            return ['tag', expr(c[1]), c[2]]
    return expr(c)


OPTIONS = {
    '--scrape=both': ['set-option', ':scrape', 'both'],
    '--scrape=head': ['set-option', ':scrape', 'head'],
    '--allowhoqs': ['set-option', ':higher-order-qualifiers', 'true'],
    '--eliminate=none': ['set-option', ':eliminate-non-cut', 'false'],
}
# Options that don't change what the query means here. Higher-order values are always allowed, and `--allowho` is read
# by `convert` instead: without it, LF drops the function-sorted parameters of kvars. LF's `horn` and `some`
# elimination are what we do by default. The others choose how LF solves: which kvars it cuts, which binders it keeps,
# which solver it runs and for how long. And with `--no-string-theory`, LF's strings are uninterpreted, where ours are
# SMT-LIB's: a query that holds with uninterpreted strings holds with SMT-LIB's.
DROPPED_OPTIONS = {
    '--allowho', '--eliminate=horn', '--eliminate=some', '--non-lin-cuts', '--auto-kuts', '--no-env-reduction',
    '--noslice', '--explicit-kvars', '--no-string-theory',
}
DROPPED_OPTION_PREFIXES = ('--solver=', '--smtTimeout=', '--elimBound=')


def atoms(s):
    """The atoms of the sort `s`."""
    return {s} if isinstance(s, str) else set().union(*map(atoms, s))


def sort_vars(s):
    """The largest `n` of the sort variables `@(n)` in the sort `s`, or -1 if none."""
    if isinstance(s, str):
        m = re.fullmatch(r'@\((\d+)\)', s)
        return int(m.group(1)) if m else -1
    return max((sort_vars(x) for x in s), default=-1)


def qualifier(it, infer):
    """LF's qualifier `it`. Its sort variables `@(n)` are named by `par`, `T0`, `T1` and so on, or, with `infer`,
    are holes, `?0`, `?1` and so on."""
    name, params, body = it[1], it[2], it[3]
    n = 1 + max((sort_vars(p[1]) for p in params), default=-1)
    names = [f'?{i}' if infer else f'T{i}' for i in range(n)]
    if not infer and set(names) & set().union(*(atoms(p[1]) for p in params)):
        raise Unsupported(f"a sort named like a sort parameter of qualifier `{name}`")
    params = [[atom(p[0]), sort(p[1], names if n else None)] for p in params]
    if n and not infer:
        params = ['par', names, params]
    return [['qualif', name, params, expr(body)]]


def item(it, infer=False):
    head = it[0]
    if head == 'qualif':
        return qualifier(it, infer)
    if head == 'var':
        return [['var', it[1], [sort(s) for s in it[2]]] + it[3:]]
    if head == 'cut':
        return [it]
    if head == 'constraint':
        return [['constraint', constraint(it[1])]]
    if head == 'constant':
        return [['declare-const', it[1], sort(it[2])]]
    if head == 'distinct':
        return [['declare-const', it[1], sort(it[2])]]
    if head == 'define_fun':
        return [['define-fun', it[1], binders(it[2]), sort(it[3]), expr(it[4])]]
    if head == 'datatype':
        name, arity = it[1]
        params = [f'T{i}' for i in range(int(arity))]
        ctors = [[c[0]] + [[atom(f[0]), sort(f[1], params)] for f in c[1]] for c in it[2]]
        return [['declare-datatype', name, ['par', params, ctors] if params else ctors]]
    if head == 'axiom':
        return [['axiom', expr(it[1])]]
    if head == 'fixpoint':
        opt = it[1].strip('"')
        if opt in DROPPED_OPTIONS or opt.startswith(DROPPED_OPTION_PREFIXES):
            return []
        if opt in OPTIONS:
            return [OPTIONS[opt]]
        raise Unsupported(f"option {opt}")
    raise Unsupported(f"item `{head}`")


# --- LF's unsorted equality ---------------------------------------------------------------------------------------

# The list of characters of a string, GHC's `unpackCString#`, declared in a query that needs it.
UNPACK = 'unpack'
UNPACK_SORT = ['func', '0', ['Str'], ['list', 'Char']]


def rewrite_ueqs(items):
    """`items` with LF's unsorted equalities `(~~ a b)` as equalities: `(= a b)` if `a` and `b` have one sort, or
    `(= a (unpack b))` if `a` is a list of `Char` and `b` a string, as LF encodes both as strings. With `unpack`
    declared first, if they need it."""
    env = {it[1]: it[2] for it in items if it[:1] in (['constant'], ['distinct'])}
    out = [rewrite_ueq_item(it, env) for it in items]
    if occurrences(UNPACK, out) == occurrences(UNPACK, items):
        return out
    if occurrences(UNPACK, items):
        raise Unsupported(f"`{UNPACK}`, which `~~` needs, is a name in the query")
    return [['constant', UNPACK, UNPACK_SORT]] + out


def occurrences(name, e):
    if isinstance(e, str):
        return int(e == name)
    return sum(occurrences(name, x) for x in e)


def rewrite_ueq_item(it, env):
    head = it[0]
    if head == 'qualif':
        return it[:3] + [rewrite_ueq_expr(it[3], bind(env, it[2]))]
    if head == 'define_fun':
        return it[:4] + [rewrite_ueq_expr(it[4], bind(env, it[2]))]
    if head == 'axiom':
        return [head, rewrite_ueq_expr(it[1], env)]
    if head == 'constraint':
        return [head, rewrite_ueq_constraint(it[1], env)]
    return it


def bind(env, binders):
    """`env` with the binders `((x sort)..)`."""
    return {**env, **{b[0]: b[1] for b in binders}}


def rewrite_ueq_constraint(c, env):
    if isinstance(c, list) and c:
        head = c[0]
        if head == 'and':
            return [head] + [rewrite_ueq_constraint(x, env) for x in c[1:]]
        if head == 'forall' and len(c) == 3 and len(c[1]) == 2:
            inner = bind(env, [c[1][0]])
            return [head, [c[1][0], rewrite_ueq_expr(c[1][1], inner)], rewrite_ueq_constraint(c[2], inner)]
        if head == 'tag' and len(c) == 3:
            return [head, rewrite_ueq_constraint(c[1], env), c[2]]
    return rewrite_ueq_expr(c, env)


def rewrite_ueq_expr(e, env):
    if not isinstance(e, list) or not e:
        return e
    head = e[0]
    if head in ('forall', 'exists') and len(e) == 3:
        return [head, e[1], rewrite_ueq_expr(e[2], bind(env, e[1]))]
    if head == '!~':
        raise Unsupported("`!~`")
    if head == '~~' and len(e) == 3:
        return ueq(rewrite_ueq_expr(e[1], env), rewrite_ueq_expr(e[2], env), env)
    return [rewrite_ueq_expr(x, env) for x in e]


def ueq(a, b, env):
    """LF's `(~~ a b)` as an equality."""
    sa = ueq_side_sort(a, env)
    sb = ueq_side_sort(b, env)
    if sa is not None and sa == sb:
        return ['=', a, b]
    if (sa, sb) == ('(list Char)', 'Str'):
        return ['=', a, [UNPACK, b]]
    if (sa, sb) == ('Str', '(list Char)'):
        return ['=', [UNPACK, a], b]
    raise Unsupported(f"`~~` between `{sa}` and `{sb}`")


def ueq_side_sort(e, env):
    """The LF sort, printed, of `e`, a side of `~~`, or None if it isn't a name, a literal or an annotation."""
    if isinstance(e, str):
        if e.startswith('"'):
            return 'Str'
        if re.fullmatch(r'\d+', e):
            return 'Int'
        return show(env[e]) if e in env else None
    if e[:1] == ['cast'] and len(e) == 3 or e[:1] == ['coerce'] and len(e) == 4:
        # `(cast e sort)` and `(coerce from sort e)`
        return show(e[2])
    return None


# --- Printing ------------------------------------------------------------------------------------------------------

def show(e):
    return e if isinstance(e, str) else '(' + ' '.join(show(x) for x in e) + ')'


def show_constraint(c, depth):
    """Prints a constraint with one binder, hypothesis or conjunct per line."""
    pad = '  ' * depth
    if isinstance(c, list) and c and c[0] in ('and', 'forall', '=>') and not (c[0] == '=>' and len(c) != 3):
        if c[0] == 'and':
            kids = c[1:]
            if not kids:
                return pad + '(and)'
            return pad + '(and\n' + '\n'.join(show_constraint(k, depth + 1) for k in kids) + ')'
        if c[0] == 'forall':
            return pad + f'(forall {show(c[1])}\n' + show_constraint(c[2], depth + 1) + ')'
        return pad + f'(=> {show(c[1])}\n' + show_constraint(c[2], depth + 1) + ')'
    return pad + show(c)


def is_function_sort(s):
    """Whether LF's sort `s` is a function sort as LF's `functionSort` has it: a `func` with sort parameters or
    arguments, so that a polymorphic constant is one too."""
    return isinstance(s, list) and s[:1] == ['func'] and (s[1] != '0' or s[2] != [])


def distinct_groups(items):
    """The `distinct` items of LF, as ours: the constants of each sort that isn't a function sort, if there are two
    or more, in order. LF asserts the others distinct as nothing: no function, and a constant alone."""
    groups = {}
    for it in items:
        if it[:1] == ['distinct'] and not is_function_sort(it[2]):
            groups.setdefault(show(sort(it[2])), []).append(it[1])
    return [['distinct', *xs] for xs in groups.values() if len(xs) > 1]


def self_params(var):
    """The number of self parameters of the kvar `var`, `(var $k (sort..))` or `(var $k (sort..) :self n)`: by default,
    one if it has any parameters, as in LF."""
    return int(var[4]) if var[3:4] == [':self'] else min(1, len(var[2]))


def drop_function_params(items):
    """`items` without the parameters of kvars whose sort is a function sort, except self parameters, and without
    their arguments in the kvar's applications, as LF's `sanitizeWfC` and `dropDeadSubsts` drop them without
    `--allowho`."""
    keep = {}
    for it in items:
        if it[:1] == ['var']:
            n = self_params(it)
            keep[it[1]] = [i for i, s in enumerate(it[2]) if i < n or not is_function_sort(s)]
    return [['var', it[1], [it[2][i] for i in keep[it[1]]]] + it[3:] if it[:1] == ['var'] else drop_args(it, keep)
            for it in items]


def drop_args(e, keep):
    """`e` with only the arguments `keep[k]` in each application of a kvar `k`."""
    if not isinstance(e, list):
        return e
    if e and isinstance(e[0], str) and e[0] in keep:
        args = e[1:]
        return [e[0]] + [drop_args(args[i], keep) for i in keep[e[0]]]
    return [drop_args(x, keep) for x in e]


def convert(text, infer=False):
    """The query `text`, in LF's syntax, in ours; with `infer`, the sort variables of its qualifiers are holes."""
    items = read(text)
    if ['fixpoint', '"--allowho"'] not in items:
        items = drop_function_params(items)
    items = rewrite_ueqs(items)
    # LF's `distinct` declares a constant, as `constant` does, which may declare it too, and makes it distinct from
    # the other `distinct` constants of its sort; here `declare-const` declares it, once, and our `distinct` items
    # make them distinct, after LF's last `distinct`.
    constants = {it[1] for it in items if it[:1] == ['constant']}
    last = max((i for i, it in enumerate(items) if it[:1] == ['distinct']), default=None)
    out = []
    for i, it in enumerate(items):
        if not (it[:1] == ['distinct'] and it[1] in constants):
            out += [show_item(new) for new in item(it, infer)]
        if i == last:
            out += [show(group) for group in distinct_groups(items)]
    return '\n'.join(out) + '\n'


def show_item(it):
    if it[0] == 'constraint':
        return '(constraint\n' + show_constraint(it[1], 1) + ')'
    return show(it)


def main():
    """`lf2smt.py src dst [directive] [--infer]`: converts the query `src` to `dst`, with `;@ directive` first if
    given; with `--infer`, the sort variables of qualifiers are holes, as for LH's queries."""
    infer = '--infer' in sys.argv[1:]
    args = [a for a in sys.argv[1:] if a != '--infer']
    src, dst = args[0], args[1]
    directive = args[2] if len(args) > 2 else None
    try:
        text = convert(open(src).read(), infer)
    except (Unsupported, IndexError, ValueError, TypeError) as e:
        print(f"{src}: unsupported: {e}", file=sys.stderr)
        sys.exit(2)
    with open(dst, 'w') as f:
        if directive:
            f.write(f';@ {directive}\n')
        f.write(text)


if __name__ == '__main__':
    main()
