#!/usr/bin/env python3
"""Regenerates corpora of queries, each in liquid-fixpoint's syntax and in ours.

    ./gen.py flux | tock | lh ...

`flux` comes from flux's regression tests, `tock` from tock's flux-verified crates, and `lh` from liquid-haskell's
tests. The script clones what it needs, at the latest commit of its default branch, and builds it: flux (with the
solvers it bundles) for `flux` and `tock`, liquid-haskell for `lh`, and, for every corpus, fq2horn, against
liquid-haskell's liquid-fixpoint, which converts the queries. See README.md for the tools it needs. The environment
variables:

    LH_TIMEOUT        seconds for ghc to check one LH module (default: 600)
    FQ2HORN_TIMEOUT   seconds for fq2horn to convert one query (default: 300)
    FQ2HORN_MEMORY    gigabytes of address space for one run of fq2horn (default: 4)
    JOBS              runs at once (default: as many as the available memory has room for, at FQ2HORN_MEMORY each,
                      at most the number of CPUs)
    KEEP_WORK         a directory for the clones, builds and dumps, kept, to look at or to reuse (default: a temporary
                      one). What is already there is reused: a clone, flux's build, a corpus's dump in <corpus>/dump.
                      Delete it to start from the latest commits again.

It prints the commit of each clone, then the queries that can't be converted.
"""
import glob
import gzip
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent

REPOS = {'flux': 'https://github.com/flux-rs/flux', 'tock': 'https://github.com/PLSysSec/tock',
         'liquidhaskell': 'https://github.com/ucsd-progsys/liquidhaskell'}
LH_TIMEOUT = float(os.environ.get('LH_TIMEOUT', '600'))
FQ2HORN_TIMEOUT = float(os.environ.get('FQ2HORN_TIMEOUT', '300'))
FQ2HORN_MEMORY = float(os.environ.get('FQ2HORN_MEMORY', '4'))
HOME = str(Path.home())
CORPORA = ('flux', 'tock', 'lh')


def default_jobs():
    """As many runs as the available memory has room for, at FQ2HORN_MEMORY each, at most the number of CPUs."""
    available = 0
    for line in open('/proc/meminfo'):
        if line.startswith('MemAvailable:'):
            available = int(line.split()[1]) / 2**20
    return max(1, min(os.cpu_count() or 1, int(available // FQ2HORN_MEMORY)))


JOBS = int(os.environ.get('JOBS') or default_jobs())


# --- Running -------------------------------------------------------------------------------------------------------

def run(cmd, cwd=None, timeout=None, memory=None, env=None, out=subprocess.PIPE):
    """Runs `cmd`; returns its exit code (None on timeout) and its output and errors, or only its errors if its output
    goes to `out`, a file. On timeout, kills its whole process group, so the solvers it started go too. `memory`, in
    gigabytes, limits its address space, and that of the processes it starts."""
    limit = None
    if memory:
        size = int(memory * 2**30)
        limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (size, size))  # noqa: E731
    err = subprocess.STDOUT if out == subprocess.PIPE else subprocess.PIPE
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=out, stderr=err, text=True, start_new_session=True,
                         preexec_fn=limit)
    try:
        output, errors = p.communicate(timeout=timeout)
        code = p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        output, errors = p.communicate()
        code = None
    return code, (output or '') + (errors or '')


def parallel(f, xs, jobs=JOBS):
    """f on each of xs, `jobs` at once; the results in order."""
    with ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(f, xs))


def with_path(directory):
    """The environment, with `directory` first in PATH."""
    return {**os.environ, 'PATH': f'{directory}{os.pathsep}{os.environ["PATH"]}'}


def clone(work, name):
    """The checkout of the repository `name` in work/src: cloned at the latest commit of its default branch, with its
    submodules, unless it is there already. Prints its commit."""
    src = work / 'src' / name
    if not src.is_dir():
        subprocess.run(['git', 'clone', '-q', '--depth', '1', '--recurse-submodules', '--shallow-submodules',
                        REPOS[name], str(src)], check=True)
    commit = subprocess.run(['git', 'log', '-1', '--format=%h (%cs)'], cwd=src, capture_output=True, text=True,
                            check=True).stdout.strip()
    print(f'gen.py: {name} at {commit}', file=sys.stderr)
    return src


def lf_twin(query):
    """The query `query`, in our syntax, in LF's: the file beside it, `.lf.smt2` for `.smt2`."""
    return query.with_name(query.name[:-len('.smt2')] + '.lf.smt2')


def ours(corpus):
    """The queries of a corpus in our syntax, gzipped or not."""
    return [p for p in (HERE / corpus).rglob('*') if re.search(r'(?<!\.lf)\.smt2(\.gz)?$', p.name)]


def lf2smt(work, src, dst):
    """Converts the query `src` in LF's Horn syntax to ours with `fq2horn --smt`, as `dst`; returns the problem, if
    any."""
    code, out = run([str(work / 'fq2horn'), '--smt', str(src), str(dst)], timeout=FQ2HORN_TIMEOUT,
                    memory=FQ2HORN_MEMORY)
    if code == 0:
        return []
    dst.unlink(missing_ok=True)
    problem = out.strip() if code is not None else f'{src}: fq2horn times out'
    return [problem.replace(str(HERE) + '/', '')]


# --- flux and tock -------------------------------------------------------------------------------------------------

def flux_sysroot(work):
    """flux's sysroot, built from its clone, with the solvers it bundles, which flux runs, in its `bin/`."""
    flux = clone(work, 'flux')
    out = work / 'flux-dist'
    sysroot = out / 'sysroot'
    if not (sysroot / 'bin/flux-driver').exists():
        subprocess.run(['cargo', 'xtask', 'dist', '--out-dir', str(out)], cwd=flux, check=True)
    return sysroot


def dump_flux(work, sysroot):
    """Dumps the queries of flux's regression tests in work/flux/dump, a directory per test. Tests that need an
    auxiliary crate, or are ignored, are left out."""
    toolchain = re.search(r'^toolchain = "(.*)"', (sysroot / 'sysroot.toml').read_text(), re.M).group(1)
    rust = subprocess.run(['rustc', f'+{toolchain}', '--print', 'sysroot'], capture_output=True, text=True,
                          check=True).stdout.strip()
    tests = work / 'src/flux/tests/tests'
    rels = sorted(str(p.relative_to(tests)) for d in ('pos', 'neg') for p in (tests / d).rglob('*.rs')
                  if not re.search(r'^//@ ?(aux-build|ignore-test)', p.read_text(), re.M))
    parallel(lambda rel: flux_test(work, sysroot, rel, f'{rust}/lib'), rels, jobs=os.cpu_count())


def flux_test(work, sysroot, rel, rust_lib):
    """Runs the flux driver on one regression test, dumping its queries in work/flux/dump/<test without .rs>."""
    src = work / 'src/flux/tests/tests' / rel
    out = work / 'flux/dump' / rel[:-len('.rs')]
    build = out / 'build'
    build.mkdir(parents=True, exist_ok=True)
    extra = re.search(r'^//@ ?compile-flags: ?(.*)', src.read_text(), re.M)
    lib = sysroot / 'lib'
    cmd = [str(sysroot / 'bin/flux-driver'), '--crate-type=rlib', '--edition=2021', '-L', str(lib),
           '--extern', f'flux_rs={lib}/libflux_rs.rlib', '--extern', f'flux_attrs={lib}/libflux_attrs.so',
           '--extern', f'flux_core={lib}/libflux_core.rlib', '--extern', f'flux_alloc={lib}/libflux_alloc.rlib',
           '-Fverify=on', f'-Fsysroot={sysroot}', '-Fsummary=off', '-Fdump-constraint=on', f'-Flog-dir={out}',
           '--emit=metadata', *(extra.group(1).split() if extra else []), str(src)]
    env = {**with_path(sysroot / 'bin'), 'LD_LIBRARY_PATH': rust_lib}
    run(cmd, cwd=build, timeout=600, env=env, out=subprocess.DEVNULL)
    shutil.rmtree(build)


def dump_tock(work, sysroot):
    """Dumps the queries of the crates of tock that enable flux in work/tock/dump, a directory per crate. Each dumps
    its dependencies' queries too; only its own are kept."""
    tock = clone(work, 'tock')
    for crate in ('kernel', 'cortexm', 'rv32i', 'flux_support'):
        log = work / 'tock/log' / crate
        env = {**with_path(sysroot / 'bin'), 'FLUX_SYSROOT': str(sysroot),
               'CARGO_TARGET_DIR': str(work / 'tock/target'), 'FLUXFLAGS': f'-Fdump-constraint=on -Flog-dir={log}'}
        code, _ = run(['cargo', 'flux', '-p', crate], cwd=tock, env=env, out=subprocess.DEVNULL)
        if code != 0:
            print(f'warning: flux fails on tock\'s {crate}', file=sys.stderr)
        (work / 'tock/dump' / crate).mkdir(parents=True, exist_ok=True)
        for q in log.glob(f'{crate}.*.smt2'):
            shutil.copy(q, work / 'tock/dump' / crate)


# The options flux passes LF on its command line (`Task::run` in flux's lib/liquid-fixpoint/src/lib.rs) that change
# what a query means, which the queries it dumps don't have; the others only choose its input, output and solver.
FLUX_OPTIONS = '(fixpoint "--allowho")\n(fixpoint "--allowhoqs")\n'


def convert(work, corpus, rel):
    """Keeps the query work/<corpus>/dump/rel, `<path>.smt2`, in LF's syntax as <corpus>/<path>.lf.smt2, with
    FLUX_OPTIONS first, and writes it, converted, beside it, as <corpus>/<path>.smt2; returns the problem, if any.
    The original's comments name source files: paths into the clones start with `flux/` or `tock/`, and paths into
    the home directory with `~/`."""
    dst = HERE / corpus / rel
    src = lf_twin(dst)
    dst.parent.mkdir(parents=True, exist_ok=True)
    text = (work / corpus / 'dump' / rel).read_text().replace(f'{work}/src/', '').replace(f'{HOME}/', '~/')
    src.write_text(FLUX_OPTIONS + text)
    return lf2smt(work, src, dst)


# --- liquid-haskell ------------------------------------------------------------------------------------------------

def lh_build(work, packages):
    """Builds the packages of LH's cabal project `packages` in LH's checkout and writes LH's package environment to
    work/lh/ghc.env. Returns the checkout and the ghc LH uses."""
    lh = clone(work, 'liquidhaskell')
    subprocess.run(['cabal', 'build', '-v0', *packages], cwd=lh, check=True)
    (work / 'lh').mkdir(parents=True, exist_ok=True)
    subprocess.run(['cabal', 'exec', '-v0', '--', 'bash', '-c', 'cp "$GHC_ENVIRONMENT" "$1"', '_',
                    str(work / 'lh/ghc.env')], cwd=lh, check=True)
    m = re.search(r'^with-compiler: *(\S+)', (lh / 'cabal.project').read_text(), re.M)
    return lh, m.group(1) if m else 'ghc'


@cache
def fq2horn_tool(work):
    """Builds work/fq2horn, from `fq2horn.hs` and `Lf2Smt.hs`, against LH's liquid-fixpoint, once a run. It names its
    packages by id, liquid-fixpoint's syb, store and megaparsec among them, as the store may hold others."""
    lh, ghc = lh_build(work, ['liquid-fixpoint'])
    version = re.search(r'^version: *(\S+)', (lh / 'liquid-fixpoint/liquid-fixpoint.cabal').read_text(), re.M)
    lf_id = f'liquid-fixpoint-{version.group(1)}-inplace'
    conf = next(lh.glob(f'dist-newstyle/packagedb/*/{lf_id}.conf')).read_text()
    deps = sorted({w for w in conf.split() if re.match(r'(syb|store|megaparsec)-[0-9.]+-', w)})
    subprocess.run([ghc, '-package-env', str(work / 'lh/ghc.env'), '-package-id', lf_id,
                    *[a for d in deps for a in ('-package-id', d)], '-package', 'bytestring', '-package', 'directory',
                    '-package', 'text', '-package', 'transformers', '-i' + str(HERE), '-O1', '-v0',
                    '-outputdir', str(work / 'fq2horn.o'), '-o', str(work / 'fq2horn'), str(HERE / 'fq2horn.hs')],
                   check=True)


def lh_tools(work):
    """Builds LH's libraries as its tests use them, and fq2horn. Returns the checkout and the ghc LH uses."""
    lh, ghc = lh_build(work, ['liquidhaskell', 'liquid-prelude', 'liquid-vector', 'liquid-finfield', 'prover-ple-lib'])
    fq2horn_tool(work)
    return lh, ghc


def dump_lh(work, lh, ghc):
    """Dumps the queries of LH's tests in work/lh/dump, as `<dir>/<module>.fq` and `.bfq`. The plugin writes them
    beside the sources, in `.liquid/`; it checks the clone's tests one group at a time, as LH's driver does, from
    scratch: an interface left in work/lh/build would keep ghc from checking its module again."""
    tests = lh / 'tests'
    for stale in [work / 'lh/build', work / 'lh/log', *tests.rglob('.liquid')]:
        shutil.rmtree(stale, ignore_errors=True)
    (work / 'lh/log').mkdir(parents=True)
    parallel(lambda g: lh_group(work, lh, ghc, *g), list(groups(lh)))
    for fq in tests.rglob('.liquid/*.hs.fq'):
        rel = fq.parent.parent.relative_to(tests) / fq.name[:-len('.hs.fq')]
        (work / 'lh/dump' / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(fq, work / 'lh/dump' / f'{rel}.fq')
        bfq = fq.with_suffix('.bfq')
        if bfq.exists():
            shutil.copyfile(bfq, work / 'lh/dump' / f'{rel}.bfq')


def lh_group(work, lh, ghc, name, args, modules):
    """Checks the modules of one LH test group with the plugin and `--save`, one at a time, to save each module's
    query (see `save_query`). The modules go in the order of their imports. A module that others of the group import
    is then compiled again without `--save`, to the end, as LH's tests compile it, into the group's build directory,
    work/lh/build/<group>: only these runs write there, so the modules that import it use a complete interface."""
    tests = lh / 'tests'
    build = work / 'lh/build' / name
    build.mkdir(parents=True, exist_ok=True)
    base = [ghc, '-package-env', str(work / 'lh/ghc.env'), *args]
    deps = group_imports(tests, args, modules)
    imports = set().union(*deps.values())
    with open(work / 'lh/log' / f'{name}.log', 'a') as log:
        for m in dependency_order(deps):
            if not save_query(base, build, m, module_file(tests, args, m), tests, log):
                log.write(f'{name}: {m}: ghc fails or times out before it saves the query\n')
                log.flush()
            if m in imports:
                ghc_until(None, [*base, '-outputdir', str(build), m], tests, log)


def module_file(tests, args, module):
    """The source of `module`, in one of the group's source directories, the `-i` arguments."""
    rel = module.replace('.', '/') + '.hs'
    dirs = [a[2:] for a in args if a.startswith('-i')]
    return next((tests / d / rel for d in dirs if (tests / d / rel).exists()), tests / rel)


def group_imports(tests, args, modules):
    """Each module of the group, with the modules of the group it imports."""
    pattern = re.compile(r'^import\s+(?:qualified\s+)?([\w.]+)', re.M)
    group = set(modules)
    deps = {}
    for m in modules:
        src = module_file(tests, args, m)
        text = src.read_text(errors='replace') if src.exists() else ''
        deps[m] = {i for i in pattern.findall(text) if i in group and i != m}
    return deps


def dependency_order(deps):
    """The modules, each after the ones it imports, else in their order."""
    order = {}

    def visit(m):
        if m not in order:
            order[m] = None
            for d in sorted(deps[m]):
                visit(d)
            del order[m]
            order[m] = True

    for m in deps:
        visit(m)
    return list(order)


def save_query(base, build, module, src, tests, log):
    """Checks `module`, whose source is `src`, with the plugin and `--save`, and returns whether the plugin has saved
    its query, `.liquid/<module>.hs.fq` (after the `.bfq`). All the dump needs is the query, so ghc is stopped once it
    has written it (see `frozen_with`): what LH does next, solving the query and, with `--save`, writing a prettified
    copy of it, takes most of the time, and with `--save` some modules hang.

    ghc builds in the group's build directory, `build`, without the module's own interface, so it checks the module;
    what it writes there is then deleted, as stopping it can leave an interface half written. `--save` goes in
    LIQUIDHASKELL_OPTS: in ghc's flags, as in another build directory, it would make ghc take the interfaces in
    `build` as out of date, and check those modules again."""
    fq = src.resolve().parent / '.liquid' / f'{src.name}.fq'
    iface = build / module.replace('.', '/')
    for old in [*fq.parent.glob(f'{src.name}.*'), *iface.parent.glob(f'{iface.name}.*')]:
        old.unlink()
    before = files(build)
    env = {**os.environ, 'LIQUIDHASKELL_OPTS': '--save'}
    cmd = [*base, '-outputdir', str(build), module]
    finished = ghc_until(lambda pid: frozen_with(pid, fq), cmd, tests, log, env)
    for f, mtime in files(build).items():
        if before.get(f) != mtime:
            f.unlink()
    return finished and fq.exists()


def files(directory):
    """The files under `directory`, with their modification times."""
    return {f: f.stat().st_mtime_ns for f in directory.rglob('*') if f.is_file()}


def ghc_until(done, cmd, cwd, log, env=None):
    """Runs ghc, `cmd`, its output to `log`, until it exits, `done(pid)` holds, or LH_TIMEOUT seconds pass; then stops
    it, with the processes it started. Returns whether it exited or `done` held."""
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    start = time.monotonic()
    finished = False
    while not finished and time.monotonic() - start < LH_TIMEOUT:
        finished = p.poll() is not None or bool(done and done(p.pid))
        time.sleep(0 if finished else 0.1)
    if p.poll() is None:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
    return finished


def frozen_with(pid, fq):
    """Whether the process group `pid` has written the query `fq`, after its `.bfq`, and is frozen, with neither file
    open, as its open files in /proc show; it is left frozen, to be stopped. LF writes the `.bfq` again once it finds
    the query unsafe, which stopping it can cut short, so the group is frozen, and let go on if it has either file
    open. Without /proc, it is taken to be still writing them, until it exits."""
    query = {str(fq), str(fq.with_suffix('.bfq'))}
    if not fq.exists() or writing(pid, query):
        return False
    os.killpg(pid, signal.SIGSTOP)
    if writing(pid, query):
        os.killpg(pid, signal.SIGCONT)
        return False
    return True


def writing(pid, paths):
    """Whether the process `pid` has any of `paths` open, as /proc shows; True if /proc can't tell."""
    try:
        return any(os.readlink(fd) in paths for fd in Path(f'/proc/{pid}/fd').iterdir())
    except OSError:
        return True


def lh_convert(work, rel):
    """Converts LH's query work/lh/dump/rel.fq (from rel.bfq if there is one) with fq2horn. Keeps it as lh/rel.fq.gz,
    and its `.bfq`, which LF solves faster, as lh/rel.bfq.gz; writes the conversion in LF's Horn syntax as
    lh/rel.lf.smt2.gz, and in ours as lh/rel.smt2.gz. Returns the problem, if any. A query that needs PLE is left out.
    LH's queries are big, and gzip, which every system has, makes them some 30 times smaller.

    fq2horn writes ours from the query in memory, with the sort variables of qualifiers as holes. LF checks each
    instance of a qualifier and drops those that don't sort, which LH's qualifiers rely on: its `Fst` takes any `y`
    for `(fst y)`. Holes are inferred, so `Fst` takes pairs only, as its instances do."""
    fq = work / 'lh/dump' / f'{rel}.fq'
    out = HERE / 'lh' / rel
    with tempfile.TemporaryDirectory() as tmp:
        lf = Path(tmp) / 'q.lf.smt2'
        ours = Path(tmp) / 'q.smt2'
        code, problem = fq2horn(work, fq, lf, ours)
        if code == 3:
            return []
        gzipped(fq, out.with_name(out.name + '.fq.gz'))
        if fq.with_suffix('.bfq').exists():
            gzipped(fq.with_suffix('.bfq'), out.with_name(out.name + '.bfq.gz'))
        if code in (0, 4):
            gzipped(lf, out.with_name(out.name + '.lf.smt2.gz'))
        if code == 0:
            gzipped(ours, out.with_name(out.name + '.smt2.gz'))
    return [f'{rel}: {problem.strip()}'] if problem else []


def gzipped(src, dst):
    """Writes the file `src` to `dst`, gzipped, without a time stamp, so the same file gives the same bytes."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(gzip.compress(src.read_bytes(), compresslevel=9, mtime=0))


def fq2horn(work, fq, lf, ours):
    """Converts LH's query `fq` with fq2horn to `lf`, in LF's Horn syntax, and to `ours`; returns fq2horn's exit code
    and the problem, if any."""
    code, err = run([str(work / 'fq2horn'), str(fq), str(lf), str(ours)], timeout=FQ2HORN_TIMEOUT,
                    memory=FQ2HORN_MEMORY)
    if code is None:
        return code, 'fq2horn times out'
    return code, (err.replace(f'{fq}: ', '') if code != 0 else '')


# --- liquid-haskell's test groups ----------------------------------------------------------------------------------
#
# How to compile each test group of liquid-haskell, from its `tests/tests.cabal`: a group's source directories,
# language, extensions, `ghc-options` (with its common stanzas) and packages. The test driver itself, `test-driver`, is
# left out. Conditionals are read as cabal does here: no flag is set (not `stack`, `measure-timings`, nor a group's
# own), and the compiler isn't older than 9. A dependency that is a package of LH's cabal project is named by its id in
# the project's package database, `-package-id <name>-<version>-inplace`, as the database may hold older versions too.

def groups(lh):
    """The test groups, as (name, ghc arguments, modules); a group that needs a project package that isn't built is
    named on stderr instead. The modules are separated by commas or spaces."""
    local = project_packages(lh)
    built = {os.path.basename(c)[:-len('.conf')] for c in glob.glob(str(lh / 'dist-newstyle/packagedb/*/*.conf'))}
    st = stanzas(lh / 'tests/tests.cabal')
    common = {name: f for kind, name, f in st if kind == 'common'}
    for kind, name, f in st:
        if kind != 'executable' or name == 'test-driver':
            continue
        merged = merge(common, f)
        args, missing = group_args(merged, local, built)
        if missing:
            print(f'gen.py: {name}: skipped: not built in LH\'s checkout: {", ".join(missing)}', file=sys.stderr)
            continue
        yield name, args, [m for x in items(merged.get('other-modules', [])) for m in x.split()]


def project_packages(lh):
    """The packages of LH's cabal project, as name -> version."""
    text = (lh / 'cabal.project').read_text()
    dirs = re.search(r'^packages:(.*?)^\S', text, re.S | re.M).group(1).split()
    out = {}
    for d in dirs:
        for cabal in (lh / d).glob('*.cabal'):
            f = fields(lines_of(cabal), {})
            out[f['name'][0]] = f['version'][0]
    return out


def stanzas(path):
    """The `common` and `executable` stanzas of a cabal file, as (kind, name, fields)."""
    ls = lines_of(path)
    out = []
    i = 0
    while i < len(ls):
        indent, text = ls[i]
        body, j = block(ls, i + 1, indent)
        words = text.split()
        if words[0] in ('common', 'executable'):
            out.append((words[0], words[1], fields(body, {})))
        i = j
    return out


def lines_of(path):
    """The lines of a cabal file without comments, as (indent, text)."""
    out = []
    for raw in open(path):
        text = raw.rstrip('\n')
        stripped = text.strip()
        if stripped and not stripped.startswith('--'):
            out.append((len(text) - len(text.lstrip(' ')), stripped))
    return out


def block(ls, i, indent):
    """The lines from i on that are indented more than `indent`, and the index after them."""
    j = i
    while j < len(ls) and ls[j][0] > indent:
        j += 1
    return ls[i:j], j


def fields(ls, out):
    """Collects the fields of a stanza's body into `out`, a dict of field name to a list of values, keeping the
    branches of conditionals that hold."""
    i = 0
    while i < len(ls):
        indent, text = ls[i]
        sub, j = block(ls, i + 1, indent)
        if text.startswith('if '):
            taken = holds(text[3:])
            if taken:
                fields(sub, out)
            if j < len(ls) and ls[j][1] == 'else' and ls[j][0] == indent:
                els, j = block(ls, j + 1, indent)
                if not taken:
                    fields(els, out)
        elif ':' in text:
            name, value = text.split(':', 1)
            out.setdefault(name.strip().lower(), []).append(' '.join([value.strip()] + [t for _, t in sub]))
        i = j
    return out


def holds(cond):
    """Evaluates a cabal condition with no flag set and a compiler of version 9 or later."""
    py = re.sub(r'(flag|impl)\([^)]*\)', 'False', cond)
    py = py.replace('&&', ' and ').replace('||', ' or ').replace('!', ' not ')
    return eval(py, {'__builtins__': {}}, {'False': False, 'True': True})


def merge(common, f):
    """A stanza's fields, with those of the common stanzas it imports first."""
    merged = {}
    for imp in items(f.get('import', [])):
        for k, v in common[imp].items():
            merged.setdefault(k, []).extend(v)
    for k, v in f.items():
        merged.setdefault(k, []).extend(v)
    return merged


def group_args(merged, local, built):
    """A group's ghc arguments, and the project packages it needs that aren't built."""
    args = ['-i'] + ['-i' + d for d in items(merged.get('hs-source-dirs', []))]
    args += ['-X' + x for x in items(merged.get('default-language', []))]
    args += ['-X' + x for x in items(merged.get('default-extensions', []))]
    args += items(merged.get('ghc-options', []), sep=None)
    missing = []
    for dep in items(merged.get('build-depends', [])):
        pkg = re.match(r'[A-Za-z0-9-]+', dep).group()
        if pkg not in local:
            args += ['-package', pkg]
        elif f'{pkg}-{local[pkg]}-inplace' in built:
            args += ['-package-id', f'{pkg}-{local[pkg]}-inplace']
        else:
            missing.append(pkg)
    return args, missing


def items(values, sep=','):
    """The items of a field's values, separated by `sep` (default: commas; None: spaces)."""
    return [x.strip() for v in values for x in v.split(sep) if x.strip()]


# --- Main ----------------------------------------------------------------------------------------------------------

def dumped(work, corpus, dump):
    """Runs `dump`, unless work/<corpus>/dump is there already; returns the queries in it to convert: paths without
    `.fq` for lh, and with `.smt2` for the others."""
    out = work / corpus / 'dump'
    if out.is_dir():
        print(f'gen.py: reusing the queries in {out}', file=sys.stderr)
    else:
        dump()
    if corpus == 'lh':
        return sorted(str(p.relative_to(out))[:-len('.fq')] for p in out.rglob('*.fq'))
    return sorted(str(p.relative_to(out)) for p in out.rglob('*.smt2'))


def generate(work, corpus):
    """Dumps one corpus, then converts its queries; returns the problems."""
    if corpus == 'lh':
        lh, ghc = lh_tools(work)
        rels = dumped(work, corpus, lambda: dump_lh(work, lh, ghc))
        one = lambda rel: lh_convert(work, rel)  # noqa: E731
    else:
        fq2horn_tool(work)
        sysroot = flux_sysroot(work)
        dump = {'flux': dump_flux, 'tock': dump_tock}[corpus]
        rels = dumped(work, corpus, lambda: dump(work, sysroot))
        one = lambda rel: convert(work, corpus, rel)  # noqa: E731
    shutil.rmtree(HERE / corpus, ignore_errors=True)
    return [p for ps in parallel(one, rels) for p in ps]


def main():
    corpora = sys.argv[1:]
    if {'-h', '--help'} & set(corpora):
        print(__doc__.strip())
        return
    if not corpora or any(c not in CORPORA for c in corpora):
        sys.exit(f'usage: {sys.argv[0]} flux|tock|lh ...')
    keep = os.environ.get('KEEP_WORK')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(keep).expanduser().resolve() if keep else Path(tmp)
        for corpus in corpora:
            (work / corpus).mkdir(parents=True, exist_ok=True)
            problems = generate(work, corpus)
            for p in sorted(problems):
                print(p, file=sys.stderr)
            print(f'{corpus}: {len(ours(corpus))} queries, {len(problems)} problems')


if __name__ == '__main__':
    main()
