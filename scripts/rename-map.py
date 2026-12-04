"""Validate a renaming map for `scripts/check.sh --rename MAPFILE` and print it normalised.

MAPFILE has one renaming per line, `OLD NEW` (separated by blanks or a tab); blank lines
and lines starting with `#` are ignored. OLD and NEW are Lean identifiers without dots
(`old_name_stmt`) or dotted names that differ only in their last component
(`FMS.Statements.old_name_stmt`); only the last component is renamed. The renaming
acts on name components: every constant one of whose components is OLD is renamed by
replacing that component with NEW (in the Lean serialisation of StmtDeps.lean), and every
identifier token OLD is replaced by NEW (in statement code, stmt-hashes.pl).

The map must be a partial injection whose domain and range are disjoint: no OLD twice, no
NEW twice, no name both an OLD and a NEW, OLD different from NEW. A `_stmt` name must be
renamed to a `_stmt` name and vice versa (a statement cannot stop being one, or start).

Prints `OLD NEW` per entry (last components only) and exits 0, or prints the problems on
stderr and exits 1.
"""
import re
import sys
from pathlib import Path

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def component(name, where, problems):
    parts = name.split(".")
    if not all(IDENT.fullmatch(p) for p in parts):
        problems.append(f"{where}: {name!r} is not a Lean name of plain identifiers")
        return None, None
    return parts[:-1], parts[-1]


def main(path):
    problems = []
    pairs = []
    for n, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        fields = line.split()
        where = f"{path}:{n}"
        if len(fields) != 2:
            problems.append(f"{where}: expected `OLD NEW`, found {len(fields)} fields")
            continue
        (po, o), (pn, nw) = (component(f, where, problems) for f in fields)
        if o is None or nw is None:
            continue
        if po != pn:
            problems.append(f"{where}: {fields[0]} and {fields[1]} differ before the last component")
        if o == nw:
            problems.append(f"{where}: {o} is renamed to itself")
        if o.endswith("_stmt") != nw.endswith("_stmt"):
            problems.append(f"{where}: {o} -> {nw} adds or removes the `_stmt` suffix")
        pairs.append((o, nw, where))
    olds, news = {}, {}
    for o, nw, where in pairs:
        if o in olds and olds[o] != nw:
            problems.append(f"{where}: {o} is renamed twice ({olds[o]}, {nw})")
        if nw in news and news[nw] != o:
            problems.append(f"{where}: {nw} is the new name of both {news[nw]} and {o}")
        olds[o] = nw
        news[nw] = o
    for name in sorted(set(olds) & set(news)):
        problems.append(f"{name} is both an old and a new name (chains and swaps are not allowed)")
    if not olds:
        problems.append(f"{path}: empty renaming map")
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    for o in sorted(olds):
        print(o, olds[o])
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: rename-map.py MAPFILE")
    sys.exit(main(sys.argv[1]))
