#!/usr/bin/env python3
"""Replay the Gemini Wave 10 Lean snapshot and the separate B0820 header."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SWARM = ROOT / 'mass_gap_swarm_20261221'
DATA = ROOT / 'data' / 'wilson_wave10_lean.json'
SOURCE = ROOT.parent / 'yang_mills_mass_gap/circle/plaquette_gap_20261211/physical'
VERSION = '4.28.0'
# Pin the cohort explicitly so that later waves cannot enter the totals.
F = ('FrontierReductions', 'SwarmBreakthroughs', 'SwarmWave3', 'SwarmWave4',
     'SwarmWave5', 'SwarmWave6', 'SwarmWave6D', 'SwarmWave7', 'SwarmWave8',
     'SwarmWave8A', 'SwarmWave8D', 'SwarmWave9', 'SwarmWave10AD', 'SwarmWave10BC')
C = tuple('CheckWilsonStrongB' + n for n in ('0815', '0817', '0819', '0820'))
RECT = ('RectTrace', 'RectGrowth', 'RectTail', 'Rect75', 'Rect78', 'RectAll', 'RectThermal')
LOCAL = ('WilsonShiftedResolvent', 'WilsonEntropyExtension')
IMPORTED = ['UnifiedTheory.Audit.WilsonShiftedResolvent.' + name for name in
            ('inverse_chord', 'chord_expectation', 'centered_contraction',
             'layer_pairs', 'missing_pairs')]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PRINT = re.compile(r"'([\w.]+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs(source):
    """Return the exact bytes to compile. Keep the local import hierarchy."""
    deps = {m + '.lean': (source/'fourlink'/(m + '.lean')).read_bytes() for m in RECT}
    deps.update({f'UnifiedTheory/Audit/{m}.lean':
                 (ROOT/'UnifiedTheory/Audit'/(m + '.lean')).read_bytes() for m in LOCAL})
    targets = {}
    for folder, group in [('route_f_formal_comp', F), ('route_c_crossover', C)]:
        for m in group:
            name = f'{folder}/{m}.lean'
            targets[name] = (SWARM/name).read_bytes()
    return deps, targets


def snapshot(deps, targets):
    """Read the column-zero theorem declarations and print commands in this cohort."""
    project = {n: (ROOT/n).read_bytes() for n in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')}
    require(project['lean-toolchain'].decode().strip() == f'leanprover/lean4:v{VERSION}', 'toolchain')
    result = {}
    seen = set()
    for name, data in targets.items():
        stem = Path(name).stem
        text = data.decode()
        namespaces = re.findall(r'^namespace +(\S+)', text, re.M)
        require(len(namespaces) == 1, f'{name}: unexpected namespace layout')
        names = [namespaces[0] + '.' + t for t in re.findall(r'^theorem +(\S+)', text, re.M)]
        require(names and len(set(names)) == len(names) and seen.isdisjoint(names), name)
        seen.update(names)
        imported = IMPORTED if stem in C[1:] else []
        actual = re.findall(r'^#print axioms +(\S+)', text, re.M)
        wanted = names + imported
        require(len(actual) == len(wanted) and all(
            a in (w, w.rsplit('.', 1)[1]) for a, w in zip(actual, wanted)),
            f'{name}: theorem declarations and #print axioms commands disagree')
        result[stem] = dict(source=name, sha256=sha256(data).hexdigest(),
                            count=len(names), theorems=names, imported_prints=imported)
    n_f, n_c, extra = (sum(result[m]['count'] for m in group) for group in (F, C[:-1], C[-1:]))
    require((n_f, n_c, extra) == (384, 17, 9), 'unexpected cohort size')
    return dict(lean=VERSION, project_sha256={k: sha256(v).hexdigest() for k, v in project.items()},
                dependency_sha256={k: sha256(v).hexdigest() for k, v in deps.items()},
                route_f=n_f, route_c_through_0819=n_c, wave10=n_f+n_c,
                b0820=extra, total=len(seen), targets=result)


def parse_log(log, stem):
    """Read every complete, possibly multiline Lean report. Fail on stray diagnostics."""
    reports = {}
    pos = 0
    for match in PRINT.finditer(log):
        require(not log[pos:match.start()].strip(), f'{stem}: {log[pos:match.start()]}')
        name, raw = match.groups()
        require(name not in reports, f'{stem}: duplicate {name}')
        axioms = sorted(s.strip() for s in raw.split(',')) if raw else []
        require(set(axioms) <= AXIOMS, f'{name}: unexpected axioms {axioms}')
        reports[name] = axioms
        pos = match.end()
    require(not log[pos:].strip(), f'{stem}: {log[pos:]}')
    return reports


def audit(sources, logs):
    """Compare the qualified names Lean actually emitted with each source manifest."""
    profiles = Counter()
    imports = Counter()
    hashes = {}
    for stem, row in sources['targets'].items():
        reports = parse_log((logs/(stem + '.log')).read_text(), stem)
        require(set(reports) == set(row['theorems'] + row['imported_prints']),
                f'{stem}: missing or unexpected axiom report')
        profiles.update(', '.join(reports[n]) for n in row['theorems'])
        imports.update(row['imported_prints'])
        # Stable under line wrapping and ordering differences between workers.
        hashes[stem] = sha256(json.dumps(reports, sort_keys=True).encode()).hexdigest()
    require(imports == Counter({n: 3 for n in IMPORTED}), 'imported print counts')
    return dict(sources=sources, allowed_axioms=sorted(AXIOMS),
                local_axiom_profiles=dict(profiles), excluded_imported_prints=dict(imports),
                target_prints=sum(profiles.values()) + sum(imports.values()),
                normalized_report_sha256=hashes)


def replay(deps, targets, sources):
    """Use one Lake environment and fresh private oleans for all nine support modules."""
    with tempfile.TemporaryDirectory(prefix='wilson-wave10-') as tmp:
        work = Path(tmp)
        for name, data in {**deps, **targets}.items():
            dest = work/name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        subprocess.run(['lake', 'env', 'bash', '-euc', r'''
            cd "$1"
            export LEAN_PATH="$PWD:$LEAN_PATH"
            lean --version > lean.version
            n=$2
            shift 2
            for file in "$@"; do
                stem=${file##*/}
                log=${stem%.lean}.log
                echo "Checking $file" >&2
                opts=(-j2)
                if (( n > 0 )); then
                    opts+=(-o "${file%.lean}.olean")
                    n=$((n-1))
                fi
                lean "${opts[@]}" "$file" > "$log" 2>&1 || { cat "$log" >&2; exit 1; }
            done
        ''', '_', tmp, str(len(deps)), *deps, *targets], cwd=ROOT, check=True)
        require((work/'lean.version').read_text().startswith(f'Lean (version {VERSION},'), 'Lean version')
        for name in deps:
            stem = Path(name).stem
            parse_log((work/(stem + '.log')).read_text(), stem)
        return audit(sources, work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=SOURCE, help='companion Wilson physical/ directory')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--sources-only', action='store_true', help='check input hashes and names without Lean')
    group.add_argument('--write', action='store_true', help='refresh the record after a successful replay')
    args = parser.parse_args()
    deps, targets = inputs(args.source)
    sources = snapshot(deps, targets)
    if not args.write:
        saved = json.loads(DATA.read_text())
        require(sources == saved['sources'], 'source manifest differs from the saved audit')
    if args.sources_only:
        print('Wave 10 and B0820 source hashes and declarations match. Lean was not run.')
        return
    record = replay(deps, targets, sources)
    if args.write:
        DATA.write_text(json.dumps(record, sort_keys=True, indent=2) + '\n')
    else:
        require(saved == record, 'axiom reports differ from the saved audit')
    print('Lean 4.28.0 checked 401 + 9 theorems in 18 files. Excluded 15 repeated imported reports.')


if __name__ == '__main__':
    main()
