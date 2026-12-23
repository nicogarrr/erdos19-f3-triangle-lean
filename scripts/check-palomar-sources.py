#!/usr/bin/env python3
"""Check local Palomar source constraints. Not the registry preflight."""

import argparse
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = (
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Challenge.lean',
    'Solution.lean', 'comparator.json', 'formalization.yaml', 'LICENSE',
)
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def check_sources():
    errors = []
    paths = []
    for directory, dirs, files in os.walk(ROOT, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d not in {'.git', '.lake'})
        for name in sorted(files):
            if not name.endswith('.lean'):
                continue
            path = Path(directory, name)
            relative = path.relative_to(ROOT)
            if path.is_symlink():
                errors.append(f'{relative}: Lean source is a symlink')
                continue
            raw = path.read_bytes()
            lines = raw.splitlines()
            line_limit = 1000 if relative == Path('Challenge.lean') else 10000
            if len(lines) > line_limit:
                errors.append(f'{relative}: {len(lines)} lines exceeds {line_limit}')
            if relative == Path('Challenge.lean') and len(raw) > 100 * 1024:
                errors.append(f'{relative}: {len(raw)} bytes exceeds 100 KiB')
            if not lines or lines[0] != b'module':
                errors.append(f'{relative}: first line must be module for this project')
            paths.append((len(lines), str(relative)))
    return paths, errors


def submission_files():
    errors = [f'{name}: missing or not a regular file' for name in REQUIRED
              if not (ROOT / name).is_file() or (ROOT / name).is_symlink()]
    try:
        config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
        if config['challenge_module'] != 'Challenge' or config['solution_module'] != 'Solution':
            errors.append('comparator.json: wrong module names')
        if config['theorem_names'] != ['EFLF3.f3_triangle_low']:
            errors.append('comparator.json: wrong formal theorem of record')
        if set(config['permitted_axioms']) != STANDARD_AXIOMS:
            errors.append('comparator.json: permitted axioms must match the project whitelist')
        if 'external_kernels' in config:
            errors.append('comparator.json: external_kernels is not a submission field')
    except (OSError, ValueError, TypeError, KeyError) as error:
        errors.append(f'comparator.json: {error}')
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--submission', action='store_true',
                        help='also require final submission files; does not contact Palomar')
    args = parser.parse_args()
    paths, errors = check_sources()
    if args.submission:
        errors.extend(submission_files())
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    longest = max(paths, default=(0, '(none)'))
    print(f'Checked {len(paths)} Lean source files; longest is {longest[1]} ({longest[0]} lines).')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
