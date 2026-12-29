"""Check nominal declaration kind identities at entry and linked source sites."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HIGH = "mod owner:\n    pub struct box 'f 'a {v:'f 'a}"
LOW = "struct box 'a {v:'a}"
CASES = [
    (HIGH + '\n' + LOW + '\nour f(x:box int)=7\nsay 3', '3', False),
    (HIGH + '\n' + LOW + '\nour f(x:box int)=x.v\nsay: f (box {v:7})', '7', False),
    (HIGH + '\nour f(x:owner::box int int)=7\nsay 3', None, False),
    (HIGH + '\n    our f(x:box int int)=7\nsay 3', None, False),
    (HIGH + '\nuse owner::box\nour f(x:box int int)=7\nsay 3', None, False),
    (HIGH + '\n' + LOW + '\nour f(x:owner::box int int)=7\nsay 3', None, False),
    (HIGH + '\nour f(x:owner::box list int)=7\nsay 3', '3', True),
    (HIGH + '\nuse owner::box\nour f(x:box list int)=7\nsay 3', '3', True),
    (HIGH + '\n    pub read(x:box list int)=x.v\nsay: owner::read (owner::box {v:[7]})', '[7]', False),
    ("mod owner:\n    pub type box 'f 'a='f 'a\n" + LOW + '\nour f(x:box int)=7\nsay 3', '3', True),
    ("struct box 'f 'a {v:'f 'a}\nour f(x:box int int)=7\nsay 3", None, True),
]


def observe(cli, cwd, flags):
    proc = subprocess.run([str(cli), *flags, 'main.yu'], cwd=cwd,
                          capture_output=True, text=True, timeout=20,
                          env={**os.environ, 'YUAMI_CACHE': 'off', 'YULANG_CACHE': 'off'})
    return dict(rc=proc.returncode, out=proc.stdout, err=proc.stderr.replace(str(cwd) + os.sep, ''))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('candidate', type=lambda p: Path(p).resolve())
    ap.add_argument('--before', type=lambda p: Path(p).resolve())
    ap.add_argument('--json', type=Path)
    args = ap.parse_args()
    records, failures = [], []
    for linked in (False, True):
        for source, expect, unchanged in CASES:
            # The owner module is physically distinct from the entry in the
            # linked variant, with a different source root and identical name.
            if linked and source.startswith(HIGH):
                entry = 'mod owner;\n' + source[len(HIGH)+1:]
                if entry.startswith('mod owner;\n    '):
                    continue  # Internal module case is already tested inline.
                owner = HIGH.split('\n    ', 1)[1] + '\n'
            elif linked:
                continue
            else:
                entry, owner = source, None
            with TemporaryDirectory() as folder:
                root = Path(folder)
                (root / 'main.yu').write_text(entry + '\n')
                if owner:
                    (root / 'owner.yu').write_text(owner)
                for flags in (['check', '--types-full'], ['run', '--print-roots']):
                    before = observe(args.before, root, flags) if args.before else None
                    after = observe(args.candidate, root, flags)
                    if expect is None:
                        start = entry.index('int int')
                        first = f'main.yu:{start}..{start+3}: InconsistentKinds '
                        ok = after['rc'] == 1 and not after['out'] and after['err'].startswith(first)
                    else:
                        ok = after['rc'] == 0 and not after['err'] and (flags[0] == 'check' or after['out'] == expect+'\nrun roots [()]\n')
                    if expect is not None and flags[0] == 'check' and source.startswith(HIGH):
                        # The resolved higher kind also makes the whole type
                        # available; an ellipsis is not a positive type oracle.
                        if expect == '[7]':
                            ok = ok and after['out'] == 'owner::read: owner::box list int -> list int\n'
                        elif 'list int' in entry:
                            ok = ok and after['out'] == 'f: owner::box list int -> int\n'
                        elif 'our f(x:box int)' in entry:
                            ok = ok and after['out'] == 'f: box int -> int\n'
                    restored_type = source.startswith(HIGH) and expect == '3' and 'list int' in entry and flags[0] == 'check'
                    if unchanged and before is not None and not restored_type:
                        ok = ok and before == after
                    record = dict(linked=linked, source=entry, flags=flags, before=before, after=after)
                    records.append(record)
                    if not ok:
                        failures.append(record)
    if args.json:
        args.json.write_text(json.dumps(records, indent=2, ensure_ascii=False)+'\n')
    if failures:
        raise SystemExit(json.dumps(failures, indent=2, ensure_ascii=False))
    print(f'PASS {len(records)} nominal kind identity CLI observations')


if __name__ == '__main__':
    main()
