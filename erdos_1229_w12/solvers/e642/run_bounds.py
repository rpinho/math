"""Run all (n,c) subproblems and check exit statuses."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time

directory = Path('cert')
directory.mkdir(exist_ok=True)
start = time.monotonic()


def run(case):
    n, c = case
    output = subprocess.run(['./bounds', str(n), str(c)], capture_output=True, text=True)
    (directory / f'b{n}-{c}.log').write_text(output.stdout)
    if output.stderr:
        print(output.stderr, flush=True)
    output.check_returncode()
    fields = output.stdout.split()
    if len(fields) != 8 or fields[:2] != [str(n), str(c)] or fields[6] != '0':
        raise RuntimeError(case)


cases = [(n, c) for n in range(9, 24) for c in range(8, n)]
with ThreadPoolExecutor(max_workers=8) as pool:
    list(pool.map(run, reversed(cases)))
elapsed = time.monotonic() - start
print(f'Closed all {len(cases)} cases in {elapsed:.3f} s')
(directory / 'seconds.txt').write_text(f'{elapsed:.6f}\n')
