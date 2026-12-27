# Run only for an existing verification tree owned by this project.
from pathlib import Path
from datetime import datetime, timezone
import sys
import time

root = int(sys.argv[1])
me = Path.cwd()
if Path(f"/proc/{root}/cwd").resolve() != me:
    raise SystemExit("Expected this project's live verification process")
def children(pid):
    found = {pid}
    for file in Path(f"/proc/{pid}/task").glob("*/children"):
        try:
            sub = file.read_text().split()
        except OSError:
            continue
        for child in map(int,sub):
            if child not in found:
                found.update(children(child))
    return found
def sample():
    rss = 0
    names = []
    for pid in children(root):
        try:
            status = Path(f"/proc/{pid}/status").read_text().splitlines()
            name = status[0].split()[1]
            rss += sum(int(x.split()[1]) for x in status if x.startswith("VmRSS:"))
            if name in ("lean","lake","leanexport","con-ron","bwrap"):
                names.append(name)
        except (OSError, IndexError):
            continue
    return '+'.join(sorted(names)) or 'other',rss
def stamp():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
print("Sampled tree RSS, KiB, one-second intervals. Shared pages can be counted repeatedly.")
print("UTC, elapsed seconds, phase, observed tools, current KiB, phase peak KiB")
start = time.monotonic()
last = ''
peaks = {}
while Path(f"/proc/{root}").exists():
    phase = "compare" if Path("docs/verification/comparator.log").exists() else "late-build-or-audit"
    names,rss = sample()
    peaks[phase] = max(rss,peaks.get(phase,0))
    row = f"{phase} {names}"
    if row != last:
        print(stamp(),round(time.monotonic()-start,2),row,rss,peaks[phase],flush=True)
    last = row
    time.sleep(1)
print(stamp(),"End of observed run. Sampled peaks in KiB",peaks)
