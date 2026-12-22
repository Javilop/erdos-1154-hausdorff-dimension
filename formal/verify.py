"""Re-elaborate the original and two intentionally altered statements, one at a time."""
from pathlib import Path
import os
import re
import subprocess
import sys

source = Path(__file__).with_name("FiniteCore.lean").read_text(encoding="utf-8")
environment = dict(os.environ, LEAN_NUM_THREADS="1")
reports = (
    "width_empty", "width_mono", "width_keep", "realize", "exception_bound",
    "color_slice", "epoch_bound", "full_width", "width_union", "equal_level",
    "later_level", "simultaneous", "batch_pigeonhole"
)


def check(text):
    return subprocess.run(
        ["lean", "-j1", "--stdin"], input=text, text=True, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )


ok = check(source)
print(ok.stdout, end="")
if ok.returncode or "warning" in ok.stdout:
    sys.exit("The original must succeed without warnings.")
for name in reports:
    line = f"'Erdos1154.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if line not in ok.stdout.splitlines():
        sys.exit(f"Unexpected axiom report for {name}.")
print(f"{len(reports)} standard axiom reports")

for name, old, new in [
    ("full_width", "Finset (Finset W)) = b + 1 := by", "Finset (Finset W)) = b + 2 := by"),
    ("simultaneous", "(D i).card < width B) :", "(D i).card ≤ width B) :"),
]:
    if source.count(old) != 1:
        sys.exit(f"Missing unique test site in {name}.")
    bad = check(source.replace(old, new))
    begin = source.index(f"theorem {name} ")
    finish = source.index("\n\n", begin)
    start_line = source.count("\n", 0, begin) + 1
    end_line = source.count("\n", 0, finish) + 1
    error_lines = [int(x) for x in re.findall(r":(\d+):\d+: error", bad.stdout)]
    if (bad.returncode != 1 or not error_lines
            or any(not start_line <= k <= end_line for k in error_lines)):
        print(bad.stdout)
        sys.exit(f"The altered {name} statement was not rejected as expected.")
    print(f"Rejected altered {name}")
