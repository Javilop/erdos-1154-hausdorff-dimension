"""Re-elaborate each source, check its reports and reject altered statements."""
from pathlib import Path
import os
import re
import subprocess
import sys

environment = dict(os.environ, LEAN_NUM_THREADS="1")
reports = {
    "FiniteCore": (
        "width_empty width_mono width_keep realize exception_bound color_slice "
        "epoch_bound full_width width_union equal_level later_level simultaneous batch_pigeonhole"
    ),
    "TwoInputs": "inverse_diameter residue_inj cell_residue_inj double_hit_bound",
    "Dimension": (
        "visits_null square_cost slalom_cost visits_shift slalom_null slalom_dim_zero "
        "line_mono line_cap images_subset_iff small_iff_union square_lower ring_square_bound "
        "ring_square_growth dichotomy ring_dichotomy field_dichotomy "
        "erdos_1154_i_neg_of_estimates erdos_1154_ii_neg_of_estimates "
        "small_of_trapping union_of_trapping conclusions_of_trapping"
    ),
}

controls = {
    "FiniteCore": [
        ("full_width", "Finset (Finset W)) = b + 1 := by", "Finset (Finset W)) = b + 2 := by"),
        ("simultaneous", "(D i).card < width B) :", "(D i).card ≤ width B) :"),
    ],
    "TwoInputs": [
        ("inverse_diameter", "(hs : h ≤ |x-y|)", "(hs : h ≤ 1)"),
        ("double_hit_bound", "T.card ^ 2 * M.toNat ^ 2", "T.card * M.toNat ^ 2"),
    ],
    "Dimension": [
        ("square_cost", "(hd : 2 ≤ B*d)", "(hd : 1 ≤ B*d)"),
        ("slalom_dim_zero", "width n ≤ 2 ^ B n", "width n ≤ 2 ^ (B n * B n)"),
        ("ring_square_bound", "min (3*lineDim R)", "min (4*lineDim R)"),
        ("conclusions_of_trapping", "(ht : Trapping)", "(ht : True)"),
    ],
}


def check(text):
    return subprocess.run(
        ["lean", "-j1", "--stdin"], input=text, text=True, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )


def reject(source, name, old, new):
    # Only mutate inside this theorem. The error must be in the altered proof.
    begin = source.index(f"theorem {name} ")
    finish = source.index("\n\n", begin)
    theorem = source[begin:finish]
    if theorem.count(old) != 1:
        sys.exit(f"Missing unique test site in {name}.")
    front = source[:begin] + theorem.replace(old, new)
    # Subsequent theorems use this statement. Omit them from the negative run.
    bad = check(front + "\n")
    start_line = source.count("\n", 0, begin) + 1
    end_line = source.count("\n", 0, finish) + 1
    lines = [int(x) for x in re.findall(r":(\d+):\d+: error", bad.stdout)]
    if (bad.returncode != 1 or not lines
            or not any(start_line <= k <= end_line for k in lines)
            or any(k < start_line for k in lines)):
        print(bad.stdout)
        sys.exit(f"The altered {name} statement was not rejected as expected.")
    print(f"Rejected altered {name}")


for module, names in reports.items():
    source = Path(__file__).with_name(module + ".lean").read_text(encoding="utf-8")
    ok = check(source)
    print(ok.stdout, end="")
    if ok.returncode or "warning" in ok.stdout:
        sys.exit(f"The original {module} must succeed without warnings.")
    expected = []
    for name in names.split():
        deps = "propext" if name == "visits_shift" else "propext, Classical.choice, Quot.sound"
        expected.append(f"'Erdos1154.{name}' depends on axioms: [{deps}]")
    actual = [line for line in ok.stdout.splitlines() if "depends on axioms" in line]
    if sorted(actual) != sorted(expected):
        sys.exit(f"Unexpected axiom report in {module}.")
    print(f"{module}: {len(expected)} standard axiom reports")
    for args in controls[module]:
        reject(source, *args)
