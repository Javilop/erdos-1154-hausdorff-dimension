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
    "PureReading": (
        "Reading.target_slack Reading.Condition.retain Reading.paste "
        "Reading.leftover Reading.late_decision Reading.read_above "
        "Reading.pure_reading Reading.mem_front Reading.finite_table"
    ),
    "Fusion": (
        "Reading.target_mono Reading.budget Reading.Condition.thin "
        "Reading.Sequence.stable Reading.Sequence.all_live Reading.Sequence.accumulated "
        "Reading.Sequence.transfer Reading.Sequence.fusion Reading.simultaneous"
    ),
    "Arena": (
        "Arena.finite_closure Arena.extend Arena.run_exists "
        "Arena.common_cost Arena.sum_cost Arena.common_bound "
        "Arena.based_common Arena.simultaneous_avoidance"
    ),
    "Persistence": (
        "Arena.reads_restrict Arena.prefix_supports Arena.choose_dependencies "
        "Arena.close_support Arena.fill_at Arena.mem_badRows "
        "Arena.row_bound Arena.row_iff_run Arena.trace_row "
        "Arena.no_hit_iff_empty Arena.finite_certificate Arena.uniform_certificates "
        "Arena.local_exclusion Arena.eventual_miss Arena.splice_eq "
        "Arena.freeze_based Arena.freeze_run Arena.frozen_certificate "
        "Arena.simultaneous_certificates Arena.missing_dependency Arena.pointwise_not_uniform"
    ),
    "Batch": (
        "Arena.determine Arena.compress Arena.shared_continuation "
        "Arena.grow_batches Arena.epoch_of_fresh Arena.slalom_epoch"
    ),
    "Epoch": (
        "Arena.Light.decay Arena.Light.few Arena.sparse_of_light "
        "Arena.marked_epoch"
    ),
    "Restart": (
        "Arena.per_level Arena.cumulative Arena.stabilizes "
        "Arena.cost_bound Arena.stable_visit"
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
    "PureReading": [
        ("target_slack", "2 * target B d k ≤", "4 * target B d k ≤"),
        ("finite_table", "∃ t U x, Live V u t ∧ Sub U V t ∧ Condition B t U ∧ P t U x)", "∃ t U x, Live V u t ∧ Sub U V t ∧ Condition B t U ∧ (P t U x ∨ t = u))"),
    ],
    "Fusion": [
        ("budget", "2 ^ l * target", "2 ^ (l+1) * target"),
        ("simultaneous", "hD : ∀ i, DenseOpen B (D i)", "hD : ∀ i, 0 < i → DenseOpen B (D i)"),
    ],
    "Arena": [
        ("sum_cost", "large : 2*k ≤ q", "large : k ≤ q"),
        ("simultaneous_avoidance", "→ target j x) :", "→ target j x ∨ j = 0) :"),
    ],
    "Persistence": [
        ("row_iff_run", "closed : t.Closed P", "closed : ∀ i ∈ t.moves, ∀ j ∈ P i, j ∈ t.moves ∨ j ∉ t.moves"),
        ("trace_row", "small : ∀ i x, A i x ⊆ alphabet i", "small : ∀ i x, alphabet i ⊆ A i x"),
        ("no_hit_iff_empty", "sub : s ⊆ t.moves", "sub : t.moves ⊆ s"),
        ("finite_certificate", "badRows A alphabet t hit = ∅", "badRows A alphabet t hit ≠ ∅"),
        ("uniform_certificates", "∀ m ≥ m₀, ¬ test m x", "∀ m > m₀, ¬ test m x"),
        ("local_exclusion", "legal : ∀ i ∈ t.moves, x i ∈ A i x", "legal : ∀ i ∈ s, x i ∈ A i x"),
        ("eventual_miss", "m₀ ≤ bucket n", "m₀ ≤ bucket n + 1"),
        ("frozen_certificate", "initial : ∀ i ∈ F, ∀ j, r j i → j ∈ F", "initial : ∀ i ∈ F, ∀ j, r j i → i ∈ F"),
        ("simultaneous_certificates", "∀ m ≥ m₀, group m = j → ¬ test m x) :", "∀ m > m₀, group m = j → ¬ test m x) :"),
        ("pointwise_not_uniform", "¬ (∃ m₀, ∀ x, ∀ m ≥ m₀, ¬ firstOne m x)", "(∃ m₀, ∀ x, ∀ m ≥ m₀, ¬ firstOne m x)"),
    ],
    "Batch": [
        ("determine", "same : ∀ i, low i → x i = y i", "same : ∀ i, ¬ low i → x i = y i"),
        ("slalom_epoch", "widthA : ∀ x, 3 * J * H < width", "widthA : ∀ x, J * H < width"),
    ],
    "Epoch": [
        ("Light.few", "budget : c ^ K * p.card < d ^ K", "budget : c ^ K * p.card ≤ d ^ K"),
        ("marked_epoch", "marks : ∀ m, Light (pairs m) (two m) (c m) (d m) K S", "marks : ∀ m, Light (pairs m) (two m) (c m) (d m) (K - 1) S"),
    ],
    "Restart": [
        ("cumulative", "∏ i ∈ range k, (1+C i) :=", "∏ i ∈ range k, C i :="),
        ("stable_visit", "often : ∀ j n, ∃ t ≥ n, visit t = j", "often : ∀ j n, ∃ t ≤ n, visit t = j"),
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
        if name in {"Reading.target_slack", "Reading.target_mono", "Reading.budget", "Arena.grow_batches"}:
            deps = "propext, Quot.sound"
        expected.append(f"'Erdos1154.{name}' depends on axioms: [{deps}]")
    actual = [line for line in ok.stdout.splitlines() if "depends on axioms" in line]
    if sorted(actual) != sorted(expected):
        sys.exit(f"Unexpected axiom report in {module}.")
    print(f"{module}: {len(expected)} standard axiom reports")
    for args in controls[module]:
        reject(source, *args)
