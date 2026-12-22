# Finite lemmas for Erdős #1154

[FiniteCore.lean](FiniteCore.lean) checks the finite arguments below. It does not formalize the iteration, continuous reading, dimension estimates, or independence.

* The norm of a bounded family of options is the least size of a set of words which no option contains. The full family with size cap `b` smaller than the alphabet has norm exactly `b+1`. The file proves monotonicity, subadditivity, the cost of imposing a requirement, and the bound on the loss from passing to one colour.
* `equal_level` and `later_level` prove the two game alternatives at a fixed history. Use the integer ceiling of the designated lower bound for `q` and the integer floor of the later budget for `b`. The predicate can be any set of winning continuations. `simultaneous` bounds the norm after imposing finitely many requirements on a legal subfamily and guarantees a surviving option when the combined cost is strictly below the norm.
* `exception_bound` counts heavy cells by double counting an arbitrary finite incidence relation. The per-pair upper bound on the number of cells is an input.
* `batch_pigeonhole` extracts two paths in distinct batches registering double hits in one bucket. `epoch_bound` gives the ceiling `J^3 H^2 K` for the number of selected indices, assuming at most `K` indices can register a given separated pair in one bucket. Indexing the selections permits repeated parameter values. Each selection may use a different path in each batch.

Use Lean 4.36.0 and Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Run these commands from this folder.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' FiniteCore.lean)
lake build FiniteCore
bash ci/check.sh
```

The script also runs a fresh kernel replay of the finite module.

[verify.py](verify.py) checks 13 axiom reports against the standard list `propext`, `Classical.choice`, `Quot.sound`. It also tests two altered statements independently in memory. Incrementing the full norm and allowing the combined cost to equal the norm must each produce errors in the altered theorem. All runs are sequential.
