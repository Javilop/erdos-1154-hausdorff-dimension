# Lean verification for Erdős #1154

## Finite game and incidence lemmas

[FiniteCore.lean](FiniteCore.lean) checks the finite arguments below. It does not formalize the iteration, continuous reading, dimension estimates, or independence.

* The norm of a bounded family of options is the least size of a set of words which no option contains. The full family with size cap `b` smaller than the alphabet has norm exactly `b+1`. The file proves monotonicity, subadditivity, the cost of imposing a requirement, and the bound on the loss from passing to one colour.
* `equal_level` and `later_level` prove the two game alternatives at a fixed history. Use the integer ceiling of the designated lower bound for `q` and the integer floor of the later budget for `b`. The predicate can be any set of winning continuations. `simultaneous` bounds the norm after imposing finitely many requirements on a legal subfamily and guarantees a surviving option when the combined cost is strictly below the norm.
* `exception_bound` counts heavy cells by double counting an arbitrary finite incidence relation. The per-pair upper bound on the number of cells is an input.
* `batch_pigeonhole` extracts two paths in distinct batches registering double hits in one bucket. `epoch_bound` gives the ceiling `J^3 H^2 K` for the number of selected indices, assuming at most `K` indices can register a given separated pair in one bucket. Indexing the selections permits repeated parameter values. Each selection may use a different path in each batch.

## Two affine evaluations

[TwoInputs.lean](TwoInputs.lean) gives an explicit version of the two-hit bound in Section 2. Take a finite set of target centres $T$, radius $r$, a grid of closed squares of side $\delta>0$ and inputs with $|x|\le 1$ and $0<h\le\min(1,|x-y|)$. Count squares containing some parameter $(u,v)$ such that $ux+v$ and $uy+v$ are each within $r$ of a target. The two targets may differ.

For any positive integer $M$ with $6r+\delta h<M\delta h$, every finite collection of such distinct squares has cardinality at most $|T|^2M^2$. The proof labels each square by a pair of centres and its two integer indices modulo $M$. The inverse estimate forces equal labels to give equal squares. This proof includes the case of parameters on cell boundaries. Grouping the scales into buckets, bounding target counts and absorbing the constants into exponents are written steps.

## Hausdorff dimension

[Dimension.lean](Dimension.lean) uses Mathlib's `MeasureTheory.dimH` and genuine real subrings and subfields.

* `visits_null` proves a covering lemma for varying countable families with shrinking diameters and finite total cost. No regularity is required of the covered set. `slalom_dim_zero` shows that cells of diameter at most $2^{-B_n^2}$, at most $2^{B_n}$ per level with $B_n\ge n$, cover a zero-dimensional limsup.
* `small_iff_union` proves that the affine union bound of Theorem 11 is equivalent to a dimension-zero assertion about common inputs. `union_of_trapping` derives it from `Trapping`, which says that for $2\dim_{\rm H} E<\dim_{\rm H} P$, inputs sending all parameters in $P$ into $E$ lie in a countable union of these limsups.
* `ring_square_bound` deduces the bound $\dim_{\rm H}(R\times R)\ge\min(3a,1+a)$ at positive dimension $a$ from `PlanarEstimate`, the graph-coordinate form of the Ren–Wang theorem.
* `conclusions_of_trapping` takes these two explicit hypotheses and proves the dichotomy for every subring and every subfield, and the negations of both universal dimension statements in Formal Conjectures. The geometric argument works for any set closed under the affine evaluations indicated in the article.

Neither `Trapping` nor `PlanarEstimate` is proved or added as an axiom here. The proofs of the model construction, the positive direction under CH and independence lie outside these Lean files. The theorem names correspond to deductions in the manuscript. They are separate checks with explicit inputs.

## Reproducing the checks

Use Lean and Mathlib v4.36.0. From this directory run

```sh
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' FiniteCore.lean TwoInputs.lean Dimension.lean | sort -u)
lake build
bash ci/check.sh
```

[verify.py](verify.py) re-elaborates each source in a separate process. It checks all 38 reports against exact expected subsets of `propext`, `Classical.choice`, and `Quot.sound`. Eight controls change statements within the selected theorems and require an error there. They alter the full norm, relax the budget, remove separation, drop one target factor, relax a cost exponent, permit denser covers, strengthen the square bound, or drop the trapping hypothesis. A rejection checks that the proof does not simply accept the edit.

The local command replays all project declarations in the kernel. For the larger dimension module it starts from the imported Mathlib environment. Use `REPLAY_IMPORTS=1 bash ci/check.sh` to replay the imports from scratch too, as in the public workflow. This uses substantially more memory. The two smaller modules always use `leanchecker --fresh`.
