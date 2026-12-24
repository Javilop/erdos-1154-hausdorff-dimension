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

## Reading and fusion on one tree

[PureReading.lean](PureReading.lean) defines the trees using lists of moves with the newest move first. Starting at a node, only descendants accessible through offered options matter. The width is the least cardinality of an unmet finite requirement. The condition on widths uses integer thresholds $2^{B_k-\lfloor B_k/d\rfloor}$ for every positive integer $d$, eventually in $k$. The alphabet can encode a different finite set of words at every height.

* `pure_reading` proves that a pure strengthening meets a dense open predicate along every accessible continuation above a common height. The proof uses grafting and the obstruction from unmarked nodes.
* `finite_table` assigns a value to each node in a finite front. The hypotheses say a value can be decided on a stronger tree and that a decision persists.

[Fusion.lean](Fusion.lean) proves that a sequence of pure changes gives a lower bound with the required asymptotic width. The schedule records when each row stops changing. The required cost is sublinear in $B_k$. The result `simultaneous` gives a single tree reading a countable family of dense open predicates. These are one-coordinate theorems. They do not address forcing names or the induction along the iteration.

## Tables and restarts

[Arena.lean](Arena.lean) allows any well-founded order of moves. A decision at a move can depend on finitely many strictly earlier entries. `finite_closure` proves that the predecessors needed to evaluate finitely many moves fit in a finite closed set. `simultaneous_avoidance` combines given strategies and bounds the width cost at each history.

[Batch.lean](Batch.lean) proves the batch construction in Section 4. In `slalom_epoch`, low choices can be interspersed with the other moves. A code with at most $H$ values distinguishes low-choice histories. For each of $J+1$ batches the proof shares a continuation across all recorded positions. Adding at most $3JH$ words at the distinguished move separates successive batches.

[Epoch.lean](Epoch.lean) tracks a finite set of mesh pairs through ordered selections. `Light.decay` iterates the retention fraction over sublists whose last position is selected after all the others. `marked_epoch` combines this estimate with the batch construction. It bounds the number of selections before a restart by $J^3 H^2 (K-1)$, assuming the specified hit, marking, mesh and width conditions. Positions may carry repeated parameters.

[Restart.lean](Restart.lean) represents the full schedule of successes. `cumulative` proves the product bound from per-epoch caps required only under the inductive budget. `cost_bound` deduces the remaining width from one-step loss bounds. `stable_visit` proves that any fixed finite set of moves has a finite dependency closure on which the tables are final at a sufficiently late visit, even though that closure is chosen after stabilization.

The table arguments apply to explicit data satisfying their hypotheses. The geometric choice of scales, the derivation of the data from forcing names and the use of the resulting tables in the model remain in the written argument.

## Finite certificates for late tests

[Persistence.lean](Persistence.lean) imports [Arena](Arena.lean). All new declarations are in the same namespace, `Erdos1154.Arena`.

* `prefix_supports` takes finite readings of individual digits and gives finite supports for arbitrary tests of prefixes of bucket-dependent lengths.
* `finite_certificate` uses well-foundedness, finite earlier dependencies, nonempty offers inside a finite alphabet for each move, and a test depending only on a given finite support. It chooses dependency lists and a finite closed window containing that support. All runs avoid the test if and only if the set `badRows` of legal hitting rows is empty. The proof uses `finite_closure` and `extend`. The rows are a dependent product of the actual finite alphabets. `row_bound` bounds their filtered count by the product of the alphabet sizes.
* A window retains an arbitrary move for padding if the test support is empty and moves exist. This avoids an inhabitance assumption on the common type of choices. `row_iff_run` checks that a bad row extends to a hitting run agreeing everywhere on that window. The filter defining `badRows` is classical. The result is a finite mathematical criterion, without a computability assumption on an arbitrary predicate.
* `uniform_certificates` chooses one window per bucket and proves the equivalence for every common cutoff. `local_exclusion` only needs the observed assignment to be legal in that window. `eventual_miss` deduces a uniform cutoff for actual memberships given the implication to a finite test and the eventual inclusion of indices in certified buckets.
* `frozen_certificate` checks a legal initial part of the order can be made deterministic, eliminating its values from the dependencies and the support of the test. `simultaneous_certificates` applies `simultaneous_avoidance` to given group strategies. It produces one thinning, the width bound, existence of a run, simultaneous exclusion and the late certificates.
* `missing_dependency` exhibits a spurious hitting row when a needed predecessor is omitted. `pointwise_not_uniform` shows that a path-dependent cutoff need not be uniform even for binary paths and tests of finite prefixes.

The total tables of `Arena` use defaults off legal histories. A finite list of earlier arguments can be closed under earlier dependencies before assigning defaults. A row is then locally checkable. At a malformed history one may use a fixed nonempty offer from the move alphabet, keep the full offer and impose no requirements. This choice never changes a legal run.

The tests incorporate the selected parameter. The assignment of buckets to groups and the winning instructions are inputs at this interface. The arguments establishing these data from the geometry, constructing the forcing names, and transferring the finite rows between models are written in §§4–6 and the [supplement to the table lemma](../README.md#the-finite-conclusion-used-in-proposition-10). This file does not formalize genericity, iteration or independence.

## Reproducing the checks

Use Lean and Mathlib v4.36.0. From this directory run

```sh
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

[verify.py](verify.py) re-elaborates each source in a separate process. It checks all 100 reports against exact expected subsets of `propext`, `Classical.choice`, and `Quot.sound`. Thirty controls change statements within the selected theorems and require an error there. The changes include relaxing separation and width hypotheses, strengthening a covering estimate, permitting equality at a strict decay threshold, dropping the empty initial epoch in the restart budget, weakening the visit schedule, omitting a dependency and moving the cutoff by one bucket. A rejection checks that the proof does not simply accept the edit.

The local command replays all project declarations in the kernel. For the larger dimension module it starts from the imported Mathlib environment. Use `REPLAY_IMPORTS=1 bash ci/check.sh` to replay the imports from scratch too, as in the public workflow. This uses substantially more memory. The other nine modules always use `leanchecker --fresh`.
