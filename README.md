# A model with no real subring of intermediate Hausdorff dimension

**Javi Lopez · 22 December 2026 · v2.1.3, 1 January 2027**

[Paper v2.1.3 (PDF, CI artifact)](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions/workflows/check.yml?query=branch%3Amain) · [LaTeX source](paper.tex) · [Paper v1 (PDF)](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.pdf) · [Lean guide](formal/README.md) · [Review notes](REVIEW-NOTES.md) · [Checks](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions)

**For referees:** the [verification guide for the forcing part](VERIFICATION-GUIDE-7x6p7y.md) checks §§4–6 line by line and states the finite form of Theorem 6 used in Proposition 10. Version 2 of the paper states it as Theorem 6\*.

**Status requested: independent of ZFC.** erdosproblems.com currently lists #1154 as "not disprovable". Five independent AI review passes and an AI red-team pass (not human refereeing) found no CRITICAL, HIGH or MEDIUM defects; the attacks and rebuttals are in [REVIEW-NOTES.md](REVIEW-NOTES.md).

**Version 2.** After three independent review passes, [paper.tex](paper.tex) adds the following:
* Theorem 6\*, the finite form of the table lemma, with its proof in a new §4.6;
* Lemma C on finite certificates, placed before Proposition 10, whose proof now cites Theorem 6\* and Lemma C;
* three wording fixes in §§4–5 (the union of requirements in an epoch, the strict cost and advance choice of $\ell_0$, and $\omega$-sequences of ordinals);
* a pinned Formal Conjectures reference and the Palomar Lean proof of the statement under CH.

**Version 2.1.** After a further review pass and a red-team pass, v2.1 adds the Héra–Shmerkin–Yavicoli and Orponen–Shmerkin citations showing that the Ren–Wang theorem applies to arbitrary sets, a remark that both constructions preserve inaccessible cardinals (with the consequence for the Lean statements), a paragraph on cardinal characteristics of the model, a written-out $\aleph_2$-chain-condition amalgamation and small corrections of wording. No theorem, lemma or equation number changed.

**Version 2.1.1.** Following [the EPAD review](https://erdosproblemaday.com/submission/7x6p7y), [§5.1](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/3f0e9190545cbd92a1dd191aba03529165a7338c/paper.tex#L621-L644) explicitly defines $U\le_n T$ for two conditions in $\mathbb P$. Both satisfy the full rate. The one-step inequality can guarantee only a lower bound of $1-\eta_n$ on its own. The [fusion argument](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/e5d0e30059ba03940b16117e827ed59c795d2170/paper.tex#L772-L793) proves the full rate for the intersection separately. All proofs, displayed formulas and theorem numbers are unchanged from [v2.1](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c9394da51188b0cb56bebd542ae438b6a211f92c/paper.tex).

**Version 2.1.2.** [Lemma 8](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/3f0e9190545cbd92a1dd191aba03529165a7338c/paper.tex#L692-L809) now constructs the tail names explicitly and proves the density assertion at successors and limits. [Lemma 9](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/3f0e9190545cbd92a1dd191aba03529165a7338c/paper.tex#L894-L1001) checks the full rate in each prefix model and the legality of the generic choices at every limit. The ground support stays fixed even for thinnings chosen after a prefix. All statements, numbers and Lean files are unchanged. These two proofs are written mathematics.

**Version 2.1.3.** Section 2 quantifies the cover budget and the effect of rounding. Section 5.4 gives the ground set for ordinal names. Section 7.1 details the dyadic cover argument without measurability assumptions. This revision adds the original references and the DOI of Yu's preprint. The theorems, proof strategy and Lean files are unchanged.

**Where the PDF is.** The authoritative PDF of the current version is the `paper-pdf` artifact of the [check workflow](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions/workflows/check.yml?query=branch%3Amain) run for the current commit.
* The job compiles `paper.tex` with `checks/build.sh`, which fails on any LaTeX warning or unresolved reference, and prints the PDF's SHA-256 in its log.
* Downloading an artifact needs a GitHub login. Artifacts expire after the repository's retention period, but `bash checks/build.sh` rebuilds the PDF at any time into `build/paper.pdf`.
* So that no committed PDF can ever disagree with the source, the repository no longer tracks `paper.pdf`. It has been removed from `SHA256SUMS` and from the files required by `checks/files.py`.
* The v1 PDF that EPAD reviewed remains at [commit c6edf16](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.pdf).

[Erdős #1154](https://www.erdosproblems.com/1154) asks which Hausdorff dimensions a subring or subfield of the real numbers can have. Can one obtain every value between zero and one? Even the case of dimension one half distinguishes the two models in this paper.

The manuscript gives a **proposed independence proof for both questions**, relative to the consistency of ZFC.

* Under the continuum hypothesis every dimension in the interval occurs for a subfield, by [Mauldin's theorem](https://doi.org/10.1017/S0305004116000207). Section 8 gives a coding proof.
* In the forcing extension of Theorem 1 every subring has dimension zero or one. This includes subrings without a multiplicative identity and requires no measurability or definability. The rationals and the reals realize the endpoints.

### Where the two cases separate

A real subring contains every value of $ux+v$ when all three inputs lie in the ring. If the ring had intermediate dimension $a$, [Ren and Wang's planar theorem](https://arxiv.org/abs/2308.08819v3) would give its Cartesian square dimension strictly greater than $2a$. In the extension constructed here, the union of the values of a family of affine functions on **any** positive-dimensional input set has dimension at least half the dimension of the parameter set. Applying this to the square contradicts closure of the ring.

The key statement is Theorem 11. Sections 2–4 analyze pairs of separated inputs and prove the finite-table argument. Sections 5–6 pass it through a countable support iteration. Section 7 reflects the parameters and proves the bound, including the case of sets first appearing in the final model. It also gives an expansion consequence for arbitrary sets.

### One example, without set-theory terminology

Suppose you want half a dimension. The rational numbers are too small and the whole real line is too large. A fractal can have exactly the right dimension, but adding, subtracting or multiplying two of its numbers may take you outside it. A ring has to survive **every** one of those operations. A field must also allow division by nonzero members.

In one model of the usual axioms, Mauldin's result gives a field of dimension one half. In the model proposed here, a ring of that dimension would have at least $3/2$ dimensions of pairs. Evaluating its affine functions on the ring would then give at least $3/4$ of a dimension of outputs. Every output has to stay inside the original half-dimensional set. That is impossible. The difficult part is constructing a model where the output bound holds for every possible choice of the ring.

If both models exist relative to the consistency of ZFC, the axioms alone cannot decide the question.

## How the finite games control the forcing tail

[Manuscript source (v2.1.3), §§2–7](paper.tex)

**Target (§6, Proposition 10).** Fix $\theta<\delta$ in the countable-support iteration. In $V[G_\theta]$ take bounded $Y\subset\mathbb R^2$ with $\dim_H Y>2t$ and a line code of exponent $0<t<1$. In $V[G_\delta]$, every real $x$ with $ux+v\in B$ for all $(u,v)\in Y$ lies in an integer translate of the zero-dimensional slalom set $Z(S^\theta)$. Keep the old points of $Y$ and evaluate the limsup code for $B$ on all final reals. Only the prefix model needs the dimension bound.

**Game (§3, Theorem 6 and its finite form Theorem 6\*, proved in §§4.1–4.6).** Moves are ordered by coordinate first, then level. Dependencies are finite and strictly earlier. At most $k+1$ coordinates are active by level $k$. Require log norm at least $B_k/2$ eventually, uniformly on active histories (5), and exclusion of the input prefix from the first coordinate’s option eventually on every path (6), with one cutoff.

* In group $\ell$, a HIT success records choices below level $\ell$ and word requirements at that level. Only higher levels are thinned. Restart higher groups while retaining all thinnings.
* Lemma 5 and the marking rule (1)–(3) preclude $K$ successes in one epoch with the same separated pair and bucket. The $J_\ell+1$ batches use (6) to separate their inputs. Repetition of a bucket then bounds successes by fewer than $C_\ell$ in (8).
* The restart product (9) costs $o(B_k)$. After stabilization, revisit each group once its finite dependency closure is final. The exceptional limsup has dimension at most $b'<\dim_H Y$. Choose **one** parameter outside it. Combining its late AVOID strategies retains norm at least $w/(2Q_k)$ and excludes all sufficiently late tests (2) on every surviving path.

**Fusion and return (§§5.1–5.3, §6).** Fix a purported counterexample’s integer part $z$, shear parameters to $(u,v+zu)$ and decide the cutoff in (6). Lemmas 7 and 8 give finite readings with pure changes (11). Protect $\theta$ first. Fusion gives (5) uniformly and the full rate (10) separately at each coordinate. Every finite closed legal assignment is forceable. Freeze coordinates below $\theta$ in the prefix extension. Apply Theorem 6\* there, with $\theta$ now least. A new violation would have an old finite closed witness. Name the thinning over the prefix. Lemma 9 preserves (10) on the original countable support. The resulting generic path contradicts membership in $B$.

**Preservation (§5.4).** The ground model satisfies ZFC + CH. Fusion applied to countable ordinal sequences preserves $\omega_1$. For the chain condition at $\omega_2$, pass to a $\Delta$-system whose countable root is an initial segment of every support. CH bounds the number of root tables by $\aleph_1$. Two matching root tables allow the disjoint tails to be combined. Countable readings bound the final continuum from above, and one new real at each stage gives the reverse bound.

**[Lean scope](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/882e62efed2ee207c0b87df227a4af3c02543182/formal/README.md).** Checks include finite incidence and game bounds, abstract batch, restart and simultaneous-strategy lemmas, one-tree reading and fusion, and dimension deductions conditional on `Trapping` and `PlanarEstimate`. The finite-protected-set iteration, forcing interpretation, Proposition 10, §7 reflection and independence remain written arguments.

## Three details of the iteration

**Freezing (§4).** At a winning visit to group $\ell$, change tables only at levels above $\ell$. Keep both the values on the surviving histories **and the finite dependency lists** at levels at most $\ell$. A thinning at a higher level on an earlier coordinate can shorten the list of legal histories, but the table on its old domain is still available. A success at a lower group would end this epoch. Thus the finite dependencies used in comparing the selections in a batch can be fixed throughout the epoch.

**Combining strategies (§4.5).** At level $k$ use the stabilized table for every group. Once the chosen parameter misses the final exception sets, every sufficiently late group starts with a winning strategy for Avoid. Group $k$ retains norm at least $w/Q_k$. The earlier participating groups impose at most $k$ requirements of cost at most $w/Q_k^2$ each. The later groups leave the move free and update their histories using the common choice. The remaining norm is at least $w/(2Q_k)$ for $k\le Q_k/2$. This gives one choice at each active move. The scale in the denominator is the move's level.

**Reading and fusion (§5).** The initial mark in Lemma 7 uses a deciding condition in the tree restricted to nodes comparable with $s$, containing $s$ and satisfying the successor bounds from $s$ onwards, including $s$ itself. A longer stem cannot bypass the bound there. In Lemma 8 the finitely many tail alternatives have countable union of supports. At a limit the assembled names on that support form a condition because each proper restriction is a condition. Under a strengthening, first decide the table entry at the cut and take a common extension there with the selected prefix. Keeping the rest of the strengthening now gives a common extension up to the limit by the coordinatewise order.

Each use of Lemma 8 applies Lemma 7 once per protected coordinate. Activation below such a coordinate leaves its existing name intact. For a fixed protected coordinate one activation reading, one binary reading and at most $n$ tree readings above it in round $n$ cost at most $n+2$ one-step losses. Its own tree reading takes place below it. After round $k$ subsequent refinements agree through height $k+1$, fixing successors at height $k$. The paper's looser budget is $\sum_{n=0}^k(n+3)=(k+1)(k+6)/2$. Subtracting it from $3B_k/4$ still leaves at least $B_k/2$, since the caps in the recursion are at least $7B_k/8$. The order of the coordinates is what makes the tables on an initial root depend only on that root in the chain-condition argument.

## The finite conclusion used in Proposition 10

**Strengthened conclusion of Theorem 6 (Theorem 6\* in v2).** Under the [hypotheses of the table lemma](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L244-L293), there are one parameter $y=(u,v)\in Y$, one thinning with uniform loss $o(B_k)$, and one integer $m_0$ such that **every legal path through the thinned tables fails the hit test (2) in every bucket $m\ge m_0$**. With $x_m$ read from the first $\lceil qm\rceil+3$ digits on that path, this means

$$
\operatorname{dist}(u x_m+v,O_n)>(C+1)2^{-m}
\quad\text{for every }n\text{ in that bucket}.
$$

Distance to the empty set is infinite. This is the conclusion proved at the [end of §4](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L462-L495) and used in [§6](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L789-L800) (line links to v1). The displayed statement of Theorem 6 gives its consequence for actual membership, since $|u(x-x_m)|\le C2^{-\lceil qm\rceil-3}$. The converse can fail even at a fixed input. With $ux+v=ux_m+v=0$ and $O_n=[2^{-n},2^{1-n}]$, membership always fails but the test passes at $n=m$ in every bucket.

### Why one cutoff works

For each group $\ell$ close its finitely many test readings and the distinguished move under the **stabilized** dependencies. At a sufficiently late visit, all these tables, their dependency lists and the group’s success list are final. There is no further success. Thus every parameter outside this group’s final exceptions wins for Avoid. The visit time can depend on $\ell$.

At a bucket $m$ the final exceptions need at most $(1+C_\ell)^{K+1}2^{b'm}$ squares. Since $\log(1+C_\ell)=N_\ell^{o(1)}$ and $m\ge AN_\ell$, their limsup has dimension at most $b'$. Choose a single $y\in Y$ outside it. Each group is finite, so this same $y$ wins in every group from some $\ell_1$ onward. Increase $\ell_1$ for the width estimates if needed.

Use those strategies together as in §4.5. At any move only the equal-level strategy and finitely many earlier groups can impose restrictions. Along every surviving path, induction through each finite game keeps it in a winning history for Avoid. The terminal payoff for Hit was the existence of **any** passing bucket in the group. Hence every bucket in every participating group fails on every such path. Taking $m_0=\lceil AN_{\ell_1}\rceil$ suffices. Pointwise eventual avoidance alone would be weaker. On binary paths, the test “the first one occurs at position $m$” passes at most once per path, yet passes on some path for every $m$.

### Why the exclusion survives the tail

**Set up the reading.** In Proposition 10 first decide the integer part $z$ of a purported counterexample. Apply the shear $(u,v)\mapsto(u,v+zu)$ to the parameter set and enlarge the bounding box if needed. This map and its inverse are Lipschitz. Work with the fractional input $x$ and one chosen binary reading. Since $x\notin Z(S^\theta)$, a strengthening fixes a cutoff for word exclusion (6). The closed dyadic cells cover even the two possible expansions of a dyadic point.

**Freeze the prefix.** Perform the ground fusion of §5 with $\theta$ protected first. At level $k$ the total one-step loss budget is at most $(k+1)(k+6)/2=o(B_k)$. The activation bound $3B_k/4$ and the caps of at least $7B_k/8$ give the uniform half-rate. Starting the same count at any later round $r$ at a fixed coordinate gives liminf at least $1-\eta_r$, hence the full rate there. This latter assertion is needed in the coordinate’s generic extension. For the mixing step of Lemma 8, even at a limit, take any strengthening and decide the selected ground condition on the reading prefix. Refine that prefix to a common extension with the selected prefix, keeping the remaining names of the strengthening. The coordinatewise order gives a common refinement through the limit. Density of these refinements forces the decision.

In $V[G_\theta]$ fix the actual branches strictly below $\theta$. The tail now starts at $\theta$ in coordinate order. Any finite violation of the half-rate, activation, reading coherence or (6) could be closed under the original dependencies, adding the finitely many required frozen values. The resulting finite assignment consists of ground choices. It is legal and can be forced by imposing successive stems in increasing coordinate order, as in [lines 681–693](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L681-L693). That would contradict the original reading. Thus the finite hypotheses hold on all legal tail paths.

**Apply Theorem 6\* in the prefix model.** This is where $\dim_H Y>2t$ is needed. The selected parameter and cutoff may depend on the prefix generic. They work for all remaining paths. For each bucket close the moves reading its digits under the dependencies of the **new thinning**, including the old dependencies. Call that finite set $T_m$. Each dependency tree is finitely branching and has no infinite branch because each step strictly decreases the move in a well-order. König’s lemma makes the closure finite.

Take the product of the move alphabets on $T_m$. Keep rows legal at every move in $T_m$ and passing the test. A hitting path restricts to such a row. Conversely any such row extends by well-ordered recursion to a legal path with the same test result, since all the dependencies needed by its prescribed entries are already present. The strengthened conclusion says that this finite set of bad rows is empty for every $m\ge m_0$. No single finite set of moves must serve all buckets.

**Return to the iteration.** A passing bucket on a new path would give a row made of finitely many old options. That row already belongs to the prefix model. Its legality and the test depend on fixed finite tables, the old parameter, a finite binary truncation and the old dyadic lists. The comparisons, including equality at the boundary, have the same truth value. This contradicts emptiness in the prefix model. The same argument applies separately to the loss inequality at each move. For large $k$ a common upper bound is

$$
(2\log_2 Q_k)\cdot\prod_{\ell_0\le j<k}(1+C_j)+1+\log_2 Q_k=o(B_k).
$$

The product bounds the number of earlier successes including those before restarts. The last two terms pay for simultaneous avoidance. This bound is fixed in the prefix model before any new path is considered.

Choose prefix names for the thinning, parameter and cutoff. By Lemma 9 the thinning gives a stronger condition on the original countable support, since subtracting the uniform $o(B_k)$ loss preserves the full rate at each coordinate. Every sufficiently large $n$ lies in a certified bucket. Thus the generic path misses the limsup code for this parameter. Undoing the shear contradicts the purported counterexample. This argument uses the old points of $Y$ and the evaluation of the old code on final reals. It requires no preservation of the dimension of $Y$ through the tail.

### Scope of verification

The [original article and accompanying files](https://github.com/Javilop/erdos-1154-hausdorff-dimension/tree/c6edf16e19595fe1209167d221ac7180eea0eefc) contain 13 finite axiom checks. This repository expands the Lean coverage to 100 axiom reports and 30 tests with altered statements. CI run [51807554755](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions/runs/51807554755) on `10270d1` passed all of them, and v2 and v2.1 leave `formal/` unchanged.

* [FiniteCore](formal/FiniteCore.lean) covers option norms, game alternatives and finite counting.
* [PureReading](formal/PureReading.lean) and [Fusion](formal/Fusion.lean) prove decision on a finite front, fusion and simultaneous reading on a single tree.
* [Arena](formal/Arena.lean), [Batch](formal/Batch.lean), [Epoch](formal/Epoch.lean) and [Restart](formal/Restart.lean) check the table arguments for simultaneous avoidance, common continuations, the number of successes between restarts and stabilization at later visits. Each theorem specifies its input data.
* [Persistence](formal/Persistence.lean) checks finite certificates for late tests, freezing a legal prefix and the uniform cutoff. It also proves two counterexamples to weaker formulations.
* [TwoInputs](formal/TwoInputs.lean) proves a quantitative bound for closed grid squares using separation and modular arithmetic.
* [Dimension](formal/Dimension.lean) proves the zero-dimensional slalom bound in Mathlib and derives the dichotomy and both negative conclusions **conditional on** the planar estimate and the trapping property. The [Lean guide](formal/README.md) states the exact boundary.

The forcing construction, its preservation and reflection, and the independence argument are written mathematics. The two assertions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/2f040ce97763173acd1c9057de4584b724545bb9/FormalConjectures/ErdosProblems/1154.lean) (file at commit `2f040ce`, unchanged at `main` commit `e86fe5e`) and a proof about what ZFC can decide have different logical forms. A successful workflow alone cannot establish independence. The positive half, `erdos_1154.variants.continuumHypothesis_field` under $\aleph_1=\mathfrak c$ (Mauldin's theorem), has a Lean proof registered as [Palomar PALOMAR-2026-12-13-000005](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005).

To check the files and rebuild the article in a temporary directory, with the result copied to `build/paper.pdf`, use Python 3.10 or later, Poppler and either Tectonic or a LaTeX installation with pdfLaTeX.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the proof, manuscript, code and internal checks. Anthropic Claude contributed to the positive construction and the review of earlier results. Claude also identified the need to state the uniform exclusion of late tests explicitly in the application of Theorem 6, and prepared v2 of the article from three review passes and v2.1 from two further passes.

[Code under MIT](LICENSE) · [Paper and exposition under CC BY 4.0](LICENSE-DATA) · [Citation](CITATION.cff)
