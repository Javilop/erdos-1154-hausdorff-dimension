# A model with no real subring of intermediate Hausdorff dimension

**Javi Lopez · 22 December 2026**  
[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean guide](formal/README.md) · [Checks](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions)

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

[Manuscript, §§2–7](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/882e62efed2ee207c0b87df227a4af3c02543182/paper.pdf)

**Target (§6, Proposition 10).** Fix $\theta<\delta$ in the countable-support iteration. In $V[G_\theta]$ take bounded $Y\subset\mathbb R^2$ with $\dim_H Y>2t$ and a line code of exponent $0<t<1$. In $V[G_\delta]$, every real $x$ with $ux+v\in B$ for all $(u,v)\in Y$ lies in an integer translate of the zero-dimensional slalom set $Z(S^\theta)$. Keep the old points of $Y$ and evaluate the limsup code for $B$ on all final reals. Only the prefix model needs the dimension bound.

**Game (§3, Theorem 6, proved in §§4.1–4.5).** Moves are ordered by coordinate first, then level. Dependencies are finite and strictly earlier. At most $k+1$ coordinates are active by level $k$. Require log norm at least $B_k/2$ eventually, uniformly on active histories (5), and exclusion of the input prefix from the first coordinate’s option eventually on every path (6), with one cutoff.

* In group $\ell$, a HIT success records choices below level $\ell$ and word requirements at that level. Only higher levels are thinned. Restart higher groups while retaining all thinnings.
* Lemma 5 and the marking rule (1)–(3) preclude $K$ successes in one epoch with the same separated pair and bucket. The $J_\ell+1$ batches use (6) to separate their inputs. Repetition of a bucket then bounds successes by fewer than $C_\ell$ in (8).
* The restart product (9) costs $o(B_k)$. After stabilization, revisit each group once its finite dependency closure is final. The exceptional limsup has dimension at most $b'<\dim_H Y$. Choose **one** parameter outside it. Combining its late AVOID strategies retains norm at least $w/(2Q_k)$ and excludes all sufficiently late tests (2) on every surviving path.

**Fusion and return (§§5.1–5.3, §6).** Fix a purported counterexample’s integer part $z$, shear parameters to $(u,v+zu)$ and decide the cutoff in (6). Lemmas 7 and 8 give finite readings with pure changes (11). Protect $\theta$ first. Fusion gives (5) uniformly and the full rate (10) separately at each coordinate. Every finite closed legal assignment is forceable. Freeze coordinates below $\theta$ in the prefix extension. Apply Theorem 6 there, with $\theta$ now least. A new violation would have an old finite closed witness. Name the thinning over the prefix. Lemma 9 preserves (10) on the original countable support. The resulting generic path contradicts membership in $B$.

**Preservation (§5.4).** The ground model satisfies ZFC + CH. Fusion applied to countable ordinal sequences preserves $\omega_1$. For the chain condition at $\omega_2$, pass to a $\Delta$-system whose countable root is an initial segment of every support. CH bounds the number of root tables by $\aleph_1$. Two matching root tables allow the disjoint tails to be combined. Countable readings bound the final continuum from above, and one new real at each stage gives the reverse bound.

**[Lean scope](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/882e62efed2ee207c0b87df227a4af3c02543182/formal/README.md).** Checks include finite incidence and game bounds, abstract batch, restart and simultaneous-strategy lemmas, one-tree reading and fusion, and dimension deductions conditional on `Trapping` and `PlanarEstimate`. The finite-protected-set iteration, forcing interpretation, Proposition 10, §7 reflection and independence remain written arguments.

### Scope of verification

The [original article and accompanying files](https://github.com/Javilop/erdos-1154-hausdorff-dimension/tree/c6edf16e19595fe1209167d221ac7180eea0eefc) contain 13 finite axiom checks. The PDF is unchanged. This repository expands the Lean coverage to 79 axiom reports and 20 tests with altered statements.

* [FiniteCore](formal/FiniteCore.lean) covers option norms, game alternatives and finite counting.
* [PureReading](formal/PureReading.lean) and [Fusion](formal/Fusion.lean) prove decision on a finite front, fusion and simultaneous reading on a single tree.
* [Arena](formal/Arena.lean), [Batch](formal/Batch.lean), [Epoch](formal/Epoch.lean) and [Restart](formal/Restart.lean) check the table arguments for simultaneous avoidance, common continuations, the number of successes between restarts and stabilization at later visits. Each theorem specifies its input data.
* [TwoInputs](formal/TwoInputs.lean) proves a quantitative bound for closed grid squares using separation and modular arithmetic.
* [Dimension](formal/Dimension.lean) proves the zero-dimensional slalom bound in Mathlib and derives the dichotomy and both negative conclusions **conditional on** the planar estimate and the trapping property. The [Lean guide](formal/README.md) states the exact boundary.

The forcing construction, its preservation and reflection, and the independence argument are written mathematics. The two assertions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1154.lean) and a proof about what ZFC can decide have different logical forms. A successful workflow alone cannot establish independence.

To check the files and rebuild the article in a temporary directory, use Python 3.10 or later, Poppler and either Tectonic or a LaTeX installation with pdfLaTeX.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the proof, manuscript, code and internal checks. Anthropic Claude contributed to the positive construction and the review of earlier results.

[Code under MIT](LICENSE) · [Paper and exposition under CC BY 4.0](LICENSE-DATA) · [Citation](CITATION.cff)
