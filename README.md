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
