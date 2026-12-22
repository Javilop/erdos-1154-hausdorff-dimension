# A model with no real subring of intermediate Hausdorff dimension

**Javi Lopez · 22 December 2026**  
[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite Lean proofs](formal/README.md) · [Checks](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions)

[Erdős #1154](https://www.erdosproblems.com/1154) asks which Hausdorff dimensions a subring or subfield of the real numbers can have. Can one obtain every value between zero and one? Even the case of dimension one half distinguishes the two models in this paper.

The manuscript gives a **proposed independence proof for both questions**, relative to the consistency of ZFC.

* Under the continuum hypothesis every dimension in the interval occurs for a subfield, by [Mauldin's theorem](https://doi.org/10.1017/S0305004116000207). Section 8 gives a coding proof.
* In the forcing extension of Theorem 1 every subring has dimension zero or one. This includes subrings without a multiplicative identity and requires no measurability or definability. The rationals and the reals realize the endpoints.

### Where the two cases separate

A real subring contains every value of $ux+v$ when all three inputs lie in the ring. If the ring had intermediate dimension $a$, [Ren and Wang's planar theorem](https://arxiv.org/abs/2308.08819v3) would give its Cartesian square dimension strictly greater than $2a$. In the extension constructed here, the union of the values of a family of affine functions on **any** positive-dimensional input set has dimension at least half the dimension of the parameter set. Applying this to the square contradicts closure of the ring.

The key statement is Theorem 11. Sections 2–4 analyze pairs of separated inputs and prove the finite-table argument. Sections 5–6 pass it through a countable support iteration. Section 7 reflects the parameters and proves the bound, including the case of sets first appearing in the final model. It also gives an expansion consequence for arbitrary sets.

### Scope of verification

The forcing construction, persistence under iteration, reflection, dimension estimates and the resulting independence claim are proved in writing. The two existential assertions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1154.lean) and a relative consistency statement have different logical forms.

[FiniteCore.lean](formal/FiniteCore.lean) formalizes finite ingredients only. The [Lean guide](formal/README.md) specifies their hypotheses, the 13 axiom checks, two negative controls and fresh kernel replay. A successful workflow verifies the document and these finite statements. It cannot certify the entire mathematical argument.

To check the files and rebuild the article in a temporary directory, use Python 3.10 or later, Poppler and either Tectonic or a LaTeX installation with pdfLaTeX.

```sh
python3 -B checks/files.py
bash checks/build.sh
```

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the proof, manuscript, code and internal checks. Anthropic Claude contributed to the positive construction and the review of earlier results.

[Code under MIT](LICENSE) · [Paper and exposition under CC BY 4.0](LICENSE-DATA) · [Citation](CITATION.cff)
