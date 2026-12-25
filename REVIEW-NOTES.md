# Review notes: attacks on the independence claim, with rebuttals

These notes record AI review, not human refereeing. Anthropic Claude made five independent review passes over the paper and one red-team pass against the independence claim, on paper v2 (commit `2ec1529`). The red team attacked the proof as a forcing specialist, a geometric measure theorist and a skeptical referee would. No pass found a CRITICAL, HIGH or MEDIUM defect. The LOW items, which concern citations, remarks and wording, are fixed in v2.1 (listed at the end). No human set theorist has signed off on §§4–6.

Numbering follows the PDF: Lemma 4 (growth via Ren–Wang), Theorem 6 and its finite form Theorem 6\*, Lemmas 7–9, Lemma C, Proposition 10, Theorem 11, Lemma 12.

| # | Attack | Result |
|---|---|---|
| 1 | The Ren–Wang theorem may need Borel sets | Repelled (citation added in v2.1) |
| 2 | Hausdorff dimension may be silently treated as absolute between models | Repelled |
| 3 | Explicit counterexamples to Proposition 10, Theorem 6\*, Lemma C or the epoch bound | Repelled |
| 4 | The countable-support iteration: $\omega_1$, $\aleph_2$-c.c., fusion at limits of cofinality $\omega_1$ | Repelled (presentation expanded in v2.1) |
| 5 | Corollary 2 may not match the Formal Conjectures statements | Repelled (Lean remark added in v2.1) |
| 6 | One of the four relative consistency statements may be missing | Repelled |
| 7 | Prior art | Repelled: novel as far as could be found |
| 8 | Other reasons for a referee to withhold SOLVED | Procedural only (see the end) |

## 1. Ren–Wang for arbitrary sets (Lemma 4)

**Attack.** Lemma 4 applies Ren–Wang, Theorem 1.1, to $R\times R$ for an arbitrary, possibly non-analytic subring $R$. Many projection and Furstenberg theorems are proved with Frostman measures, which need Borel or analytic sets. If Ren–Wang needs Borel sets, Lemma 4 and Theorem 1 fail.

**Rebuttal.** Ren and Wang state Theorem 1.1 for arbitrary planar sets and arbitrary line families: their definition of an $(s,t)$-Furstenberg set ([arXiv:2308.08819v3](https://arxiv.org/abs/2308.08819v3), §1) has no measurability hypothesis. They deduce the theorem from the discretized Theorem 4.1 via Orponen–Shmerkin, §3.1, or Héra–Shmerkin–Yavicoli, Lemma 3.3 (Rev. Mat. Iberoam. 38 (2022), 295–322, [arXiv:2001.11304](https://arxiv.org/abs/2001.11304)). The proof of that lemma uses only countable subadditivity of Hausdorff content and a single-scale Frostman lemma for sets of positive content, which hold for every subset of $\mathbb R^n$. Right after their Theorem 1.1, Héra, Shmerkin and Yavicoli state that no measurability is required. So Lemma 4 applies to the square of an arbitrary subring. The hypotheses also match: the parameterization $(u,v)\mapsto\{z=ux+v\}$ is bi-Lipschitz on bounded boxes, and $D\ge\min\{a+D,(3a+D)/2,a+1\}$ with $a+D>D$ gives $D\ge\min(3a,1+a)>2a$.

## 2. Absoluteness of Hausdorff dimension

**Attack.** The Hausdorff dimension of a non-Borel set is not absolute. In this very model every set of $\aleph_1$ reals has dimension zero, so dimensions do drop. Any step that computes a dimension in $V[G_\theta]$ and uses it in $V[G]$ would be fatal.

**Rebuttal.** The proof never moves a Hausdorff dimension between models. Only arithmetic, $\Delta_0$ or finite statements are transferred: membership of an old point in the limsup of a dyadic code, validity of a code, non-existence of a passing row on a finite set of moves (Lemma C), and finite properties of the tables. The lower bound $\dim_H Y\ge d$ is proved inside $V[G_\theta]$ from the reflected choice function, by contradiction with a code of exponent $d$. The final bound of dimension zero is witnessed by explicit covers in the final model. The paper says this at the end of §7: no preservation of the dimension of $Y$ to the final model is asserted.

## 3. Explicit counterexamples

**Attack.** Look for small or explicit counterexamples to Proposition 10, Theorem 6\*, Lemma C and the epoch bound: parameter sets on a line, inputs confined to thin perfect sets, and mismatches with known theorems.

**Rebuttal.** The stress tests do not produce a counterexample.
* Parameter sets on a line, whose hit sets contain old reals, are absorbed because the generic slalom $Z(S^\theta)$ captures every real of $V[G_\theta]$. A condition cannot keep an old real out: the family of options avoiding one fixed word has norm 1.
* Inputs confined to thin perfect sets are handled by the thinning after each success and by the batch argument of §4.4. Each success thins the next level to options whose input hits all previous successes, and Theorem 6\* claims fewer than $C_\ell$ successes per epoch, not fewer hits.
* The cross-checks agree with the literature. The model is $\omega^\omega$-bounding, so $\operatorname{cov}(\mathcal M)=\aleph_1$, which is consistent with the positive results under $\operatorname{cov}(\mathcal M)=\mathfrak c$ (Yu). Every set of $\aleph_1$ reals has dimension zero. For Borel sets, Theorem 11 already follows in ZFC from the Ren–Wang projection theorem.

The finite lemmas also passed brute-force and toy-instance computations, which are scratch computations by the reviewer and not part of this repository. The constants (7)–(9) hold from the first level of the tower $N_0=2^{16}$.

## 4. The countable-support iteration

**Attack.** Are properness, $\omega^\omega$-bounding or the $\aleph_2$-chain condition assumed rather than proved? Is the direct fusion over the full support valid at coordinates of cofinality $\omega_1$?

**Rebuttal.** The properties of the iteration are proved, not assumed. A direct fusion over the whole countable-support iteration, in the style of Baumgartner–Laver for iterated Sacks forcing, preserves $\omega_1$: every $\omega$-sequence of ordinals is covered by a ground countable set. Properness is never claimed and never needed. The $\aleph_2$-chain condition comes from a CH $\Delta$-system argument on table-form conditions, with the root an initial segment of every support. The value $\mathfrak c=\aleph_2$ comes from counting countable readings. The fusion limit is a countable-support condition by the coordinatewise order at every coordinate, whatever its cofinality. Cofinality $\omega_1$ is used only to show that no new reals appear at a reflection point $\theta$ (Lemma 12), which follows from the countable readings.

## 5. Corollary 2 against Formal Conjectures

**Attack.** The independence statement may not match `erdos_1154.parts.i` and `.ii` in Formal Conjectures, and "independent of ZFC" differs from "unprovable in Lean".

**Rebuttal.** Corollary 2 is exactly the pair of FC statements: the same quantifier over $a\in[0,1]$, `Subring ℝ` and `Subfield ℝ`, and equality of Hausdorff dimension. Mathlib subrings contain 1, and the negative result covers subrings with or without 1. Mathlib's `dimH` of an arbitrary set is computed from the metric outer measure (`trim_mkMetric`), so it is the classical Hausdorff dimension used in the paper. On the gap between ZFC and Lean: both constructions preserve inaccessible cardinals, so the independence also holds over ZFC with any finite number of inaccessible cardinals, and by compactness with all these axioms together. Version 2.1 adds a remark after Corollary 2 that states this precisely, together with its consequence under the set-theoretic interpretation of Lean's type theory given by Carneiro.

## 6. Both directions for both parts

**Attack.** One of the four relative consistency statements needed for the independence of (i) and of (ii) may be missing.

**Rebuttal.** All four are covered. Mauldin's theorem in $L$ (CH) gives (ii), and hence (i), since every subfield is a subring. Theorem 1 gives $\neg$(i), already at $a=1/2$, and hence $\neg$(ii). So each of (i) and (ii) is independent of ZFC. The positive direction is published (Mauldin 2016). Formal Conjectures marks `variants.continuumHypothesis_field` as solved with a Lean proof (Palomar PALOMAR-2026-12-13-000005), and §8 of the paper reproves it.

## 7. Prior art

**Attack.** The result may already be known, or contradicted, in the literature.

**Rebuttal.** No earlier proof that ZFC is consistent with "every real subring has dimension 0 or 1" could be found (WebSearch, arXiv, MathOverflow, erdosproblems.com and its forum, GitHub). Walsberg asked exactly this question on MathOverflow in 2021 (question 397303), and it received no answer. On the problem page, erdosproblems.com lists this paper (v1) as the consistency claim. The only other proof claim works in ZF with strong Turing determinacy, which contradicts choice. Related 2026 work treats the positive direction (under $\operatorname{cov}(\mathcal M)=\mathfrak c$ or $V=L$), restricted classes of rings, or the Davies projection problem (Nie), but not the dichotomy for arbitrary subrings in ZFC.

## 8. Procedural points

* **No human sign-off.** All passes, including the red team, are AI readings. One human forcing specialist's check of §§4–6, using the referee checklist in the [verification guide](VERIFICATION-GUIDE-7x6p7y.md), would settle this.
* **Status label.** erdosproblems.com currently lists #1154 as "not disprovable". The status requested is "independent", a label the site already uses. Independence cannot be a Lean proof of either FC statement, so a natural FC change is a docstring or category update that cites the paper.

## Changes made in v2.1 in response

* The proof of Lemma 4 explains why Ren–Wang applies to arbitrary sets, citing Héra–Shmerkin–Yavicoli and Orponen–Shmerkin (attack 1).
* A remark after Corollary 2 states that both constructions preserve inaccessible cardinals, with the consequence for Lean (attack 5).
* The introduction relates the forcing to Rosłanowski–Shelah tree forcings with norms and to Nie's Davies-projection result (attack 7).
* §5.4 writes out the amalgamation in the $\aleph_2$-chain condition and adds a paragraph: the iteration is $\omega^\omega$-bounding, $\mathfrak d=\operatorname{cov}(\mathcal M)=\aleph_1$, and every set of $\aleph_1$ reals has dimension zero (attacks 3 and 4).
* The proof of Lemma 8 states that the limit step uses only the coordinatewise order (attack 4).
* Smaller fixes: parentheses in $\lambda(k)$, in (9) and in the choice of $\ell_0$; a deciding condition with stem $s$ for the initial mark in Lemma 7; the bound $C$ of the parameter box fixed and enlarged after the shear in Proposition 10; a strict approximation in §8, matching the definition of $E$.

The "Changes in v2 and v2.1" note at the end of [paper.tex](paper.tex) lists the same changes.
