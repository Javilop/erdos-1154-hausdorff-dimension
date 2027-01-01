# Verification guide for the forcing part (EPAD submission 7x6p7y, Erdős #1154)

**Version 2.1.2.** [Lemma 8](paper.tex#L692-L809) now constructs the tail names explicitly and proves the density assertion at successors and limits. [Lemma 9](paper.tex#L894-L1001) checks the full rate in each prefix model and the legality of the generic choices at every limit. The ground support stays fixed even for thinnings chosen after a prefix. All statements, numbers and Lean files are unchanged. These two proofs are written mathematics.

This guide is for a referee checking §§4–6 of the manuscript, the part that the review of 22 December 2026 left unchecked: the table game (§4), the forcing, its iteration and its cardinal arithmetic (§5), and persistence through the tail (§6). It also says how these feed into §7, which the review did check.

**Result of this pass: no mathematical error was found in §§3–6.** Five passages are compressed. They are written out in full below as G1–G5. The most important is G1: the *statement* of Theorem 6 is weaker than what Proposition 10 uses, while its *proof* gives the stronger finite form. That form is stated and proved here as Theorem 6\*. No step needs new mathematics. Version 2 of `paper.tex` (25 December 2026) now states Theorem 6\* and Lemma C (§6.6). The line numbers below refer to version 1.

*Scope of this pass.* An AI model wrote this guide by a careful line-by-line reading, cross-checked by an independent hostile reading. No human set theorist has signed off on §§4–6. The Lean files formalize finite combinatorial pieces only (see §10). They formalize no forcing.

---

## 0. Text, numbering and structure

* **Text.** Version 1 of [`paper.tex`](paper.tex), at commit `c6edf16`, the commit EPAD reviewed. It is unchanged through `10270d1`. All line numbers below refer to version 1. Version 2 (commit `2ec1529`) adds Theorem 6\* after Theorem 6 (proved in a new §4.6), Lemma C before Proposition 10, three wording fixes in §§4–5 and a "Changes in v2" note. All other statements, and all theorem and equation numbers, are unchanged. Links of the form [L528–556](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L528-L556) point to that commit.
* **Numbering (PDF).** Theorem 1 (main), Corollary 2, Lemma 3 (codes), Lemma 4 (growth via Ren–Wang), Lemma 5 (two-hit bound), Theorem 6 (table lemma), Lemma 7 (reading on one tree), Lemma 8 (reading in the iteration), Lemma 9 (thinning), Proposition 10 (persistence), Theorem 11 (union bound), Lemma 12 (reflection).
* **Equations (PDF).** (1) exponents, (2) hit test, (3) $K$, (4) norm inequalities, (5) uniform rate, (6) word exclusion, (7) $\log H_\ell$, (8) $C_\ell,Q_\ell$, (9) restart product, (10) full rate, (11) pure strengthening, (12) trapping, (13) union bound. The EPAD review calls the codes lemma "Lemma 1". In the PDF it is Lemma 3.

**What carries Theorem 1.**

```
Theorem 1  <=  Lemma 4 (Ren-Wang; checked by EPAD)  +  Theorem 11
Theorem 11 <=  Lemma 3 + Lemma 12 (reflection; checked by EPAD)  +  Proposition 10
Prop. 10   <=  Theorem 6* (Section 4)  +  fusion/table form (5.3)  +  Lemma 9  +  finite certificates (G4)
5.3        <=  Lemma 7 (one tree)  +  Lemma 8 (iteration)
Cardinals  <=  fusion (omega_1)  +  aleph_2-c.c. and continuum count (5.4, uses CH)
```

**Step table.** "Complete" means the argument as printed is complete once the obvious definitions are unwound. "Compressed" means it is correct but a referee needs the expansion given here.

| Step | Location | Claim | Status | Here |
|---|---|---|---|---|
| Norm calculus | §3, [L226–242](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L226-L242) | (4) | complete | §1.2 |
| Table systems | §3, [L244–281](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L244-L281) | finite closures, extension of legal rows | complete | §1.3 |
| Forcing $\mathbb P$ | §5.1, [L503–526](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L503-L526) | definition, $\le_n$ | complete | §2 |
| Lemma 7 | [L528–556](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L528-L556) | pure reading on one tree | compressed (G2) | §2.2 |
| Lemma 8 | [L571–610](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L571-L610) | finite reading in the CS iteration | compressed (G5) | §3 |
| Fusion, table form | §5.3, [L612–693](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L612-L693) | limit condition, (5), (10), legal rows forceable | compressed | §4 |
| Lemma 9 | [L695–714](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L695-L714) | thinning gives a condition | complete | §4.8 |
| $\omega_1$, $\aleph_2$-c.c., $\mathfrak c=\aleph_2$ | §5.4, [L716–749](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L716-L749) | cardinal preservation | complete | §5 |
| Game, epochs, batches | §4, [L295–496](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L295-L496) | Theorem 6 | compressed (G1, G3) | §6 |
| Proposition 10 | §6, [L751–801](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L751-L801) | trapping (12) | compressed (G1, G4) | §7 |
| Reflection, Theorem 11 | §7, [L803–880](https://github.com/Javilop/erdos-1154-hausdorff-dimension/blob/c6edf16e19595fe1209167d221ac7180eea0eefc/paper.tex#L803-L880) | (13), Theorem 1 | checked by EPAD | §8 |

---

## 1. Finite objects (§3)

### 1.1 Words, options, slaloms

$N_0=2^{16}$, $N_{k+1}=2^{N_k}$, $B_k=\sqrt{N_k}$. A word of level $k$ is a binary string of length $N_k$. An option is a set of at most $2^{B_k}$ words. $Z(S)$ is the limsup of the closed dyadic intervals of the words in $S_k$.

*Check that $\dim_H Z(S)=0$.* For every $k_1$, $Z(S)\subseteq\bigcup_{k\ge k_1}\bigcup_{w\in S_k}[w]$, and the $c$-cost of this cover is at most $\sum_{k\ge k_1}2^{B_k-cN_k}\to0$ for every $c>0$. (The Lean lemma `slalom_dim_zero` covers this.)

### 1.2 The norm and (4)

$\operatorname w(\mathcal A)=\min\{|D|: D\not\subseteq S\ \forall S\in\mathcal A\}$.

1. **Monotone.** If $\mathcal A\subseteq\mathcal B$, a witness for $\mathcal B$ is a witness for $\mathcal A$.
2. **Subadditive.** $D_{\mathcal A}\cup D_{\mathcal B}$ witnesses for $\mathcal A\cup\mathcal B$.
3. **Requirements.** $\operatorname w(\{S\in\mathcal A:D\subseteq S\})\ge \operatorname w(\mathcal A)-|D|$. If $E$ witnesses for the restricted family, then $E\cup D$ witnesses for $\mathcal A$.
4. **Facts used later.** $\operatorname w(\mathcal A)\ge1$ iff $\mathcal A\neq\varnothing$, since $\varnothing\subseteq S$ for every $S$. $\operatorname w(\{S\})=1$, since some word lies outside $S$. The full family has norm $2^{B_k}+1$. So norm $\ge2$ forces at least two options, and a requirement $D$ with $|D|<\operatorname w(\mathcal A)$ can be met inside $\mathcal A$.

(The Lean lemmas `width_mono`, `width_union`, `width_keep`, `realize` and `full_width` cover these.)

### 1.3 Table systems

Coordinates form a countable well-ordered set $I$ with least element $i_*$. Moves $(i,k)$ are ordered lexicographically, **coordinate first**. Call this order $\prec$. It is a well-order. Each move $\mu$ has a finite list $\mathrm{dep}(\mu)$ of $\prec$-earlier moves and a table giving a nonempty family of level-$k$ options for each legal assignment of $\mathrm{dep}(\mu)$.

* **Finite closure** (L251–253). The dependency tree of a finite set of moves is finitely branching and has no infinite branch, since every step goes strictly $\prec$-down. By König's lemma the closure is finite. (Lean: `finite_closure`.)
* **Extension** (L253–255). Take a legal assignment on a finite dependency-closed set $Z$. Extend it by $\prec$-recursion, choosing any option of the family at each move outside $Z$. The moves of $Z$ keep their values, which remain legal because their dependencies lie in $Z$. This needs only that families are nonempty on legal histories. (Lean: `extend`, `run_exists`.)
* **Thinning.** Replace each family by a nonempty subfamily, possibly with finitely many extra $\prec$-earlier dependencies. The reading of $x$ is unchanged. A path legal for the thinned tables is legal for the old ones. The **loss** at a move along a history is the drop in $\log\operatorname w$.

---

## 2. The forcing $\mathbb P$ (§5.1)

### 2.1 Definition and basic facts

In a model $M$, a condition is a nonempty tree $T$ of finite sequences $s=(s_0,\dots,s_{k-1})$, with $s_j$ an option of level $j$, closed under initial segments, with no terminal nodes, and satisfying (10):
$\liminf_k \min_{|s|=k}\log\operatorname w(\mathrm{Succ}_T(s))/B_k\ge1$. The order is inclusion.

* **Finitely branching.** There are finitely many options per level.
* **Restriction.** $T\restriction s$, the nodes comparable with $s$, is again a condition. Above $s$ the families are unchanged, and below it only finitely many levels change, which does not affect a liminf.
* **The generic branch.** It is $\bigcup$ of the stems. It is a new real: a condition has norm $\ge2$, hence a split, above any node by (10), so it can avoid any given ground branch.
* **$\le_n$ is not transitive** (L518–526). One step loses at most one bit, or is capped at $(1-\eta_n)B_k$ with $\eta_n=1/(8(n+1))$. So $\mathbb P$ is *not literally* Axiom A, and the paper adds up the losses explicitly (§4.4 below). This is the halving-type bookkeeping of norm-based tree forcings. Compare Rosłanowski–Shelah, *Norms on possibilities I*, Mem. AMS 671 (1999).

**Iterated one-step losses (used repeatedly).** Suppose a node at level $k$ survives $m$ successive one-step strengthenings with caps $c_1,\dots,c_m$. Then
$$\log\operatorname w_{\rm final}\ \ge\ \min(\log\operatorname w_{\rm start},c_1,\dots,c_m)-m.$$
*Proof.* Induction on $m$: $\min\{\min(a,c_1..c_{m-1})-(m-1)-1,\ c_m\}\ge\min(a,c_1..c_m)-m$. $\square$

### 2.2 Lemma 7, written out (G2)

**Lemma 7.** In $M$ let $T\in\mathbb P$, let $n\in\omega$, and let $\tau$ be a name with $T\Vdash\tau\in X$ for some $X\in M$. Then there are $U\le_n T$, a height $H$ and a finite table $\psi$ from the nodes of $U$ of length $H$ to $X$ with $U\Vdash\tau=\psi(\text{generic}\restriction H)$.

*Proof.* For $s\in T$ with $|s|=k\ge n$ put
$c(s)=\min\{\log\operatorname w(\mathrm{Succ}_T(s))-1,\ (1-\eta_n)B_k\}$ and $h(s)=2^{c(s)}$.

*Good trees (this is the precise reading of L536–538, G2).* Call $T'$ **good for $s$** if
* $T'\in\mathbb P$, $T'\subseteq T\restriction s$ and $s\in T'$;
* $T'$ decides $\tau$;
* $\log\operatorname w(\mathrm{Succ}_{T'}(t))\ge c(t)$ for every $t\in T'$ with $t\supseteq s$, **including $t=s$**.

A tree whose stem strictly extends $s$ has one successor at $s$, hence norm 1 there, and fails the last clause. That is why the clause must include $s$ itself.

*Marks.* Let $\mathrm{Mark}_0$ be the set of $s$ with $|s|\ge n$ having a good tree. Let $\mathrm{Mark}_{r+1}$ add every $s$ with $|s|\ge n$ whose successors in $\mathrm{Mark}_r$ have norm $\ge h(s)$. Put $\mathrm{Mark}=\bigcup_r\mathrm{Mark}_r$. This set is closed under the rule because each node has finitely many successors, so every mark has a finite rank $\mathrm{rk}(s)$.

*Claim A: every node of length $n$ is marked.* Suppose $s_0$ is not. Let $T''$ be the set of $t\in T$ comparable with $s_0$ such that every $u$ with $s_0\subseteq u\subseteq t$ is unmarked. At an unmarked $t$, the marked successors have norm $<h(t)\le\operatorname w_T(t)/2$, otherwise $t$ would be marked. By subadditivity the unmarked successors have norm $>\operatorname w_T(t)/2$. So $T''$ has no terminal nodes and loses $<1$ bit per level, and therefore satisfies (10). Thus $T''\in\mathbb P$.

Take $T'''\le T''$ deciding $\tau$. Since $\liminf\ge1>1-\eta_n$, there is $k_*\ge n$ such that every node of $T'''$ of length $\ge k_*$ has $\log\operatorname w\ge(1-\eta_n)B_k\ge c(\cdot)$. Pick $t\in T'''$ with $|t|=k_*$. Then $T'''\restriction t$ is good for $t$, so $t\in\mathrm{Mark}_0$. But $t\in T''$ is unmarked, a contradiction.

*Claim B: construction of $U$.* Keep all nodes of length $\le n$. Above a marked node $s$:
* if $\mathrm{rk}(s)=0$, paste a fixed good tree $T'_s$;
* if $\mathrm{rk}(s)=r>0$, keep exactly the successors of rank $\le r-1$, whose norm is $\ge h(s)$, and recurse.

Ranks strictly decrease and the tree is finitely branching, so the set $F$ of paste points is finite (König). Every node of length $n$ is kept (Claim A), so $U$ agrees with $T$ through height $n$. Inequality (11) holds at every node of length $\ge n$: at recursion nodes by construction, and inside the pasted trees by goodness. Above $\max_{s\in F}|s|$, $U$ is a finite union of tails of conditions, so (10) holds. Hence $U\in\mathbb P$ and $U\le_n T$. Let $a_s$ be the value that $T'_s$ forces for $\tau$, and let $H=\max_{s\in F}|s|$. The generic branch passes through exactly one $s\in F$, which gives $\psi$. $\square$

*Why the cap $(1-\eta_n)B_k$ is needed.* Without it, a good tree would have to keep $\log\operatorname w\ge\log\operatorname w_T-1$ at all levels, which a deciding tree with only asymptotically full rate need not do.

(Lean: `pure_reading` and `finite_table` prove the one-tree version.)

---

## 3. Reading in the countable-support iteration: Lemma 8 (G5)

$P_\delta$ is the countable-support (CS) iteration of $\dot{\mathbb P}$, the $P_i$-name for $\mathbb P^{V[G_i]}$. Facts used:
* $P_\xi$ is a complete suborder of $P_\delta$;
* the order is coordinatewise: $r\le p$ iff $r\restriction i\Vdash r(i)\le p(i)$ for all $i$, at limits too;
* $r\le_{F,n}p$ iff $r\le p$ and $r\restriction i\Vdash r(i)\le_n p(i)$ for $i\in F$.

**Lemma 8.** Let $p\in P_\delta$ and $p\Vdash\tau\in X$ with $X\in V$, and let $F\subseteq\delta$ be finite and $n\in\omega$. Then there are $r\le_{F,n}p$ and a finite ground table $\Phi$ with $r\Vdash\tau=\Phi(\langle S^i\restriction h_i: i\in F\rangle)$. Moreover $r$ makes exactly **one** $\le_n$ step at each $i\in F$.

*Proof.* Induct on $|F|$, simultaneously for all lengths. For $F=\varnothing$, take $r\le p$ deciding $\tau$. Otherwise:

1. Let $i=\max F$, $j=i+1$, and $\mathcal D=\{q\le p: q\text{ decides }\tau\}$, with $a_q$ the decision. Then $\{q\restriction j:q\in\mathcal D\}$ is dense below $p\restriction j$: given $s\le p\restriction j$, extend $s^\frown p\restriction[j,\delta)$ to decide $\tau$.
2. Let $\dot q$ be a $P_j$-name with $p\restriction j\Vdash\dot q\in\mathcal D\wedge\dot q\restriction j\in\dot G_j$. Use a ground well-order of $\mathcal D$.
3. In $V[G_i]$, with $p\restriction i\in G_i$, apply Lemma 7 to $p(i)$, the $\dot{\mathbb P}$-name $\dot q$ and $X=\mathcal D$. This gives $U\le_n p(i)$ and a finite table $\psi$ with $U\Vdash\dot q=\psi(S^i\restriction h)$. The table $\psi$ is a finite set of pairs of ground objects, hence $\psi\in V$. Let $\dot U,\dot\psi$ be $P_i$-names.
4. By induction, applied to $P_i$, $p\restriction i$, $\dot\psi$ and $F\setminus\{i\}$, get $r'\le_{F\setminus\{i\},n}p\restriction i$ and a finite ground $\Phi'$ reading $\dot\psi$. Let $Q$ be the finite set of $q$ occurring in the tables in the range of $\Phi'$.
5. Put $r\restriction i=r'$ and $r(i)=\dot U$. For $\xi\in[j,\delta)$, let $r(\xi)$ be the $P_\xi$-name for $\dot q(\xi)$, the $\xi$-th coordinate of the $q$ selected by $G_j$. Then $\mathrm{supp}(r)\subseteq\mathrm{supp}(r')\cup\{i\}\cup\bigcup_{q\in Q}\mathrm{supp}(q)$ is countable.
6. **Claim.** For every $\xi\in[j,\delta]$, $r\restriction\xi\in P_\xi$, $r\restriction\xi\le p\restriction\xi$ and $r\restriction\xi\Vdash\dot q\restriction\xi\in\dot G_\xi$.

   Induction on $\xi$. The case $\xi=j$ holds by step 2. For $\xi>j$, the induction hypothesis gives $r\restriction\xi'\Vdash$ "$\dot q(\xi')$ is a condition $\le p(\xi')$" for $\xi'\in[j,\xi)$, because each $q\le p$ satisfies $q\restriction\xi'\Vdash q(\xi')\le p(\xi')$. Hence $r\restriction\xi\in P_\xi$ and $r\restriction\xi\le p\restriction\xi$.

   *Density.* Let $s\le r\restriction\xi$. Extend $s\restriction j$ to $s_1$ deciding $\dot q=q$. Since $s_1\Vdash q\restriction j\in G_j$, there is $s_2\le s_1,q\restriction j$. Put $s_3=s_2{}^\frown s\restriction[j,\xi)$. Then $s_3\le s$. Moreover $s_3\le q\restriction\xi$ coordinatewise: for $\eta\in[j,\xi)$, $s_3\restriction\eta\Vdash s(\eta)\le r(\eta)=\dot q(\eta)=q(\eta)$. So the conditions below some $q\restriction\xi$ that force $\dot q=q$ are dense below $r\restriction\xi$, and $r\restriction\xi\Vdash\dot q\restriction\xi\in G_\xi$.

   The density proof works directly at successor and limit stages. For comparison, [Goldstern, Fact 1.17](https://dmg.tuwien.ac.at/goldstern/www/papers/tools.pdf#page=11) describes membership of a ground condition in the generic filter at a limit. The explicit proof in v2.1.2 uses the common refinement through $j$ and the coordinatewise order.
7. At $\xi=\delta$, $r\Vdash\dot q\in G$, hence $r\Vdash\tau=a_{\dot q}$. The composite table is $\Phi(\vec\sigma)=a_{\psi(\sigma_i)}$ with $\psi=\Phi'(\vec\sigma\restriction F\setminus\{i\})$. It is finite and in $V$. The steps at $F\setminus\{i\}$ come from $r'$, and the step at $i$ is $\dot U\le_n p(i)$. That is one $\le_n$ step per protected coordinate. $\square$

*Standard template.* This is the Baumgartner–Laver fusion for CS iterations (Baumgartner–Laver, *Iterated perfect-set forcing*, Ann. Math. Logic 17 (1979)). The paper re-proves it because the losses in (11) must be counted.

---

## 4. Fusion and table form (§5.3), with full bookkeeping

**Input.** $p\in P_\delta$, a $P_\delta$-name $\dot x$ for a binary sequence (or for an $\omega$-sequence in a ground set), and optionally a coordinate $\theta$.

**Output.** $p^{\rm tab}\le p$ in table form, satisfying (5) uniformly, (10) at each coordinate, and forcing every legal finite row.

### 4.1 Rounds and bookkeeping (L613–622)

Build $p=p_0\ge p_1\ge\cdots$ and $F_0\subseteq F_1\subseteq\cdots$ with $|F_n|\le n+1$.
* At the end of round $a$, enumerate $\mathrm{supp}(p_{a+1})=\{\gamma_{a,b}:b<\omega\}$.
* Fix an $\omega$-type order of the pairs $(a,b)$ in which each pair is served at a round $>a$. In round $n$ protect the next unprotected $\gamma_{a,b}$ (round 0: protect $\theta$ if given).
* Then $\bigcup_nF_n\supseteq\bigcup_n\mathrm{supp}(p_n)$. This is the paper's "order of increasing sum of round and enumeration index". Write $n_i$ for the round that protects $i$.

### 4.2 Round $n$

**(A) Activation** of the new coordinate $i$ (L624–635).
* Let $\dot b_i$ be the least $b$ such that every node of $p_n(i)$ of length $k\ge b$ has $\log\operatorname w\ge 3B_k/4$. It exists by (10).
* Read $\dot b_i$ by Lemma 8 on $P_i$ with $F_{n-1}\cap i$ and parameter $n$. Let $L_i=\max(\text{finite range}\cup\{n\})$.
* Restrict $p_n(i)$ to a named node $\dot\sigma_i$ of length $L_i$.
* Effects: one $\le_n$ step at each protected $i'<i$. At $i$, a single stem below $L_i$. Families at nodes of length $\ge L_i$ are unchanged and have $\log\operatorname w\ge 3B_k/4$. Coordinates $>i$ are untouched.

**(B) Digit reading** (L638–639). Lemma 8 on $P_\delta$ for $\dot x\restriction(n+1)$ with $F_n$ and $n$. This makes one $\le_n$ step at each $i\in F_n$ and replaces the names above $\max F_n$, which is allowed because those coordinates are unprotected.

**(C) Tree readings in decreasing order** (L640–645). Write $F_n=\{i_1>i_2>\cdots\}$. For each $i_s$ in turn, read "the nodes of $p(i_s)$ of length $\le n+1$", a finite ground object, by Lemma 8 on $P_{i_s}$ with $F_n\cap i_s$ and $n$. This changes only coordinates $<i_s$.

### 4.3 Freezing invariant

*For $i\in F_n$ and every $n'\ge n$, $p_{n'+1}\restriction i$ forces that $p_{n'+1}(i)$ and $p_{n+1}(i)$ have the same nodes of length $\le n+1$.*

*Proof.*
* After the tree reading at $i$ in round $n$, the rest of round $n$ touches only coordinates $<i$, by the decreasing order. A forced statement survives strengthening of the prefix.
* Later rounds $n'>n$ touch $i$ only by $\le_{n'}$ steps, which keep all nodes of length $\le n'$, or leave $i$ alone. Activating a larger coordinate $i''$ is a $\le_{n'}$ step at $i$, through the Lemma-8 read of $\dot b_{i''}$ (counted in §4.4). Only the stem restriction at $i''$ and the tail replacement above $\max F$ leave $i$ alone.

In increasing order the claim would fail: a later reading at a larger coordinate could thin the earlier-read coordinate at height $n+1$ with a $\le_n$ step. $\square$

### 4.4 Loss accounting

Fix a protected $i$ and a round $n'\ge n_i$. The one-step losses at $i$ in round $n'$ are:

| source | number |
|---|---|
| (A) activation of a larger new coordinate | $\le1$ |
| (B) digit reading | $1$ |
| (C) tree readings at protected coordinates $>i$ | $\le|F_{n'}|-1\le n'$ |
| total | $\le n'+2$ (the paper allows $n'+3$) |

* A $\le_{n'}$ step changes only families at nodes of length $\ge n'$, and rounds $n'\ge k+1$ fix the level-$k$ families (§4.3). So the families at level $k$ take at most $\sum_{n'=n_i}^{k}(n'+3)\le(k+1)(k+6)/2$ steps.
* Every cap is at least $(1-\eta_0)B_k=7B_k/8$.

### 4.5 The limit is a condition

Put $\mathrm{supp}(p_\omega)=\bigcup_n\mathrm{supp}(p_n)$, with $p_\omega(i)$ the $P_i$-name for $\bigcap_np_n(i)$ (the full tree off the supports).

**Claim.** For all $\xi\le\delta$, $p_\omega\restriction\xi\in P_\xi$ and $p_\omega\restriction\xi\le p_n\restriction\xi$ for all $n$.
* Limit $\xi$: the support is countable and the order is coordinatewise.
* Step $\xi=i+1$: work in $V[G_i]$ with $p_\omega\restriction i\in G_i$. The $p_n(i)$ are decreasing conditions. Let $T_\omega=\bigcap_np_n(i)$. By §4.3, $T_\omega$ has the same nodes of length $\le n+1$ as $p_{n+1}(i)$ for $n\ge n_i$, so it is a nonempty tree. It has no terminal nodes: a node of length $h$ has a successor in $p_{h+1}(i)$, and that frozen node lies in every later tree. Also $\mathrm{Succ}_{T_\omega}(s)=\mathrm{Succ}_{p_{k+1}(i)}(s)$ for $|s|=k$.
  * **Uniform rate (5).** For $k\ge L_i$, by §2.1 and §4.4, $\log\operatorname w\ge 3B_k/4-(k+1)(k+6)/2\ge B_k/2$. The last inequality holds for **every** $k$, since $B_k/4\ge 64>(k+1)(k+6)/2$ at $k=0$ and $B_k$ grows as a tower. The bound is uniform in $i$ and in the history.
  * **Full rate (10).** Fix $r\ge n_i$. The tree $p_r(i)$ is a condition in $V[G_i]$, and all later caps are $\ge(1-\eta_r)B_k$. By §2.1, $\log\operatorname w_{T_\omega}(s)\ge\min(\log\operatorname w_{p_r(i)}(s),(1-\eta_r)B_k)-(k+1)(k+6)/2$. So $\liminf\ge1-\eta_r$, and letting $r\to\infty$ gives $\ge1$.

  Hence $T_\omega\in\mathbb P^{V[G_i]}$ and $T_\omega\subseteq p_n(i)$. $\square$

### 4.6 Table form (L670–679)

* For $i$ protected and a height $h$, use round $n=\max(h,n_i)$. Its reading $\Phi_{i,n}$ is a finite ground table on prefixes of $S^{i'}$, $i'\in F_n\cap i$, giving the nodes of length $\le n+1$. These are frozen (§4.3).
* Let $p^{\rm tab}(i)$ be the canonical evaluation of these tables, with a full-tree default on malformed inputs. By induction on coordinates $p_\omega\restriction i\Vdash p_\omega(i)=p^{\rm tab}(i)$, so the two conditions are equivalent.
* The family at the move $(i,k)$ is $\mathrm{Succ}(S^i\restriction k)$. It depends on the first $k$ choices at $i$ and on finitely many moves $(i',k')$ with $i'<i$, of any level. Those are $\prec$-earlier in the coordinate-first order.
* Digit $m$ of $x$ depends on finitely many moves.
* Before $L_i$ the tree is one stem, so the moves there are deterministic given their dependencies.
* $|\{i:L_i\le k\}|\le|\{i:n_i\le k\}|\le k+1$, because $L_i\ge n_i$ and one coordinate is protected per round.

### 4.7 Every legal finite row is forced (L681–693)

Let $a$ be legal on a finite dependency-closed set $Z$ with coordinates $i_1<\dots<i_m$. Then $Z\cap(\{i_s\}\times\omega)=\{i_s\}\times[0,k_s)$. Restrict coordinate $i_1$, then $i_2$, and so on, to the stem $\sigma_s=(a(i_s,0),\dots,a(i_s,k_s-1))$.

At stage $s$ the prefix already forces $S^{i_{s'}}\supseteq\sigma_{s'}$ for $s'<s$. So it forces the values of all dependencies of the moves $(i_s,k)$, $k<k_s$, and therefore forces the families along $\sigma_s$ to be the tabulated ones. These contain $a(i_s,k)$ by legality. So $\sigma_s$ is a node and the restriction is a condition.

*Coherence.* If $p^{\rm tab}$ forces a finitary property of the generic row, every legal row has it. Otherwise force the violating row. This applies to: nonempty families, determinism before $L_i$, (5) at levels $\ge L_i$, consistency of the digit readings, and any forced instance of (6).

### 4.8 Lemma 9 (thinning)

Let $\mathcal T'$ be a thinning of the tables of $p^{\rm tab}$, with loss $\le\lambda(k)=o(B_k)$ on legal histories. Put $r(i)$ = the tree of nodes following $\mathcal T'$ along the generic branches below $i$.

* By induction, $r\restriction i\le p^{\rm tab}\restriction i$ and the generic history below $i$ is $\mathcal T'$-legal.
* So $r(i)$ is a nonempty tree with no terminal nodes contained in $p^{\rm tab}(i)$.
* In $V[G_i]$, $p^{\rm tab}(i)$ has full rate, and $\log\operatorname w_{r(i)}\ge\log\operatorname w_{p^{\rm tab}(i)}-\lambda(k)$. Hence $r(i)$ satisfies (10).
* The support is the same. Limits are coordinatewise.

*Second form.* Keep $p^{\rm tab}\restriction\theta$, take $\mathcal T'$ to be a $P_\theta$-name for a thinning of the tail tables with values below $\theta$ frozen, and use the same construction for $i\ge\theta$. $\square$

---

## 5. Cardinals, continuum and the Cichoń remark (§5.4)

### 5.1 $\omega_1$ and $\omega^\omega$-bounding (L717–721)

Run the fusion of §4 with "read $\dot f(n)$" in place of (B) in round $n$, where $\dot f:\omega\to\mathrm{Ord}$. Each reading has finite range $a_n\in V$. The limit $p_\omega$ forces $\dot f(n)\in a_n$ for all $n$. Hence:
* every countable set of ordinals in the extension is covered by a ground countable set, so **$\omega_1$ is preserved**;
* if $\dot f:\omega\to\omega$, then $p_\omega\Vdash\dot f\le g$ with $g(n)=\max a_n\in V$, so **$P_\delta$ is $\omega^\omega$-bounding**.

This holds at every length $\delta$. Neither CH nor properness is used.

*Cross-check (not used by the paper).* Lemma 7 holds in every $V[G_\alpha]$. A fusion inside a countable $N\prec H(\chi)$ then shows $\mathbb P$ is proper there, and Shelah's iteration theorem gives properness of $P_\delta$: Shelah, *Proper and Improper Forcing* (1998), Ch. III §3; Jech, *Set Theory* (2003), Thm 31.15; Goldstern, *Tools*, Cor. 3.19. Also, $\omega^\omega$-bounding is preserved by CS iterations of proper forcings (Goldstern, *Tools*, Cor. 6.6).

### 5.2 $\aleph_2$-chain condition (L723–737)

Take $\aleph_2$ conditions and extend each to table form $p_\xi$ with support $A_\xi$ ($\xi<\omega_2$).
1. For $\xi$ in $S^2_1=\{\xi<\omega_2:\mathrm{cf}\,\xi=\omega_1\}$, $\sup(A_\xi\cap\xi)<\xi$ because $A_\xi$ is countable. By Fodor, it is bounded by a fixed $\gamma$ on a stationary set.
2. **CH:** $\gamma$ has $\le\aleph_1^{\aleph_0}=\aleph_1$ countable subsets. So $A_\xi\cap\xi=R$ on a stationary set.
3. Choose indices $\xi_\alpha$ increasing with $\xi_\alpha>\sup A_{\xi_\beta}$ for $\beta<\alpha$. Then $A_{\xi_\beta}\cap A_{\xi_\alpha}=R$, and $R$ is an initial segment of every $A_{\xi_\alpha}$: $R\subseteq\xi_\alpha\le\min(A_{\xi_\alpha}\setminus R)$.
4. The tables at coordinates of $R$ depend only on earlier coordinates of the support, and those lie in $R$. **CH:** there are $\le2^{\aleph_0}=\aleph_1$ countable systems of finite tables on the countable set $R$. So two indices $\beta<\alpha$ have the same root tables.
5. Let $r$ consist of the common root tables plus the tables of $p_{\xi_\beta}$ on $A_{\xi_\beta}\setminus R$ and of $p_{\xi_\alpha}$ on $A_{\xi_\alpha}\setminus R$. By induction on coordinates, $r\restriction i\le p_{\xi_\beta}\restriction i,\ p_{\xi_\alpha}\restriction i$. At $i\in A_{\xi_\alpha}\setminus R$, $r(i)=p_{\xi_\alpha}(i)$ is forced to be a condition by $p_{\xi_\alpha}\restriction i\ge r\restriction i$, and $p_{\xi_\beta}(i)$ is the full tree there. So $r$ extends both. $\square$

Hence all cardinals $\ge\aleph_2$ are preserved, and with §5.1 the extension is cardinal-preserving.

*Cross-check.* Under CH, a CS iteration of length $\le\omega_2$ of proper forcings of size $\le\aleph_1$ has the $\aleph_2$-c.c. (Shelah, *Proper Forcing*, LNM 940 (1982), and *Proper and Improper Forcing*, Ch. III; stated in Goldstern, *Tools*, Introduction). The hypothesis $|\mathbb P^{V[G_\alpha]}|=\aleph_1$ holds by §5.3.

### 5.3 $2^{\aleph_0}=\aleph_2$ (L739–749)

* Every real in $V[G_\xi]$ is the value of a total ground reading on a countable subset of $\xi$. Reading conditions are dense by §4, and a default value makes the reading total.
* For $\xi<\omega_2$ there are $\le\aleph_1^{\aleph_0}\cdot2^{\aleph_0}=\aleph_1$ readings (**CH**), so CH holds in $V[G_\xi]$.
* At $\omega_2$ there are $\le\aleph_2^{\aleph_0}=\aleph_2$ readings (**CH**, with Hausdorff's formula). Also every real appears at a bounded stage: Goldstern, *Tools*, Lemma 1.20.
* Lower bound: $S^i\notin V[G_i]$ (§2.1), so $i\mapsto S^i$ is injective. Hence $2^{\aleph_0}=\aleph_2$.

### 5.4 Remark: $\mathfrak d=\operatorname{cov}(\mathcal M)=\aleph_1$ and $\operatorname{non}(\mathcal N)=\aleph_2$ in the final model

Version 2.1 includes this observation in §5.4. It is a useful check against other recent work.

**(a) $\mathfrak d=\aleph_1$, hence $\operatorname{cov}(\mathcal M)=\mathfrak b=\aleph_1<\mathfrak c$.** By §5.1, $\omega^\omega\cap V$, which has size $\aleph_1$ by CH, is dominating. For any dominating $D$, $\omega^\omega=\bigcup_{f\in D}\{x:x\le^*f\}$, and each set on the right is a countable union of compact nowhere dense sets, hence meager. So $\operatorname{cov}(\mathcal M)\le\mathfrak d$.

*Consequence.* The construction of subfields of every dimension under $\operatorname{cov}(\mathcal M)=\mathfrak c$ (Yu, cited as [Yu]) does not apply here, so the two results are compatible.

**(b) Every set of reals of size $\aleph_1$ has dimension $0$, so $\operatorname{non}(\mathcal N)=\operatorname{non}(\mathcal H^s)=\aleph_2$ for $0<s\le1$.**
* Let $|A|=\aleph_1$ in $V[G_{\omega_2}]$. By the $\aleph_2$-c.c., $A\subseteq V[G_\xi]$ for some $\xi<\omega_2$.
* **The generic slalom captures every old real.** Given $x\in V[G_\xi]\cap[0,1]$ and $T\in\mathbb P^{V[G_\xi]}$, take $k_*$ with all norms $\ge2$ at levels $\ge k_*$. Let $T'$ be the set of $s\in T$ with $x\restriction N_k\in s_k$ for $k_*\le k<|s|$. By (4) each family loses at most one word, so the norm stays $\ge\operatorname w-1\ge1$ and $\log(\operatorname w-1)\ge\log\operatorname w-1$. Hence $T'\in\mathbb P$, and $T'$ forces $x\in Z(S^\xi)$.
* So $A\subseteq\bigcup_z(z+Z(S^\xi))$, which has dimension $0$.

Neither $\mathfrak d\le\operatorname{non}(\mathcal N)$ nor the reverse is a ZFC theorem. Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line* (1995), Ch. 7, realizes the $\aleph_1/\aleph_2$ assignments of Cichoń's diagram. Two consequences for the rings:
* a ring of dimension in $(0,1)$ would have size $\mathfrak c$;
* Mauldin's CH field from $V$ drops to dimension $0$ in the extension, which is consistent with his theorem needing CH.

This also explains why Proposition 10 is about *new* reals: old reals are trapped for free.

### 5.5 Where CH is used

| Use | Place |
|---|---|
| $\aleph_1^{\aleph_0}=\aleph_1$ countable subsets of a bounded segment | §5.2 step 2 |
| $2^{\aleph_0}=\aleph_1$ root table systems | §5.2 step 4 |
| $\le\aleph_1$ reals in $V[G_\xi]$, $\xi<\omega_2$; $\aleph_2^{\aleph_0}=\aleph_2$ | §5.3 |
| lists of $\le\aleph_1$ names per $\xi$, so $g(\xi)<\omega_2$ | Lemma 12 (L835–846) |
| Mauldin's positive direction | Corollary 2 (not part of the forcing) |

Not used: Lemmas 7–9, the fusion, $\omega_1$-preservation, Theorem 6 and Proposition 10 are ZFC arguments.

---

## 6. The table lemma (§4): Theorem 6\*

### 6.0 The statement Proposition 10 uses (G1)

**Theorem 6\* (finite form).** Assume the setting of §3:
* $I$ countable, well-ordered, with least element $i_*$;
* finite $\prec$-earlier dependencies; activation levels with $|\{i:L_i\le k\}|\le k+1$; determinism before activation;
* (5) for $k\ge k_1$, and (6) for $k\ge k_0$;
* a reading of $x\in[0,1]$;
* $Y\subseteq[-C,C]^2$ with $\dim_HY>2t$, and a code $(O_n)$ of exponent $t\in(0,1)$.

Then there are $y=(u,v)\in Y$, a thinning $\mathcal T^*$ and an integer $m_0$ such that:
1. at every move of level $k$, on every $\mathcal T^*$-legal history, the new family is nonempty and its log norm has dropped by at most
$$\lambda(k)=2\log Q_k\prod_{\ell_0\le j<k}(1+C_j)+1+\log Q_k=o(B_k)$$
(and by $0$ below $\ell_0$);
2. for every bucket $m\ge m_0$ and every $\mathcal T^*$-legal path, test (2) fails for $y$ at $m$, that is, $\operatorname{dist}(ux_m+v,O_n)>(C+1)2^{-m}$ for every $n$ in the bucket.

Since $|u(x-x_m)|\le C2^{-\lceil qm\rceil-3}$, part 2 implies the printed conclusion $ux+v\notin O_n$ for $n\ge m_0$. The converse fails. Membership $ux+v\in O_n$ is not witnessed by a single finite row, so the proof of Proposition 10 uses part 2. The printed form would also suffice, by compactness. For fixed $n$ the legal paths form a compact space, $x$ depends continuously on the path and $O_n$ is closed, so the exclusion of $O_n$ is decided by a fixed finite number of digits, which is a finite and absolute fact. G1 is therefore a matter of presentation. The **proof** in §4 proves part 2: Hit's payoff is "some bucket of the group passes (2)" (L347), and the proof ends with "all sufficiently late hits are excluded" (L494–495). Version 2 of the paper states this as Theorem 6\*, with the compactness remark.

The rest of this section is that proof, written out.

### 6.1 Constants (L297–330)

* Fix $d$ with $2t<d<\dim_HY$, then $q>1$, $\varepsilon$, $b<b'$ as in (1), $K$ as in (3), and $A>4/\varepsilon$.
* Groups: group $\ell$ consists of the buckets $m=\lfloor q^j\rfloor$ with $AN_\ell\le m<AN_{\ell+1}$, and $J_\ell=O(N_\ell)$ is their number.
* $H_\ell=\prod_{k<\ell}\big((2^{N_k}+1)^{2^{B_k}}\big)^{k+1}$ bounds the number of choice vectors at active moves of level $<\ell$. So $\log H_\ell=O(\ell^2N_{\ell-1}2^{B_{\ell-1}})$, hence $\log\log H_\ell\approx\sqrt{N_{\ell-1}}=o(N_{\ell-1})=o(\log N_\ell)$. This is (7), "$\log H_\ell\le N_\ell^{o(1)}$".
* $C_\ell=KJ_\ell^3H_\ell^2+1$ and $Q_\ell=2^{N_\ell^{1/4}}$.

**Choose $\ell_0$** so that:
1. $\ell_0\ge\max(k_0,k_1,L_{i_*})$;
2. every $m\ge AN_{\ell_0}$ is large enough for Lemma 5, for $2^{2qm+10-K(b'-b)m}<1$, and for $2^{-N_\ell}-2^{-qm-2}\ge2^{-\varepsilon m}/2$;
3. for every $k\ge\ell_0$: $C_k/Q_k<1/4$, $3J_kH_k<2^{B_k/3}/4$, $k\le Q_k/2$, $\log(1+C_k)\le N_k^{1/4}$, and $2\log Q_k\prod_{\ell_0\le j<k}(1+C_j)<B_k/6$.

*Check of the last bound.* $\sum_{j<k}N_j^{1/4}\le2N_{k-1}^{1/4}$, so the product is $\le2^{2N_{k-1}^{1/4}}$, while $\log Q_k=2^{N_{k-1}/4}$ and $B_k=2^{N_{k-1}/2}$. Shortening the product only helps, so the bound holds uniformly in the starting index.

### 6.2 The game $G(\ell,y,\mathcal T)$ (L332–367)

* **Arena.** $M=M_\ell(\mathcal T)$ is the dependency closure of the moves reading the digits used by the tests of group $\ell$, together with $(i_*,\ell)$. It is finite (§1.3). The moves of $M$ are played in $\prec$-order, and a position is a $\mathcal T$-legal assignment of an initial segment of $M$.
* **Moves.**
  * At an inactive move the unique option is taken.
  * At an active move of level $k<\ell$, **Hit** selects freely.
  * At level $k=\ell$, **Avoid** picks a subfamily of norm $\ge w/Q_\ell$ and Hit selects from it.
  * At level $k>\ell$, Avoid names $D$ with $|D|\le\lfloor w/Q_k^2\rfloor$ and Hit selects an option $\supseteq D$, which exists by (4) since $\lfloor w/Q_k^2\rfloor<w$.
* **Payoff.** Hit wins iff some bucket of group $\ell$ passes test (2) for $y$ with the input read inside $M$.
* **Determinacy.** The game is finite: finitely many moves and finitely many choices each. By Zermelo, every position has a label (Hit or Avoid) that depends only on the assignment.

**Lemma H (at a Hit-labelled position at an active move with current family of norm $w$).**
1. If $k<\ell$, some selection is Hit-labelled.
2. If $k=\ell$, the Avoid-labelled selections $L$ have $\operatorname w(L)<w/Q_\ell$, otherwise Avoid would offer $L$. So there is $D$ with $|D|<w/Q_\ell$ such that every option $\supseteq D$ is Hit-labelled.
3. If $k>\ell$, the Hit-labelled selections $W$ contain an option $\supseteq D$ for every allowed $D$. So $\operatorname w(W)\ge\lfloor w/Q_k^2\rfloor+1>w/Q_k^2$, and restricting to $W$ loses $<2\log Q_k$.

**Lemma A (at an Avoid-labelled position).**
1. If $k<\ell$, every selection is Avoid-labelled.
2. If $k=\ell$, some subfamily of norm $\ge w/Q_\ell$ consists of Avoid-labelled selections.
3. If $k>\ell$, some $D$ with $|D|\le\lfloor w/Q_k^2\rfloor$ makes every option $\supseteq D$ Avoid-labelled.

(Lean: `equal_level`, `later_level`.)

### 6.3 Visits, successes, restarts (L369–401)

Visit the groups in an $\omega$-sequence in which every group occurs infinitely often. Each group $\ell$ keeps a list $\Lambda_\ell$ of successes. An **epoch** of $\ell$ is the time between two restarts of $\Lambda_\ell$.

At a visit to $\ell$ with current tables $\mathcal T$:
* **Exceptions.** $E_\ell=\bigcup_{m}\bigcup_{\sigma}\mathrm{Mark}_m(I^m_\sigma)$. Here $m$ ranges over the buckets of group $\ell$, $\sigma$ over the subsequences of positions of $\Lambda_\ell$ of length $\le K$ (including the empty one), and $I^m_\sigma$ is the set of separated mesh pairs at $m$ that two-hit $y_p$ for every $p\in\sigma$. Further, $\mathrm{Mark}_m(I)$ is the set of level-$m$ closed squares meeting the two-hit sets of at least $2^{-(b'-b)m}|I|$ members of $I$, empty if $I=\varnothing$. By Lemma 5 and double counting, $|\mathrm{Mark}_m(I)|\le2^{b'm}$. (Lean: `exception_bound`.)
* **Success.** If some $y\in Y\setminus E_\ell$ has the root of $G(\ell,y,\mathcal T)$ Hit-labelled, choose one and record:
  * (i) at Hit-labelled positions at active moves of level $<\ell$, a Hit-labelled choice $c(h)$;
  * (ii) at those of level $\ell$, a set $D(h)$ as in Lemma H.2;
  * (iii) **actual thinning** only at levels $>\ell$: at a Hit-labelled position the family is replaced by $W$, and the dependency list is enlarged by the $\prec$-earlier moves of $M$.

  Append $y$ to $\Lambda_\ell$ and **restart** every $\Lambda_{\ell'}$ with $\ell'>\ell$. Thinnings are kept.

**I1.** A success at $\ell$ changes only moves of level $>\ell$, each once per history, at log-cost $<2\log Q_k$.

**I2 (freezing; G3).** *During an epoch of $\ell$, the tables **and the dependency lists** of all moves of level $\le\ell$ are unchanged.*

*Proof.* Only successes change tables. A success at $\ell'<\ell$ restarts $\Lambda_\ell$ and so ends the epoch. A success at $\ell'\ge\ell$ changes levels $>\ell'\ge\ell$. $\square$

The set of legal histories can shrink, through thinning of $\prec$-earlier moves of higher level, but the table on its old domain is still there. So the records $c(h),D(h)$ of different successes in one epoch refer to the same families with the same norms. The paper states only the tables part (L395–396). The batch argument also needs the dependency lists.

**I3 (guarantee).** Let $s$ be a success of $\ell$ made with tables $\mathcal T_s$, and let $\mathcal T$ be any later thinning. Every $\mathcal T$-legal path that follows $c_s$ at Hit-labelled positions below level $\ell$ and selects options $\supseteq D_s(h)$ at level $\ell$ hits $y_s$ in group $\ell$.

*Proof.* Its restriction to $M_s$ is a play of $G_s$, because $\mathcal T$-legal implies $\mathcal T_s$-legal. Induction along $M_s$ keeps it Hit-labelled:
* below $\ell$: Lemma H.1;
* at level $\ell$: Lemma H.2;
* above $\ell$: the current family is $\subseteq W$ by (iii).

The terminal position is Hit-labelled, which is Hit's payoff. $\square$

**I4 ($K$-step marking).** *Within an epoch of $\ell$, no separated mesh pair at a bucket $m$ of group $\ell$ two-hits all of $y_{p_1},\dots,y_{p_K}$ for positions $p_1<\dots<p_K$.*

*Proof.* When $y_{p_s}$ was chosen, $\Lambda_\ell$ already contained $p_1,\dots,p_{s-1}$, in the same epoch. So $y_{p_s}\notin\mathrm{Mark}_m(I^m_{(p_1..p_{s-1})})$. Every pair in $I^m_{(p_1..p_s)}$ has $y_{p_s}$ in its two-hit set, so it meets an unmarked square containing $y_{p_s}$. Hence $|I^m_{(p_1..p_s)}|<2^{-(b'-b)m}|I^m_{(p_1..p_{s-1})}|$. Starting from at most $(2^{\lceil qm\rceil+3}+1)^2\le2^{2qm+10}$ pairs, after $K$ steps fewer than one pair remains. $\square$ (Sublists of length $\le K-1$ would suffice. The paper's $\le K$ is harmless.) (Lean: `Light.decay`, `marked_epoch`.)

### 6.4 The epoch bound (L403–460), in detail

**Proposition EB.** For every $\ell\ge\ell_0$ and at all times:
* every epoch of $\ell$ has fewer than $C_\ell$ successes;
* every active family at level $\ell$, on every legal history, has $\log\operatorname w\ge B_\ell/3$.

*Proof by induction on $\ell$.*

**Step 1 (counting the successes below $\ell$).** Let $T_j$ be the number of successes at groups $\ell_0..j$ up to the current time. The number of epochs of $j$ is at most $1+T_{j-1}$, and each has at most $C_j-1$ successes. So $1+T_j\le(1+T_{j-1})C_j$, and $1+T_{\ell-1}\le\prod_{\ell_0\le j<\ell}(1+C_j)$. (Lean: `cumulative`.)

**Step 2 (the level-$\ell$ norm).** Only successes below $\ell$ thin level $\ell$ (I1), at cost $<2\log Q_\ell$ each. So the loss is $<2\log Q_\ell\,T_{\ell-1}<B_\ell/6$ by the choice of $\ell_0$, and (5) gives $\log\operatorname w\ge B_\ell/2-B_\ell/6=B_\ell/3$.

**Step 3 (one batch serves all successes).** Suppose an epoch of $\ell$ reaches successes $s_1,\dots,s_{C_\ell}$, and let $\mathcal T$ be the tables just after the last one.
* For an active level-$\ell$ move $\mu$ and a full history $h$, let $U_\mu(h)$ be the union of $D_s(h\restriction M_s)$ over those $s$ for which $h\restriction M_s$ is Hit-labelled in $G_s$. By I2 the family at $\mu$ along $h$, and its norm $w$, are the same for all $s$. So $|U_\mu(h)|<C_\ell w/Q_\ell<w/4$.
* Build batches $\beta=0,1,\dots,J_\ell$ in turn. For batch $\beta$ fix a choice function on moves of level $\ge\ell$:
  * unique option at inactive moves;
  * at an active level-$\ell$ move, an option $\supseteq U_\mu(h)\cup W_\beta$ when $\mu=(i_*,\ell)$, and $\supseteq U_\mu(h)$ otherwise. Here $W_\beta$ is the set of length-$N_\ell$ prefixes of the inputs of all paths in earlier batches, plus their binary-order neighbours, so $|W_\beta|\le3J_\ell H_\ell<2^{B_\ell/3}/4\le w/4$. The total requirement is $<w/2$, so such an option exists by (4);
  * any option at higher levels.
* Batch $\beta$ is the set of $\mathcal T$-legal paths following this function. A path is determined by its choices at the active moves of level $<\ell$, by $\prec$-recursion, even though low levels of later coordinates come after high levels of earlier ones. So each batch has at most $H_\ell$ paths. (Lean: `determine`, `shared_continuation`.)
* **(α) Each batch hits every $y_s$.** Build a path along $\prec$: below level $\ell$ choose $c_s(h)$ at Hit-labelled positions of $G_s$ (legal, since level $<\ell$ is frozen by I2) and anything legal elsewhere, and follow the choice function from level $\ell$ up. The path lies in the batch and satisfies I3, because $U\supseteq D_s$.
* **(β) Separation.** Let $P\in$ batch $\beta$ and $P'\in$ batch $\beta'<\beta$. $P$'s option at $(i_*,\ell)$ contains $x(P')\restriction N_\ell$ and its neighbours. By (6) for $P$ ($\ell\ge k_0$; $P$ is legal for the original tables), $x(P)\restriction N_\ell$ is none of these words. So the two closed level-$N_\ell$ intervals are disjoint and non-adjacent, and $|x(P)-x(P')|\ge2^{-N_\ell}$, even at dyadic endpoints. Then $|x_m(P)-x_m(P')|\ge2^{-N_\ell}-2^{-qm-2}\ge2^{-\varepsilon m}/2$, since $\varepsilon m>4N_\ell$. So the truncations form a separated mesh pair.
* **(γ) Pigeonhole.** For each $s$ and each $\beta$ choose a path of batch $\beta$ hitting $y_s$ and a bucket where it hits. Among $J_\ell+1$ batches two, $\beta'<\beta$, share a bucket $m$. The data $(m,\beta',\beta,\text{path},\text{path})$ take at most $J_\ell\binom{J_\ell+1}2H_\ell^2\le J_\ell^3H_\ell^2$ values. Since $C_\ell>KJ_\ell^3H_\ell^2$, at least $K$ successes share one value. Their positions, all in one epoch, and that separated pair contradict I4. $\square$ (Lean: `batch_pigeonhole`, `epoch_bound`, `slalom_epoch`.)

**Why restarts are needed.** They maintain I2. Without them a lower success could thin level $\ell$ mid-epoch, and the records of different successes would refer to different families.

### 6.5 Stabilization and simultaneous avoidance (L462–496)

1. **Finitely many changes per move.** A level-$k$ move is changed only by the at most $T_{k-1}$ successes below $k$, and this bound is uniform in time. So the final tables $\mathcal T_\infty$ exist and have finite dependency lists.
2. **Stable arenas.** The final arena $M_\ell(\mathcal T_\infty)$ is finite. Once all its moves are final, the closure computed at a visit equals it. (Lean: `stable_visit`.)
3. **Stable lists.** $\Lambda_\ell$ changes finitely often: finitely many restarts and fewer than $C_\ell$ successes per epoch. Let $E^\infty_\ell$ be the final exceptions. At a later visit there is no success, so for every $y\in Y\setminus E^\infty_\ell$ the root of $G(\ell,y,\mathcal T_\infty)$ is Avoid-labelled.
4. **The exceptional limsup is small.** At a bucket $m$ there are at most $(1+C_\ell)^{K+1}2^{b'm}=2^{(b'+o(1))m}$ squares of side $2^{-m}$, because $\log(1+C_\ell)=N_\ell^{o(1)}$ and $m\ge AN_\ell$. The set of $y$ lying in exceptional squares at infinitely many buckets has $s$-cost $\to0$ for every $s>b'$, hence dimension $\le b'<d<\dim_HY$. Pick $y\in Y$ outside it. Then $y\notin E^\infty_\ell$ for all $\ell\ge\ell_1$.
5. **Combine the strategies.** For $\ell\ge\ell_1$ fix a winning Avoid strategy $\sigma_\ell$. At an active move $(i,k)$ with $k\ge\ell_1$, take group $k$'s subfamily (norm $\ge w/Q_k$), if $(i,k)\in M_k$ at an Avoid-labelled position, and impose the requirements of groups $\ell_1\le\ell<k$. Those are fewer than $k$ requirements of size $\le\lfloor w/Q_k^2\rfloor$ each, so the norm stays $\ge w/Q_k-k\,w/Q_k^2\ge w/(2Q_k)\ge1$. Groups $\ell>k$ impose nothing (Lemma A.1). The loss is $\le1+\log Q_k$, and the dependencies stay finite and $\prec$-earlier. (Lean: `simultaneous_avoidance`, `simultaneous`.)
6. **Every path avoids.** On every resulting path, induction along each $M_\ell$ ($\ell\ge\ell_1$) keeps every position Avoid-labelled (Lemma A). So no bucket of any group $\ell\ge\ell_1$ passes (2). Take $m_0$ to be the first bucket of group $\ell_1$. This proves part 2 of Theorem 6\*.
7. **The loss bound.** Part 1 follows from Step 2 of EB for every level, plus the cost of step 5. $\square$

Point 5 is why subfamily moves are reserved for $k=\ell$: only one group asks for a subfamily at a given level, and requirements from different groups can be united.

### 6.6 Finite certificates (G4)

**Lemma C.** Let $\mathcal T^*$ be as in Theorem 6\* and let $m$ be a bucket. Let $T_m$ be the closure, under the dependencies of $\mathcal T^*$ (old dependencies included), of the moves reading the first $\lceil qm\rceil+3$ digits.
1. $T_m$ is finite (König, §1.3).
2. Let $\mathrm{Rows}_m$ be the set of assignments on $T_m$ that are legal at every move of $T_m$. Then "every $\mathcal T^*$-legal path fails (2) at $m$" holds iff no row in $\mathrm{Rows}_m$ passes (2) at $m$.

*Proof.* A passing path restricts to a passing row. Conversely, a row extends to a legal path (§1.3). This needs nonempty families on every legal history, which holds: Hit families have norm $>\lfloor w/Q_k^2\rfloor\ge0$, and the combined Avoid families have norm $\ge w/(2Q_k)>0$. The test depends only on digits read inside $T_m$. $\square$

"$\mathrm{Rows}_m$ contains no passing row" mentions only finitely many finite objects (options, finite tables, a dyadic rational $x_m$, the finite lists $O_n$) and the real $y$. It is therefore **absolute** between transitive models containing $\mathcal T^*$ and $y$.

(Lean: `finite_certificate`, `row_iff_run`, `uniform_certificates`. Also `missing_dependency`, which shows that omitting a dependency breaks this, and `pointwise_not_uniform`, which shows that a path-dependent cutoff does not suffice.)

---

## 7. Proposition 10 (§6), written out

**Proposition 10.** Let $\theta<\delta$. In $V[G_\theta]$ let $Y$ be bounded with $\dim_HY>2t$, and let $B$ be given by a code of exponent $t$. Then in $V[G_\delta]$, every $x$ with $ux+v\in B$ for all $(u,v)\in Y$ lies in $\bigcup_z(z+Z(S^\theta))$.

*Proof.* Suppose $p\in P_\delta$ forces a counterexample $\dot x$, with $P_\theta$-names $\dot Y$ and $\dot c$, and with $p\restriction\theta$ forcing the hypotheses.

1. **Fix the data.** Strengthen to decide an integer $C$ with $\dot Y\subseteq[-C,C]^2$ (by strengthening the prefix), the integer part $z$ of $\dot x$, and $k_0$ such that $(\dot x-z)\restriction N_k\notin S^\theta_k$ for $k\ge k_0$, for a fixed name of the binary expansion. Such a $k_0$ exists: $\dot x-z\notin Z(S^\theta)$, so for large $k$ it lies in no closed interval of a word of $S^\theta_k$, while it lies in the interval of its own word.
2. **Shear.** $Y'=\{(u,v+zu)\}$ is a bi-Lipschitz image of $Y$, lies in $[-C',C']^2$ with $C'=C(1+|z|)$, and has $\dim_H Y'>2t$. Also $ux+v=u(x-z)+(v+zu)$.
3. **Table form in $V$** (§4). Get $p_2\le p_1$ in table form, with $\theta$ protected in round 0 and the digits of $\dot x-z$ read. By §4.7, every legal finite row satisfies (5), determinism and (6) at $(\theta,k)$ for $k\ge k_0$.
4. **Freeze below $\theta$.** Let $G_\theta\ni p_2\restriction\theta$. In $V[G_\theta]$ let $\mathcal T^\theta$ consist of the tables of $p_2$ at coordinates $I'=\mathrm{supp}(p_2)\setminus\theta$, with dependencies below $\theta$ replaced by their generic values. $I'$ is countable with least element $\theta$. Every hypothesis of Theorem 6\* holds. If one failed, a finite $\mathcal T^\theta$-legal tail row plus the finitely many frozen moves it needs (closed under dependencies, with generic, hence legal, values) would be a finite legal ground row violating §4.7. (Lean: `frozen_certificate`.)
5. **Apply Theorem 6\* in $V[G_\theta]$** to $\mathcal T^\theta$, $Y'$, $C'$ and the code. This is the only use of $\dim_HY>2t$, and it happens in the prefix model. Get $y'=(u,v')$, $\mathcal T^\sharp$ with loss $\le\lambda(k)$, and $m_0$. By Lemma C, $\mathrm{Rows}_m(\mathcal T^\sharp)$ has no passing row for every $m\ge m_0$.
6. **Lift.** Choose $P_\theta$-names (maximum principle) and apply Lemma 9 (second form) to get $r\le p_2$ on the same support.
7. **Contradiction.** Let $G\ni r$. The tail branches form a $\mathcal T^\sharp$-legal path, because each $S^i$ runs through $r(i)$. For $m\ge m_0$, its restriction to $T_m$ (computed in $V[G_\theta]$) is a legal row. "Passing row" is absolute (§6.6), so it fails (2):
$\operatorname{dist}(ux_m+v',O_n)>(C'+1)2^{-m}$ for all $n$ in the bucket. As $|u(x-z-x_m)|\le C'2^{-\lceil qm\rceil-3}<(C'+1)2^{-m}$, $u(x-z)+v'\notin O_n$. Buckets $\ge m_0$ cover all $n\ge m_0$, so $u(x-z)+v'\notin B$, that is, $ux+v\notin B$ for $(u,v)=(u,v'-zu)\in Y$. This contradicts $r\le p$. $\square$

*What is not used.* No genericity of an arbitrary path. No preservation of $\dim_HY$ to the final model, which would be false: $Y\subseteq(\mathbb Z+Z(S^\theta))^2$ by §5.4(b). The old code is simply re-evaluated on new reals (L761–763).

---

## 8. Reflection and Theorem 11 (§7), checked by EPAD

The proof uses no measurability anywhere.
* **Reduction.** Fix rationals $t<d/2$ with $\dim E<t$, and a square in which $\dim Y^*>d$. Lemma 3 gives a code for $B\supseteq E$. Choose $f$: codes of exponent $d$ $\to$ points of $Y^*$ outside their limsup.
* **Lemma 12.** Under CH and the $\aleph_2$-c.c., there is a closure point $\theta$ with $\mathrm{cf}\,\theta=\omega_1$ at which the code and $f\restriction V[G_\theta]$ lie in $V[G_\theta]$. A real of $V[G_\theta]$ has a reading on a countable, hence bounded, support.
* **Dimension of $Y$.** If $\dim^{V[G_\theta]}Y<d$, Lemma 3 inside $V[G_\theta]$ gives a code $c$ covering $Y$. But $f(c)\in Y$ misses limsup$(c)$, and membership of a fixed point in a fixed code is arithmetic, hence absolute.
* **The prefix forces the hypotheses.** $p\restriction\theta$ forces them because any $G_\theta\ni p\restriction\theta$ extends to some $G\ni p$.
* **Conclusion.** Proposition 10 traps $X$ in a countable union of zero-dimensional sets, contradicting $\dim X>0$. Theorem 1 follows with Lemma 4.

*Sanity check.* For Borel or analytic $P$ and any $X$ of positive dimension, inequality (13) is already a ZFC theorem by Bourgain's projection theorem. Only $P$ needs to be Borel or analytic. The inequality is strict when $0<\dim_HP<2$. At $\dim_HP=2$ it can be an equality ($P=\mathbb R^2$ gives image dimension $1=\tfrac12\cdot2$), and at $\dim_HP=0$ it is trivial. So the model extends a true definable statement to all sets.

---

## 9. Gap list and suggested wording for a v2

| # | Place | Gap | Suggested fix |
|---|---|---|---|
| G1 | Thm 6, L283–293 | The statement gives membership; Prop. 10 needs the finite test form | Replace the conclusion by part 2 of Theorem 6\* (§6.0) |
| G2 | Lemma 7, L536–538 | "with stem extending $s$" | Replace by the definition of good trees (§2.2), including the bound at $s$ |
| G3 | §4.3, L395–396 | Freezing of the dependency lists is not stated | Add I2 (§6.3) |
| G4 | Prop. 10, L792–795 | Finiteness of $T_m$ and extension of rows are not stated | Add Lemma C (§6.6) |
| G5 | Lemma 8, L596–609 | Mixing at limits | Add the density claim of §3, step 6, or cite Goldstern, *Tools*, Fact 1.17 |
| N1 | §5 | The model's Cichoń values are not stated | Add §5.4 ($\mathfrak d=\operatorname{cov}(\mathcal M)=\aleph_1$, $\operatorname{non}(\mathcal N)=\aleph_2$) |
| N2 | Prop. 10 | Decide $C$ and enlarge the box after the shear | One sentence (§7, steps 1–2) |
| N3 | §4.3 | Sublists of length $\le K$ | $\le K-1$ suffices; harmless |

Version 2 of the paper implements G1 (Theorem 6\*) and G4 (Lemma C). It also fixes three wordings: the union of requirements at a level-$\ell$ move (L421–425), the strict cost and the advance choice of $\ell_0$ (L413–416), and $\omega$-sequences of ordinals (L719–720). G2, G3 and G5 are adequate as printed and are expanded here. Version 2.1 adds a sentence for G5 and implements N1 and N2, together with citations and remarks from a red-team pass (see [REVIEW-NOTES.md](REVIEW-NOTES.md)).

---

## 10. What Lean covers

| Piece | Lean | Not in Lean |
|---|---|---|
| Norm calculus, game alternatives at one history | `FiniteCore` | |
| Pure reading and fusion on **one** tree | `PureReading`, `Fusion` | forcing names, Lemma 8 |
| Batches, marking decay, restarts, stabilization, simultaneous avoidance | `Batch`, `Epoch`, `Restart`, `Arena` | derivation of the data from geometry |
| Finite certificates, freezing, uniform cutoff | `Persistence` | transfer between models |
| Dimension deductions **conditional on** `Trapping` and `PlanarEstimate` | `Dimension` | Ren–Wang; the forcing |

CI run [51807554755](https://github.com/Javilop/erdos-1154-hausdorff-dimension/actions/runs/51807554755) on commit `10270d1` succeeded: all 10 modules build, the 100 axiom reports match, and the fresh kernel replay passes. Version 2 changes no file in `formal/`. Not formalized: the iteration, genericity, $\aleph_2$-c.c., Proposition 10, Lemma 12 and independence.

---

## 11. Referee checklist

1. (4) and the facts in §1.2.
2. Lemma 7: Claims A and B (§2.2). Check that goodness includes the bound at $s$.
3. Lemma 8: one $\le_n$ step per protected coordinate. The tail claim of §3 at limits.
4. Fusion: the decreasing order (§4.3), the loss table (§4.4), and $3B_k/4-(k+1)(k+6)/2\ge B_k/2$.
5. The limit (§4.5): (5) uniformly, and (10) from round $r$ with $r\to\infty$.
6. Legal rows can be forced (§4.7). Lemma 9 (§4.8).
7. $\omega_1$ and $\omega^\omega$-bounding (§5.1). The $\aleph_2$-c.c. with root as initial segment (§5.2). $\mathfrak c=\aleph_2$ (§5.3).
8. Theorem 6\*: Lemma H and Lemma A (§6.2), invariants I1–I4 (§6.3), Proposition EB (§6.4), stabilization (§6.5), Lemma C (§6.6).
9. Proposition 10 (§7): freezing, then Theorem 6\* in $V[G_\theta]$, then absolute rows.
10. Uses of CH (§5.5).

---

## References for cross-checking

* J. Baumgartner, R. Laver, *Iterated perfect-set forcing*, Ann. Math. Logic 17 (1979) 271–288: fusion with $\le_{F,n}$ for CS iterations, and the $\aleph_2$-c.c. under CH.
* M. Goldstern, *Tools for your forcing construction*, Israel Math. Conf. Proc. 6 (1993) 305–360: Fact 1.17 (conditions at limits), Lemma 1.20 (no new reals at limits of uncountable cofinality), Cor. 3.19 (properness iteration), Cor. 6.6 ($\omega^\omega$-bounding preserved), 6.35 (definition of the Sacks property) and the remark after it (preservation of the Sacks property under CS iterations); the Introduction states the $\aleph_2$-c.c. under CH.
* S. Shelah, *Proper and Improper Forcing*, Springer (1998), Ch. III; S. Shelah, *Proper Forcing*, LNM 940 (1982).
* T. Jech, *Set Theory*, 3rd ed. (2003), Ch. 31, Thm 31.15.
* A. Rosłanowski, S. Shelah, *Norms on possibilities I*, Mem. AMS 141 (1999), no. 671: norm-based tree forcings.
* T. Bartoszyński, H. Judah, *Set Theory: On the Structure of the Real Line* (1995), Ch. 2 and Ch. 7.

The paper invokes none of these as black boxes. It proves the instances it needs, and these references are for cross-checking only.
