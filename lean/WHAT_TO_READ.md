# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), selected algebraic statements of the paper: the unequal-rank example of Denis in §1.1; the degree equalization of the operator (1); the characterization of torsion by finite orbits and the density of torsion in the whole group in §2; the exponent condition in the proof of Lemma 2.1; the exponent identity in (3); two steps of the proof of Lemma 4.1; and the Artin–Schreier space (16), the counting of pairs and the choice of exponents in §9.1. Theorems A and B themselves are not formalized: Mathlib has no Drinfeld modules, and their proofs also need Zariski closures of subvarieties of a vector group, adelic Galois images, the Weil action at infinity and heights on function fields, which this folder does not construct. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The statements are in [DrinfeldMM/Paper/Statements.lean](DrinfeldMM/Paper/Statements.lean) and the shared definitions in [DrinfeldMM/Defs.lean](DrinfeldMM/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `AddPolyModule p Ω` is an 𝔽_p[t]-module structure on a field Ω (an 𝔽_p-algebra) in which t acts by an additive polynomial of degree at least two. A Drinfeld module, with its scalars restricted to A₀ = 𝔽_p[t] as in §1.2, is such a structure. The action of a ∈ 𝔽_p[t] is `act a`.
- `IsTorsion φ x`: one nonzero a ∈ 𝔽_p[t] annihilates every coordinate of x ∈ Ω^g.
- `syncOp φ c`: the operator (φ_{i, t^{c_i}})_i on Ω^g. Equation (1) takes c_i = D / d_i.
- `denisP t` and `denisR s t`: the maps x ↦ t x + x² and y ↦ t y + (s + t) y² + y⁴, that is P = t + τ and R = t + (√t + t)τ + τ² of §1.1 with τ the squaring map and s = √t. `denisPModule` and `denisRModule` are the corresponding 𝔽₂[t]-module structures, and `denisCurve` is the curve x = y².

## Proved

- `sec1_1_denis_identity` (§1.1): τR = t²τ + (t + t²)τ² + τ³ = P²τ, as an identity of maps in every commutative ring of characteristic two with s² = t.
- `sec1_1_denis_torsion` (§1.1): if y is R-torsion, then (y², y) is (P, R)-torsion.
- `sec1_1_denis_stable` (§1.1): over an algebraically closed field of characteristic two with s² = t, the operator (P², R) maps the curve x = y² onto itself. This is the operator (1) for (P, R): the degrees in Frobenius are d = (1, 2), so D = 2 and c = (2, 1).
- `sec1_1_denis_dense_torsion` (§1.1): over an algebraically closed field of characteristic two with s² = t and t ≠ 0, every polynomial in two variables that vanishes at the (P, R)-torsion points of the curve x = y² vanishes on the whole curve. So these torsion points are Zariski dense in the curve.
- `sec1_1_denis_not_stable` (§1.1): over every infinite field of characteristic two, the image of the curve x = y² under (P, R) is not contained in the curve.
- `eq1_degree_sync` (equation (1), §1.2): if t acts in the i-th factor by a polynomial of degree p^{d_i} with d_i > 0, D = lcm d_i and c_i = D / d_i, then t^{c_i} acts by a polynomial of degree p^D.
- `lemma_2_1_exponent_criterion` (proof of Lemma 2.1): for nonconstant f ∈ 𝔽_p[t] and n > 0, f^{n c_i} = f^{n c_j p^a} holds exactly when c_i = c_j p^a.
- `sec2_torsion_iff_finite_orbit` (§2): a point of Ω^g is torsion exactly when its orbit under (φ_{i, t^{c_i}})_i is finite, for every tuple of positive exponents c_i.
- `sec2_dense_torsion_product` (§2): stable connected subgroups have dense torsion, here for the whole group G = Ω^g: over an algebraically closed field, every polynomial in g variables that vanishes at all torsion points of Ω^g is zero.
- `eq3_exponent_identity` (equation (3)): from [E : F] = [E : E_i] e_i, d_i = e_i m_i, D = d_i c_i and D | b e, it follows that b [E : E_i] = (b e / D) c_i m_i.
- `lemma_4_1_pair_span` (proof of Lemma 4.1): for a finite field k with |k| > 5, the pairs (u − 1, u⁻¹ − 1), u ∈ k^×, span k² additively.
- `lemma_4_1_exponents_distinct` (proof of Lemma 4.1): for a prime power p^h > 5, the residues ±p^j (0 ≤ j < h) modulo p^h − 1 are pairwise distinct.
- `eq16_artin_schreier_space` (§9.1, equation (16)): for a separable additive polynomial L of degree p^n over an algebraically closed field of characteristic p, there is an 𝔽_p-space V of scalars of dimension n such that each a ∈ V has an additive polynomial R with R(x)^p − R(x) = a L(x) for all x. In §9.1, L = φ_{i,t^k} and n = k d_i.
- `sec9_1_two_tuples` (§9.1): if W_j are finitely many 𝔽_p-subspaces of a finite 𝔽_p-space V with (p² − 1) Σ_j |W_j| < |V|, there are two vectors all of whose nonzero 𝔽_p-linear combinations avoid every W_j.
- `sec9_1_uniformizer_exponents` (§9.1): for m prime to p there are integers a, b with p a − m b = 1 and 1 ≤ b < p.

## Not formalized

Theorems A and B; the formal-group argument of Lemma 2.1; Lemma 2.2; the Frobenius determinants of §3; Lemma 4.1 apart from the two steps above, Lemma 4.2 and Theorem 4.3; Corollary 5.1 and Proposition 5.2; the Weil action at infinity of §6 and Theorem 6.1; the heights and sequences of §7, Lemma 7.1 and Corollary 7.2; Proposition 8.1 and the proof of Theorem B for subgroup translates; the covering construction of §9.1 apart from the steps above; and Samuel's theorem in §9.2. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- §1.1 states that (y², y) is torsion because the P²-orbit of y² is finite. The Lean proof uses (R_a y)² = P_{a(t²)}(y²) for every a ∈ 𝔽₂[t], which follows from τR = P²τ, and takes the annihilator a · a(t²).
- §2 and the torsion statements are stated over A₀ = 𝔽_p[t], to which §1.2 reduces; the passage from A to A₀ is not formalized.
- In the proof of Lemma 4.1, the span of the pairs (u − 1, u⁻¹ − 1) is proved with two pairs of units of sum one, in place of the trace functional and Artin's independence of characters.
- In §2, the density of torsion is proved for the whole group G only; proper stable subgroups are not formalized.
- In §2, that a torsion point has a finite orbit is proved by reducing each action modulo a common annihilator to a polynomial remainder over the finite field 𝔽_p, in place of the finiteness of a fixed division kernel.
- In §9.1, the two tuples are chosen one after the other: the first avoids the bad subspaces, and the second avoids their translates by every multiple of the first. This replaces the count of all pairs.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `DrinfeldMM/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

The release was built from an empty project directory with `scripts/check.sh` on Lean 4.35.0 and the pinned Mathlib, which reproduced the three final lines of [README.md](README.md), and `#print axioms` reported no axioms other than `propext`, `Classical.choice` and `Quot.sound` for each of the 15 theorems. The full export of the library (157 declarations with their dependencies) was re-checked by seven kernel runs, and all seven checker runs passed: Lean 4.35.0's own kernel in default and paranoid modes, lean4lean, con-leche and con-ron (both in verified mode), and NanoDa (the bundled copy and the standalone NanoDa 0.4.32, which are two runs of one implementation). `lake comparator` passed in standard and `--paranoid` modes with the shipped `comparator.json`, using NanoDa 0.4.32.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
