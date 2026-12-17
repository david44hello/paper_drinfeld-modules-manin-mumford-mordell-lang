# Lean proofs: the unequal-rank example and algebraic steps of Manin–Mumford and the curve case of Mordell–Lang for arbitrary products of Drinfeld modules

This folder proves in Lean 4, with Lean's mathematical library, selected algebraic statements of the paper: the unequal-rank example of Denis in §1.1 (the identity τR = P²τ, the passage from an R-torsion point y to the torsion point (y², y), the stability of the curve x = y² for (P², R) with dense torsion, and its non-stability for (P, R)); the degree equalization of the operator (1); the characterization of torsion by finite orbits and the density of torsion in the whole group in §2; the exponent identity in (3); and steps of the proofs of Lemma 2.1, Lemma 4.1 and §9.1, including the Artin–Schreier space (16). Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 15 distinct declarations across 15 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
