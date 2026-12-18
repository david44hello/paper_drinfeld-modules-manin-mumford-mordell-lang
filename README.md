# Demangos's (2016) Manin–Mumford Conjecture Proved for Products of Equal-Rank Drinfeld Modules

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (First version: December 17, 2026; This version: December 18, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319871](https://doi.org/10.5281/zenodo.25319871)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v2/lean

This repository contains the frozen manuscript (`v2`, with `v1` preserved alongside), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Demangos's (2016) Manin–Mumford Conjecture Proved for Products of Equal-Rank Drinfeld Modules*.

## Summary

We classify the Zariski closures of torsion points on all subvarieties of arbitrary products of Drinfeld modules of generic characteristic, and prove the finite-rank Mordell–Lang theorem for every curve and every translate of an algebraic subgroup in these products, with no restriction on endomorphism rings, modular transcendence degrees, or ranks. For equal-rank products the components are translates of connected algebraic submodules, establishing Demangos's (2016) Manin–Mumford conjecture and the curve case of the Denis–Mordell–Lang conjecture. For unequal ranks, equalizing the Frobenius degrees of a common nonconstant parameter `t` yields the exact governing endomorphism whose stable connected algebraic subgroups classify both torsion closures and curve intersections.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/drinfeld_modules_manin_mumford_mordell_lang_v2.pdf` | Frozen `v2` manuscript PDF (19 pages) |
| `paper/drinfeld_modules_manin_mumford_mordell_lang_v1.pdf` | Frozen `v1` manuscript PDF (18 pages, archived) |
| `paper/drinfeld_modules_manin_mumford_mordell_lang.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`DrinfeldMM`, `15` unconditional `PROVED` declarations across `14` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`15` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A and B kept in paper):** Selected algebraic and combinatorial steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the explicit unequal-rank example of Section 1.1 (`τR = P²τ`, dense torsion on `x = y²`, and non-stability for `(P, R)`), the degree equalization of (1) and the exponent identity in (3), the characterization of torsion by finite orbits over `𝔽_p[t]` in Section 2, and steps of the proofs of Lemmas 2.1 and 4.1 and of (16) in Section 9.1. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
