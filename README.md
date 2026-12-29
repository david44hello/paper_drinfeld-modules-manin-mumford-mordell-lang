# Demangos's (2016) Manin–Mumford Conjecture Proven for Products of Equal-Rank Drinfeld Modules

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SGJFJ.RZGAJ  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25766758  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25319871  
**Hexagon Math:** https://hexagonmath.org/2612.03344

## Abstract

Let G be a finite product of Drinfeld modules of generic characteristic. We classify the Zariski closures of torsion points on every subvariety of G, and we prove the finite-rank Mordell–Lang theorem for every closed curve and every translate of a closed algebraic subgroup. We impose no restriction on the endomorphism rings, modular transcendence degrees, or ranks of the modules or of the finite-rank point group. When all factors have equal rank, every irreducible component is a translate of a connected algebraic submodule by a torsion point or a point of the group. This proves Demangos's Manin–Mumford conjecture for all equal-rank products and settles the curve case of Denis's Mordell–Lang conjecture. When the ranks differ, the naive product action fails. Instead, we iterate a single parameter on each factor to match all Frobenius degrees, and we obtain one synchronized endomorphism whose connected stable subgroups and their translates classify the Zariski closures. Our proof combines a joint finite-place homothety theorem with the Weil action at infinity on height-scaled point sequences, Artin–Schreier covers, and Samuel's theorem.

## Contents

- `paper/drinfeld_modules_manin_mumford_mordell_lang_v5.pdf`: the paper (v5, 26 pages).
- `paper/drinfeld_modules_manin_mumford_mordell_lang_v5.tex`: its LaTeX source.
- `paper/figures/fig1_manin_mumford_landscape.pdf, paper/figures/fig2_denis_synchronization.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 02:32:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 16:50:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 19:36:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
