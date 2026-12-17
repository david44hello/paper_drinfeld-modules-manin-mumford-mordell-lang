# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DrinfeldMM.eq16_artin_schreier_space` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.eq1_degree_sync` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.eq3_exponent_identity` | 16 | `propext` |
| `DrinfeldMM.lemma_2_1_exponent_criterion` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.lemma_4_1_exponents_distinct` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.lemma_4_1_pair_span` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec1_1_denis_dense_torsion` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec1_1_denis_identity` | 4 | `Quot.sound`, `propext` |
| `DrinfeldMM.sec1_1_denis_not_stable` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec1_1_denis_stable` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec1_1_denis_torsion` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec2_dense_torsion_product` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec2_torsion_iff_finite_orbit` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec9_1_two_tuples` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrinfeldMM.sec9_1_uniformizer_exponents` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
