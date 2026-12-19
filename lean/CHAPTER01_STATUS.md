# Chapter 1 — verification ledger

Source: [Arithmetic foundations of number fields](../manuscript/en/chapters/chapter01.tex).
This milestone consists of 37 Lean theorems, checked against Mathlib
commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, Lean 4.37.0.

| Manuscript section | Verified declarations / scope | Remaining obligations |
|---|---|---|
| 1.1 Number fields, embeddings, integers | `integers_free`, `integers_rank`, `signature`, `norm_embeddings`, `trace_embeddings`, `integer_norm`, `integer_trace`, `maximalOrder_isOrder` | Tensor-product identification, explicit lattice equivalence, number of embeddings separately, order containment/integrality and finite index. The order predicate in this milestone is restricted to subrings of the integers. |
| 1.2 Discriminants | `discriminant_nonzero`, `discriminant_basis`, `integer_lattice_covolume` | Trace matrix determinant and basis change, index-squared formula for arbitrary orders. |
| 1.3 Ideals, norms, factorization | `integers_dedekind`, `ideal_unique_factorization`, `ideal_factorization`, `fractional_ideal_group`, `ideal_norm_card`, `ideal_norm_mul`, `ideal_norm_pow`, `ideal_norm_zero_iff`, `ideal_norm_one_iff`, `principal_ideal_norm`, `prime_residue_norm` | Not-a-field statement, finite quotient explicitly, fractional ideal norm and integer-exponent formula, different/codifferent and discriminant identity. |
| 1.4 Decomposition | `ramification_degree_sum`, `prime_residue_norm` | Sum stated with a Fintype instance; discharge for nonzero rational primes, integer prime norm specialization, prime ideal decomposition, discriminant criterion, Galois specialization, quadratic ring/discriminant and splitting formulas. |
| 1.5 Classes and units | `bounded_norm_finite`, `class_group_finite`, `class_number_positive`, `minkowski_bound`, `unit_rank`, `unit_decomposition`, `regulator_positive` | Explicit Minkowski constant expansion, Q(i) calculation, unit group isomorphism in manuscript form, regulator determinant and normalization. |
| 1.6 Euler factors | `ideal_count_one`, `dedekind_dirichlet_series` | Convergence, holomorphy, nonvanishing, Euler product, prime-power coefficient counts, multiplicativity, rational/quadratic specializations and logarithmic derivative. |
| 1.7 Worked examples | No general-field examples yet verified | All field invariants, units, regulators, splitting and ideal-count tables. |
| 1.8 Places | `finite_place_support`, `product_formula` | Classification of places and equivalence of normalizations with manuscript notation. |
| 1.9 Analytic transition | `class_number_constant_positive`, `class_number_formula_constant`, `class_number_limit` | Meromorphic continuation, simple pole, complex residue, functional equation, formula at zero, subsequent PPZ constructions. |

## Audit finding

The pinned Mathlib definition of `NumberField.dedekindZeta` is a Dirichlet
series and is assigned a junk value outside its convergence half-plane.
Its analytic class number theorem proves a real right-sided limit at 1.
This does **not** by itself prove a meromorphic continuation, the complex
residue, or the functional equation. These are separately tracked.
No contradiction in the manuscript has been established by the verified
subset. Unchecked statements are not certified.

For future chapters, definitions, statement equivalence, assumptions and
missing results should remain visible in the ledger. Any discrepancy
found should be recorded before modifying the manuscript.
