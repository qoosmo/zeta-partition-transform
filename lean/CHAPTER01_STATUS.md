# Chapter 1 — verification ledger

Source: [Arithmetic foundations of number fields](../manuscript/en/chapters/chapter01.tex).
The second milestone consists of 69 Lean theorems (37 from milestone 1,
32 added in milestone 2), checked against Mathlib commit
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, Lean 4.37.0.
The audit in `PPZ/Audit.lean` checks each of these declarations individually.
These are declaration counts, not a percentage of the manuscript.

| Manuscript section | Verified scope (additional declarations in milestone 2) | Remaining obligations |
|---|---|---|
| 1.1 Number fields, embeddings, integers | Integral basis, signature, norm and trace, maximal integral order; `embeddings_card`, `order_elements_integral`, `full_rank_lattice_finite_index`. | Tensor-product identification, explicit lattice equivalence; bridge the full-rank subring predicate in the field to a subring of the integers. |
| 1.2 Discriminants | Nonvanishing, basis independence, covolume; `discriminant_trace_matrix`, `basis_discriminant_square`, `lattice_index`, `discriminant_index`. The last theorem treats the underlying full-rank integral lattice, so applies to an order once its basis is supplied. | General rational-basis change identity in manuscript notation (the integral lattice case is proved); explicit trace-dual lattice argument. |
| 1.3 Ideals, norms, factorization | Dedekind domain, integral ideal factorization and norms; `integers_not_field`, `ideal_quotient_finite`, `fractional_norm_mul`, `fractional_norm_principal`, `fractional_factorization`, `different_norm`, `codifferent_inverse`, `codifferent_trace_condition`. | Explicit uniqueness/finite support for fractional exponent representation in manuscript notation; identification of codifferent elements with field elements paired against the actual embedded integer ring (formal statement uses the unit submodule). |
| 1.4 Decomposition | Degree sum with Fintype parameter, prime residue norm; `rational_prime_residue_norm`, `discriminant_unramified`, `discriminant_ramification_indices`. | Discharge degree-sum Fintype parameter for rational primes, explicit prime ideal decomposition/Galois specialization, quadratic integers/discriminant and splitting formulas. |
| 1.5 Classes and units | Class group finite, Minkowski, unique unit expression, regulator positivity; `minkowski_bound_formula`, `class_number_one_of_small_minkowski_bound`, `regulator_determinant`, `regulator_rank_zero`. | Explicit unit group isomorphism and Euclidean hyperplane normalization, worked quadratic class numbers. |
| 1.6 Euler factors | Ideal count at 1, Dirichlet-series definition; `ideal_count_asymptotic`, `dedekind_absolute_convergence`, `dedekind_uniform_convergence`, `dedekind_holomorphic`, `dedekind_positive_real`. | Euler product and complex nonvanishing, prime-power coefficient counts, multiplicativity, rational/quadratic zeta specializations, logarithmic derivative. |
| 1.7 Worked examples | `rational_signature`, `rational_discriminant`, `rational_class_number`, `rational_roots_of_unity`, `rational_regulator`. | All ideal-count tables and quadratic field invariants, units, regulators and splitting. |
| 1.8 Places | Finite support and global product formula. | Classification of places and equivalence of normalizations with manuscript notation. |
| 1.9 Analytic transition | Positive class-number constant, exact formula for it, real right-sided class-number limit. | Meromorphic continuation, simple pole, complex residue, functional equation, formula at zero, PPZ constructions. |

## Proof strategy / manuscript comparison

The discriminant-index proof is divided into the determinant-index identity
and the discriminant basis-change identity, then combined. No hypothesis
or conclusion of the manuscript's integral-lattice formula was weakened.
The formal statement takes a basis for the lattice with the same index
type as the ambient basis and uses the cardinality of the additive quotient.

The convergence and holomorphy proof uses a different route from the
classical Euler-product proof in the manuscript: the established asymptotic
for the ideal-counting function in Mathlib gives an order-n bound for
partial coefficient sums; the L-series convergence theorem then applies.
The Weierstrass M-test proves uniform convergence on every closed half-plane
Re(s) >= sigma > 1. This approach does not prove the Euler product itself.
Positivity is proved on the real interval (1, infinity), not nonvanishing
throughout the complex half-plane.

The manuscript remains unchanged in this milestone: no mathematical
contradiction requiring a revision has been established. Statements are
split only when needed to isolate the proof obligations.

## Audit finding

The pinned Mathlib definition of `NumberField.dedekindZeta` is a Dirichlet
series and assigns a junk value outside its convergence half-plane.
Its analytic class number theorem proves a real right-sided limit at 1.
This does **not** by itself establish meromorphic continuation, the complex
residue, or the functional equation. These obligations remain tracked.
Unchecked statements are not certified.
