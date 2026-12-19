# Research ledger — PPZ extension (after Tate)
The classical chapters provide analytic continuation, functional equation,
discriminant normalization and the class number formula. They are not
claims of new research.

## Definition and first theorems to prove
- For r = r1+r2-1 and c = -h_K R_K/w_K, define g_K(z) = zeta_K(z)/(c z^r),
  with the removable value g_K(0)=1.
- Define F_K(z) = product_{k>=1} g_K(z^k); prove normal convergence in the
  unit disk and the exact zero multiplicity formula, including coincident roots.
- Define A_{K,n} = [z^n]F_K, B_{K,n} = [z^n]log F_K and
  C_{K,n} = [z^n]log g_K as Taylor germs at zero. Prove
  B_{K,n} = sum_{d|n} C_{K,d}, Möbius inversion, and the exponential recurrence.
- Prove a Hadamard-factorization formula for n*C_{K,n}, n>=2, incorporating
  r1, r2 and nontrivial zeros with multiplicities. Check absolute convergence
  and the sign of each gamma term. Handle n=1 separately.
- Investigate the zero radius of the logarithm, including exceptional real
  zeros. Do not assume positivity of C_{K,n} or zero-freeness of F_K.
- Derive coefficient asymptotics with explicit error estimates. Separate
  Q, totally real fields, and fields with complex embeddings.
- Revisit the prime-detection identity B_n-C_n=B_1 for K=Q under proved
  positivity, and determine which implications or analogues persist for K.
  Do not treat it as a polynomial-time test without bit complexity analysis.
- Reconstruct the earlier divisor-set metric and completions only after
  positivity and asymptotic hypotheses are checked; state conjectures separately.
- Investigate higher PPZ generations, Dirichlet-series transforms of the
  coefficient sequences, and possible equivalences with zero statements.
- Perform a literature review for novelty (Lambert series, divisor sums,
  canonical products, zeta zeros). No RH or GRH claim without proof.

## Computation
Rust for exact arithmetic and coefficient recurrences. PARI/GP as independent
oracle for field invariants and high-precision zeta evaluations. Use negative
tests and error bounds; numerical comparisons are not proofs.

## Chapter 7 checkpoint
- Established the Hadamard zero-sum formula for the normalized Dedekind
  logarithmic coefficients, with classical order-one input.
- Proved unconditional positivity and two-sided bounds for all rational
  logarithmic coefficients using the classical zero-free low-ordinate range.
- Proved first-generation primality detection and uniform separation via
  the second finite difference; no polynomial-time evaluation claim.
- Recovered ordered-factorization counts via convolution inverse and the
  multiset of exponents via the roots of the generation polynomial.
- Next: additive partitions and Ramanujan's generating-series identities.
  Keep Ramanujan's tau distinct from the divisor-counting function tau.

## Chapter 8 checkpoint
- Established the Euler exponent coordinates, integrality criterion and
  divisor convolution law for every generation.
- Proved positivity of the rational Euler exponents in generations j>=1,
  giving a weighted additive-partition interpretation.
- Derived the first-generation logarithmic growth law via a direct
  radial-limit and Tauberian argument, with comparison to p(n).
- Constructed the common two-parameter family containing PPZ, ordinary
  partitions and Ramanujan's tau coefficients. No PPZ modularity or
  congruence claim without separate hypotheses.
- Next: Ramanujan sums and arithmetic correlations.

## Chapter 9 checkpoint
- Derived absolutely convergent Ramanujan expansion of B_n with
  alpha_q = sum_{k>=1} C_{qk}/(qk), and inverted the coordinates.
- Proved mean-square expansion, exact shifted correlations and
  O_h((1+log N)^2/N) normalized correlation error by divisor counting.
- Identified the partition-growth constant as the arithmetic mean of B.
- Established progression means and non-decay of centered correlations
  along factorial shifts, with conditional number-field extension.
- No prime-pair result or polynomial-time prime algorithm claimed.
- Chapter 10 completes the research extension:
  ideal-indexed transform, Dedekind multiplier, ideal Möbius inversion,
  residue-degree recovery, rational-seed continuation and regularization.
- First ten chapters drafted. Remaining before publication: mathematical
  and bibliographic review, originality review, author approval, then
  publication when explicitly authorized.

## Chapter 11 checkpoint
- Executed Rust/PARI-GP experiments at 80 and 120 digits.
- 2048 exact ideal counts and 430 residue-degree entries matched.
- First three generations, prime defects and finite-support correlations matched.
- Four Rust unit tests passed; tampered oracle rejected.
