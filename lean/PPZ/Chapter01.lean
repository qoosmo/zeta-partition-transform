module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Int.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.RingTheory.Ideal.Int

/-!
# Chapter 1: Arithmetic of number fields

The statements below bridge the manuscript to the pinned Mathlib library.
In particular, its Dirichlet-series definition of Dedekind zeta is not a
meromorphic continuation. The one-sided class-number limit is stated as such.
-/

open NumberField NumberField.InfinitePlace Ideal Module
open scoped BigOperators Real Topology
open nonZeroDivisors
open Filter

@[expose] public section

namespace PPZ.Chapter01

variable (K : Type*) [Field K] [NumberField K]

/-- An order is a subring of the ring of integers of full integral rank. -/
def IsOrder (A : Subring (𝓞 K)) : Prop :=
  Module.finrank ℤ A = Module.finrank ℚ K

theorem maximalOrder_isOrder : IsOrder K (⊤ : Subring (𝓞 K)) := by
  unfold IsOrder
  rw [← RingOfIntegers.rank K]
  exact LinearEquiv.finrank_eq
    (Subring.topEquiv.toIntAlgEquiv.toLinearEquiv : (⊤ : Subring (𝓞 K)) ≃ₗ[ℤ] 𝓞 K)

theorem integers_free : Module.Free ℤ (𝓞 K) := inferInstance

theorem integers_rank : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K :=
  RingOfIntegers.rank K

theorem integers_dedekind : IsDedekindDomain (𝓞 K) := inferInstance

theorem signature :
    nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
  InfinitePlace.card_add_two_mul_card_eq_rank K

theorem discriminant_nonzero : discr K ≠ 0 :=
  discr_ne_zero K

theorem discriminant_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) : Algebra.discr ℤ b = discr K :=
  discr_eq_discr K b

theorem ideal_norm_card (I : Ideal (𝓞 K)) :
    I.absNorm = Nat.card ((𝓞 K) ⧸ I) :=
  Ideal.absNorm_eq_natCard I

theorem ideal_norm_mul (I J : Ideal (𝓞 K)) :
    (I * J).absNorm = I.absNorm * J.absNorm :=
  map_mul Ideal.absNorm I J

theorem ideal_norm_pow (I : Ideal (𝓞 K)) (n : ℕ) :
    (I ^ n).absNorm = I.absNorm ^ n :=
  map_pow Ideal.absNorm I n

theorem ideal_norm_zero_iff (I : Ideal (𝓞 K)) :
    I.absNorm = 0 ↔ I = ⊥ :=
  Ideal.absNorm_eq_zero_iff

theorem ideal_norm_one_iff (I : Ideal (𝓞 K)) :
    I.absNorm = 1 ↔ I = ⊤ :=
  Ideal.absNorm_eq_one_iff

theorem principal_ideal_norm (a : 𝓞 K) :
    (Ideal.span {a}).absNorm = (Algebra.norm ℤ a).natAbs :=
  Ideal.absNorm_span_singleton a

theorem bounded_norm_finite (B : ℕ) :
    {I : Ideal (𝓞 K) | I.absNorm ≤ B}.Finite :=
  Ring.HasFiniteQuotients.finite_absNorm_le B

theorem ramification_degree_sum (p : Ideal ℤ) [p.IsPrime]
    [Fintype (p.primesOver (𝓞 K))] :
    ∑ q : p.primesOver (𝓞 K), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ =
      Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank K]
  exact Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)

theorem class_group_finite : Finite (ClassGroup (𝓞 K)) := inferInstance

theorem class_number_positive : 0 < classNumber K := classNumber_pos K

theorem minkowski_bound (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ minkowskiNormBound K :=
  exists_ideal_in_class_of_norm_le C

theorem unit_rank :
    Module.finrank ℤ (Additive (𝓞 K)ˣ) = nrRealPlaces K + nrComplexPlaces K - 1 := by
  rw [NumberField.Units.finrank_eq, NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

theorem unit_decomposition (x : (𝓞 K)ˣ) :
    ∃! ze : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ),
      x = ze.1 * ∏ i, (NumberField.Units.fundSystem K i) ^ (ze.2 i) :=
  NumberField.Units.exist_unique_eq_mul_prod K x

theorem finite_place_support {x : K} (hx : x ≠ 0) :
    (fun w : FinitePlace K ↦ w x).HasFiniteMulSupport :=
  FinitePlace.hasFiniteMulSupport hx

theorem product_formula {x : K} (hx : x ≠ 0) :
    (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ w : FinitePlace K, w x = 1 :=
  NumberField.prod_abs_eq_one hx

/-- The coefficient of the Dedekind Dirichlet series. -/
noncomputable def idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

theorem ideal_count_one : idealCount K 1 = 1 := by
  let : Unique {I : Ideal (𝓞 K) // I.absNorm = 1} :=
    { default := ⟨⊤, Ideal.absNorm_top⟩
      uniq := fun I ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.property) }
  exact Nat.card_unique

theorem dedekind_dirichlet_series (s : ℂ) :
    dedekindZeta K s = LSeries (fun n ↦ (idealCount K n : ℂ)) s :=
  rfl

theorem class_number_constant_positive : 0 < dedekindZeta_residue K :=
  dedekindZeta_residue_pos K

theorem class_number_limit :
    Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s)
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) :=
  tendsto_sub_one_mul_dedekindZeta_nhdsGT K


theorem norm_embeddings (x : K) :
    algebraMap ℚ ℂ (Algebra.norm ℚ x) = ∏ σ : K →ₐ[ℚ] ℂ, σ x :=
  Algebra.norm_eq_prod_embeddings ℚ ℂ x

theorem trace_embeddings (x : K) :
    algebraMap ℚ ℂ (Algebra.trace ℚ K x) = ∑ σ : K →ₐ[ℚ] ℂ, σ x :=
  trace_eq_sum_embeddings ℂ

theorem integer_norm (x : 𝓞 K) :
    (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : K) :=
  Algebra.coe_norm_int x

theorem integer_trace (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : ℚ) = Algebra.trace ℚ K (x : K) :=
  Algebra.coe_trace_int x

theorem ideal_unique_factorization : UniqueFactorizationMonoid (Ideal (𝓞 K)) :=
  inferInstance

theorem ideal_factorization (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.maxPowDividing I = I :=
  Ideal.finprod_heightOneSpectrum_factorization hI

theorem fractional_ideal_group : Nonempty (GroupWithZero (FractionalIdeal (𝓞 K)⁰ K)) :=
  ⟨inferInstance⟩

theorem prime_residue_norm (p : Ideal ℤ) (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver p] :
    p.absNorm ^ q.inertiaDeg ℤ = q.absNorm :=
  Ideal.absNorm_pow_inertiaDeg p q

open scoped Classical in
theorem integer_lattice_covolume :
    ZLattice.covolume (mixedEmbedding.integerLattice K) =
      (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |discr K| :=
  mixedEmbedding.covolume_integerLattice K

theorem regulator_positive : 0 < NumberField.Units.regulator K :=
  NumberField.Units.regulator_pos K

theorem class_number_formula_constant :
    dedekindZeta_residue K =
      (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        NumberField.Units.regulator K * classNumber K) /
      (NumberField.Units.torsionOrder K * Real.sqrt |discr K|) :=
  dedekindZeta_residue_def K


/-! ## Second milestone: outstanding arithmetic and analytic convergence -/

theorem embeddings_card : Fintype.card (K →+* ℂ) = Module.finrank ℚ K :=
  NumberField.Embeddings.card K ℂ

omit [NumberField K] in
/-- Finite integral lattices that are subrings consist of integral elements. -/
theorem order_elements_integral (A : Subring K) [Module.Finite ℤ A] (a : A) :
    IsIntegral ℤ (a : K) :=
  map_isIntegral_int A.subtype (IsIntegral.of_finite (R := ℤ) a)

theorem integers_not_field : ¬ IsField (𝓞 K) := RingOfIntegers.not_isField K

theorem ideal_quotient_finite (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Finite ((𝓞 K) ⧸ I) :=
  (Ideal.absNorm_ne_zero_iff I).mp (Ideal.absNorm_eq_zero_iff.not.mpr hI)

theorem fractional_norm_mul (I J : FractionalIdeal (𝓞 K)⁰ K) :
    FractionalIdeal.absNorm (I * J) = FractionalIdeal.absNorm I * FractionalIdeal.absNorm J :=
  map_mul FractionalIdeal.absNorm I J

theorem fractional_norm_principal (x : K) :
    FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) =
      |Algebra.norm ℚ x| :=
  FractionalIdeal.absNorm_span_singleton (𝓞 K) x

theorem fractional_factorization (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (FractionalIdeal.count K v I) = I :=
  FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI

theorem different_norm :
    (differentIdeal ℤ (𝓞 K)).absNorm = (discr K).natAbs :=
  NumberField.absNorm_differentIdeal K (𝓞 K)

theorem discriminant_unramified (p : ℤ) (hp : Prime p) :
    ¬ p ∣ discr K ↔ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {p}) :=
  NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp

theorem rational_prime_residue_norm (p : ℕ) (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.absNorm = p ^ P.inertiaDeg ℤ :=
  (Ideal.pow_inertiaDeg p P).symm

theorem discriminant_trace_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → K) :
    Algebra.discr ℚ b = (Algebra.traceMatrix ℚ b).det :=
  Algebra.discr_def ℚ b

open scoped Classical in
theorem basis_discriminant_square :
    (discr K : ℂ) = (NumberField.basisMatrix K).det ^ 2 :=
  NumberField.discr_eq_basisMatrix_det_sq K

/-- For a full-rank integral lattice, the absolute change-of-basis
determinant is exactly its index in the ring of integers. -/
theorem lattice_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (N : Submodule ℤ (𝓞 K)) (bN : Basis ι ℤ N) :
    (b.det ((↑) ∘ bN)).natAbs = Nat.card ((𝓞 K) ⧸ N) :=
  Submodule.natAbs_det_basis_change b N bN

/-- Basis-independent form of the discriminant-index identity. The lattice
is given by a submodule and a basis indexed by the ambient basis. -/
theorem discriminant_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (N : Submodule ℤ (𝓞 K)) (bN : Basis ι ℤ N) :
    Algebra.discr ℤ (((↑) ∘ bN) : ι → 𝓞 K) =
      (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * discr K := by
  let v : ι → 𝓞 K := ((↑) ∘ bN)
  let P := b.toMatrix v
  have hv : Matrix.vecMul (⇑b) (P.map (algebraMap ℤ (𝓞 K))) = v := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P, Basis.toMatrix_apply,
      mul_comm (b _), ← Algebra.smul_def]
    exact b.sum_repr (v j)
  have hidx : P.det.natAbs = Nat.card ((𝓞 K) ⧸ N) := by
    simpa [P, Basis.det_apply, v] using lattice_index K b N bN
  have hsq : P.det ^ 2 = (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 := by
    apply Int.natAbs_eq_iff_sq_eq.mp
    simpa using hidx
  change Algebra.discr ℤ v = _
  rw [← hv, Algebra.discr_of_matrix_vecMul, hsq, discriminant_basis K b]

theorem minkowski_bound_formula :
    minkowskiNormBound K =
      (4 / Real.pi) ^ nrComplexPlaces K *
        ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K * Real.sqrt |discr K|) :=
  rfl

open scoped Classical in
theorem regulator_determinant (w' : InfinitePlace K)
    (e : {w // w ≠ w'} ≃ Fin (NumberField.Units.rank K)) :
    NumberField.Units.regulator K =
      |(Matrix.of fun i w : {w // w ≠ w'} ↦ (w.val.mult : ℝ) *
        Real.log (w.val (NumberField.Units.fundSystem K (e i) : K))).det| :=
  NumberField.Units.regulator_eq_det K w' e

theorem rational_signature : nrRealPlaces ℚ = 1 ∧ nrComplexPlaces ℚ = 0 :=
  ⟨nrRealPlaces_eq_one_of_finrank_eq_one (K := ℚ) (by simp),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (K := ℚ) (by simp)⟩

theorem rational_discriminant : discr ℚ = 1 := Rat.numberField_discr

theorem rational_class_number : classNumber ℚ = 1 := Rat.classNumber_eq

theorem rational_roots_of_unity : NumberField.Units.torsionOrder ℚ = 2 :=
  NumberField.Units.torsionOrder_eq_two_of_nrRealPlaces_pos (K := ℚ)
    (by rw [rational_signature.1]; decide)

/-- An independent analytic route: Mathlib's ideal-counting asymptotic. -/
theorem ideal_count_asymptotic :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, idealCount]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

open scoped Asymptotics in
theorem dedekind_absolute_convergence (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealCount K n : ℂ)) s := by
  have H : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    apply Asymptotics.isBigO_of_div_tendsto_nhds _ (dedekindZeta_residue K)
    · exact ideal_count_asymptotic K
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn h
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
      exact (hn' h).elim
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa [Real.rpow_one] using H

theorem dedekind_holomorphic :
    AnalyticOnNhd ℂ (dedekindZeta K) {s : ℂ | 1 < s.re} := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) (fun s hs ↦ dedekind_absolute_convergence K s hs)
  rw [show dedekindZeta K = LSeries (fun n ↦ (idealCount K n : ℂ)) by rfl]
  exact (LSeries_analyticOnNhd _).mono (fun s hs ↦ h.trans_lt (by exact_mod_cast hs))


theorem full_rank_lattice_finite_index (N : Submodule ℤ (𝓞 K))
    (h : Module.finrank ℤ N = Module.finrank ℚ K) :
    Finite ((𝓞 K) ⧸ N) := by
  apply Submodule.finiteQuotientOfFreeOfRankEq
  rw [RingOfIntegers.rank K]
  exact h

theorem codifferent_inverse :
    (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
  coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)

theorem codifferent_trace_condition (x : K) :
    x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) ↔
      ∀ a ∈ (1 : Submodule (𝓞 K) K),
        Algebra.trace ℚ K (x * a) ∈ (algebraMap ℤ ℚ).range := by
  simpa only [Algebra.traceForm_apply] using
    (Submodule.mem_traceDual (A := ℤ) (K := ℚ) (I := (1 : Submodule (𝓞 K) K)) (x := x))

theorem discriminant_ramification_indices (p : ℤ) (hp : Prime p) :
    ¬ p ∣ discr K ↔
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], P.LiesOver (Ideal.span {p}) →
        P.ramificationIdx ℤ = 1 :=
  (discriminant_unramified K p hp).trans
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one

theorem class_number_one_of_small_minkowski_bound (h : minkowskiNormBound K < 2) :
    classNumber K = 1 := by
  apply (classNumber_eq_one_iff (K := K)).mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hlt : (I.val.absNorm : ℝ) < 2 := hI.trans_lt h
  have hpos : 0 < I.val.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors I
  have heq : I.val.absNorm = 1 := by
    have hlt' : I.val.absNorm < 2 := by exact_mod_cast hlt
    omega
  rw [Ideal.absNorm_eq_one_iff.mp heq]
  exact inferInstance

open scoped Classical in
theorem regulator_rank_zero (h : NumberField.Units.rank K = 0) :
    NumberField.Units.regulator K = 1 := by
  let w := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let e := (NumberField.Units.equivFinRank K).symm
  have he : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [h]; infer_instance
  let : IsEmpty {v : InfinitePlace K // v ≠ w} := ⟨fun x ↦ he.false (e x)⟩
  rw [regulator_determinant K w e, Matrix.det_isEmpty, abs_one]

theorem rational_regulator : NumberField.Units.regulator ℚ = 1 := by
  apply regulator_rank_zero
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    rational_signature.1, rational_signature.2]


/-- Uniform convergence on every closed half-plane strictly inside Re(s) > 1. -/
theorem dedekind_uniform_convergence (σ : ℝ) (hσ : 1 < σ) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, LSeries.term (fun k ↦ (idealCount K k : ℂ)) s n)
      (dedekindZeta K) atTop {s : ℂ | σ ≤ s.re} := by
  have hS := dedekind_absolute_convergence K (σ : ℂ) (by simpa using hσ)
  apply tendstoUniformlyOn_tsum_nat hS.norm
  intro n s hs
  exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n

open scoped ComplexOrder in
theorem dedekind_positive_real (σ : ℝ) (hσ : 1 < σ) :
    0 < dedekindZeta K (σ : ℂ) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) (fun s hs ↦ dedekind_absolute_convergence K s hs)
  change 0 < LSeries (fun n ↦ (idealCount K n : ℂ)) (σ : ℂ)
  apply LSeries.positive (fun n ↦ by positivity)
  · simp [ideal_count_one]
  · exact h.trans_lt (by exact_mod_cast hσ)


/-! ## Third milestone: multiplicativity and rational-prime Euler factors -/

omit [NumberField K] in
/-- Coprime natural numbers generate comaximal principal ideals. -/
theorem coprime_integer_ideals (m n : ℕ) (h : m.Coprime n) :
    (Ideal.span {(m : 𝓞 K)}) ⊔ (Ideal.span {(n : 𝓞 K)}) = ⊤ :=
  (Ideal.sup_eq_top_iff_isCoprime _ _).mpr h.cast

/-- The canonical two factors of an ideal of norm mn for coprime m,n. -/
theorem ideal_coprime_split (I : Ideal (𝓞 K)) (m n : ℕ)
    (hc : m.Coprime n) (hI : I.absNorm = m * n) :
    (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) = I := by
  let M := Ideal.span {(m : 𝓞 K)}
  let N := Ideal.span {(n : 𝓞 K)}
  have hMN : M ⊔ N = ⊤ := coprime_integer_ideals K m n hc
  have hp : M * N ≤ I := by
    dsimp [M, N]
    rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hI]
    exact Ideal.span_singleton_absNorm_le I
  change (I ⊔ M) * (I ⊔ N) = I
  apply le_antisymm
  · rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left hp)
  · calc
      I = I * (M ⊔ N) := by rw [hMN, Ideal.mul_top]
      _ = I * M ⊔ I * N := Ideal.mul_sup _ _ _
      _ ≤ (I ⊔ M) * (I ⊔ N) :=
        sup_le (by rw [mul_comm]; exact mul_le_mul' le_sup_right le_sup_left)
          (mul_le_mul' le_sup_left le_sup_right)

/-- The norm of each canonical factor is the corresponding integer. -/
theorem ideal_coprime_split_norms (I : Ideal (𝓞 K)) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (hI : I.absNorm = m * n) :
    (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm = m ∧
      (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm = n := by
  let A := I ⊔ Ideal.span {(m : 𝓞 K)}
  let B := I ⊔ Ideal.span {(n : 𝓞 K)}
  have hab : A.absNorm * B.absNorm = m * n := by
    rw [← map_mul, show A * B = I from ideal_coprime_split K I m n hc hI, hI]
  have ha : A.absNorm ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hb : B.absNorm ∣ n ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have han : A.absNorm.Coprime n := (hc.pow_left _).coprime_dvd_left ha
  have hbm : B.absNorm.Coprime m := (hc.symm.pow_left _).coprime_dvd_left hb
  have ham : A.absNorm ∣ m := han.dvd_mul_right.mp (hab ▸ dvd_mul_right _ _)
  have hbn : B.absNorm ∣ n := hbm.dvd_mul_left.mp (hab ▸ dvd_mul_left _ _)
  have ha' := Nat.le_of_dvd hm ham
  have hb' := Nat.le_of_dvd hn hbn
  have he : A.absNorm = m := by
    by_contra hne
    have hlt : A.absNorm < m := lt_of_le_of_ne ha' hne
    have hh : A.absNorm * B.absNorm < m * n :=
      (Nat.mul_le_mul_left _ hb').trans_lt (Nat.mul_lt_mul_of_pos_right hlt hn)
    omega
  have hf : B.absNorm = n := by
    rw [he] at hab
    exact Nat.eq_of_mul_eq_mul_left hm hab
  exact ⟨he, hf⟩

/-- Multiplication and the canonical splitting are inverse on the norm fibers. -/
noncomputable def idealNormFiberEquiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) :
    {I : Ideal (𝓞 K) // I.absNorm = m} × {J : Ideal (𝓞 K) // J.absNorm = n} ≃
      {I : Ideal (𝓞 K) // I.absNorm = m * n} where
  toFun IJ := ⟨IJ.1.val * IJ.2.val, by rw [map_mul, IJ.1.property, IJ.2.property]⟩
  invFun I :=
    (⟨I.val ⊔ Ideal.span {(m : 𝓞 K)},
      (ideal_coprime_split_norms K I.val m n hm hn hc I.property).1⟩,
     ⟨I.val ⊔ Ideal.span {(n : 𝓞 K)},
      (ideal_coprime_split_norms K I.val m n hm hn hc I.property).2⟩)
  left_inv := by
    intro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩
    have hM : Ideal.span {(m : 𝓞 K)} ≤ I := hI ▸ Ideal.span_singleton_absNorm_le I
    have hN : Ideal.span {(n : 𝓞 K)} ≤ J := hJ ▸ Ideal.span_singleton_absNorm_le J
    have hc' := coprime_integer_ideals K m n hc
    have hMJ : Ideal.span {(m : 𝓞 K)} ⊔ J = ⊤ :=
      top_unique (hc' ▸ sup_le_sup_left hN _)
    have hNI : Ideal.span {(n : 𝓞 K)} ⊔ I = ⊤ :=
      top_unique (by rw [← hc', sup_comm]; exact sup_le_sup_left hM _)
    apply Prod.ext
    · apply Subtype.ext
      change I * J ⊔ Ideal.span {(m : 𝓞 K)} = I
      rw [mul_comm, Ideal.mul_sup_eq_of_coprime_left (by simpa [sup_comm] using hMJ),
        sup_eq_left.mpr hM]
    · apply Subtype.ext
      change I * J ⊔ Ideal.span {(n : 𝓞 K)} = J
      rw [Ideal.mul_sup_eq_of_coprime_left (by simpa [sup_comm] using hNI),
        sup_eq_left.mpr hN]
  right_inv I := Subtype.ext (ideal_coprime_split K I.val m n hc I.property)

theorem ideal_count_multiplicative (m n : ℕ) (hc : m.Coprime n) :
    idealCount K (m * n) = idealCount K m * idealCount K n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : n = 1 := by simpa using hc
    simp [this, ideal_count_one K]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : m = 1 := by simpa using hc
    simp [this, ideal_count_one K]
  simpa only [idealCount, Nat.card_prod] using
    (Nat.card_congr (idealNormFiberEquiv K m n hm hn hc)).symm

theorem ideal_count_zero : idealCount K 0 = 1 := by
  let : Unique {I : Ideal (𝓞 K) // I.absNorm = 0} :=
    { default := ⟨⊥, Ideal.absNorm_bot⟩
      uniq := fun I ↦ Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.property) }
  exact Nat.card_unique


/-- The Dirichlet summand, with the zero index suppressed, is multiplicative. -/
theorem dedekind_term_multiplicative (s : ℂ) {m n : ℕ} (hc : m.Coprime n) :
    LSeries.term (fun k ↦ (idealCount K k : ℂ)) s (m * n) =
      LSeries.term (fun k ↦ (idealCount K k : ℂ)) s m *
        LSeries.term (fun k ↦ (idealCount K k : ℂ)) s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, ideal_count_multiplicative K m n hc,
    Nat.cast_mul, Nat.cast_mul, Complex.natCast_mul_cpow, mul_div_mul_comm]

/-- Euler product grouped by rational primes, including convergence of the product. -/
theorem dedekind_euler_product_hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦ ∑' e : ℕ,
        LSeries.term (fun k ↦ (idealCount K k : ℂ)) s ((p : ℕ) ^ e))
      (dedekindZeta K s) := by
  apply EulerProduct.eulerProduct_hasProd
  · simp [ideal_count_one K]
  · exact fun hc ↦ dedekind_term_multiplicative K s hc
  · exact (dedekind_absolute_convergence K s hs).norm
  · simp

theorem dedekind_euler_product (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s =
      ∏' p : Nat.Primes, ∑' e : ℕ,
        (idealCount K ((p : ℕ) ^ e) : ℂ) / (((p : ℕ) ^ e : ℕ) : ℂ) ^ s := by
  rw [← (dedekind_euler_product_hasProd K s hs).tprod_eq]
  congr 1
  funext p
  congr 1
  funext e
  rw [LSeries.term_of_ne_zero (pow_ne_zero e p.property.ne_zero)]


/-- Every nonzero prime ideal has a uniquely underlying rational prime of
norm p^f; the rational prime is explicitly the norm of its contraction. -/
theorem prime_ideal_norm_prime_power (P : Ideal (𝓞 K)) [P.IsPrime] [NeZero P] :
    (P.under ℤ).absNorm.Prime ∧
      P.absNorm = (P.under ℤ).absNorm ^ P.inertiaDeg ℤ ∧
      0 < P.inertiaDeg ℤ := by
  exact ⟨Nat.absNorm_under_prime P, (Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P).symm,
    Ideal.inertiaDeg_pos P ℤ⟩

/-- The norm of a finite product of prime powers over a rational prime. -/
theorem local_exponent_norm {ι : Type*} [Fintype ι] (p : ℕ)
    (P : ι → Ideal (𝓞 K)) (e : ι → ℕ)
    (hP : ∀ i, (P i).absNorm = p ^ (P i).inertiaDeg ℤ) :
    (∏ i, P i ^ e i).absNorm = p ^ (∑ i, (P i).inertiaDeg ℤ * e i) := by
  rw [map_prod]
  simp_rw [map_pow, hP, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]

/-- The rational field has exactly one integral ideal of any positive norm.
The same fiber at zero consists of the zero ideal alone. -/
theorem rational_ideal_count (n : ℕ) : idealCount ℚ n = 1 := by
  let e := Rat.ringOfIntegersEquiv
  let f : Ideal (𝓞 ℚ) → Ideal ℤ := Ideal.map e.toRingHom
  have hnorm (I : Ideal (𝓞 ℚ)) : (f I).absNorm = I.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact (Nat.card_congr (Ideal.quotientEquiv I (f I) e rfl).toEquiv).symm
  have hunique (I J : Ideal (𝓞 ℚ)) (h : I.absNorm = J.absNorm) : I = J := by
    have heq : f I = f J := by
      rw [← Int.ideal_span_absNorm_eq_self (f I), ← Int.ideal_span_absNorm_eq_self (f J),
        hnorm I, hnorm J, h]
    exact (e.idealComapOrderIso.symm.injective heq)
  have hex : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank ℚ]
    simp
  let : Unique {I : Ideal (𝓞 ℚ) // I.absNorm = n} :=
    { default := ⟨Ideal.span {(n : 𝓞 ℚ)}, hex⟩
      uniq := fun I ↦ Subtype.ext (hunique I.val _ (I.property.trans hex.symm)) }
  exact Nat.card_unique

theorem rational_dedekind_eq_riemann (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekind_dirichlet_series, ← tsum_riemannZetaSummand hs]
  unfold LSeries
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (by intro h; subst s; norm_num at hs), rational_ideal_count]
  simp [riemannZetaSummandHom, Complex.cpow_neg, one_div]


/-- Every prime ideal factor of an ideal of norm p^k lies above p. -/
theorem prime_power_norm_factor_support (p k : ℕ) (hp : p.Prime)
    (I : Ideal (𝓞 K)) (hI : I.absNorm = p ^ k)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal ∣ I) : (v.asIdeal.under ℤ).absNorm = p := by
  let : v.asIdeal.IsPrime := v.isPrime
  let : NeZero v.asIdeal := ⟨v.ne_bot⟩
  obtain ⟨hq, hnorm, hf⟩ := prime_ideal_norm_prime_power K v.asIdeal
  have hdiv : v.asIdeal.absNorm ∣ p ^ k := hI ▸ map_dvd Ideal.absNorm hv
  rw [hnorm] at hdiv
  have hqdiv : (v.asIdeal.under ℤ).absNorm ∣ p ^ k :=
    (dvd_pow_self _ hf.ne').trans hdiv
  exact (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqdiv) |>.resolve_left hq.ne_one

/-- The prime factors in the integral factorization of an ideal of norm p^k
have contraction of norm p. -/
theorem prime_power_factorization_support (p k : ℕ) (hp : p.Prime)
    (I : Ideal (𝓞 K)) (hI : I.absNorm = p ^ k)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : v.maxPowDividing I ≠ 1) :
    (v.asIdeal.under ℤ).absNorm = p :=
  prime_power_norm_factor_support K p k hp I hI v
    (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (v.maxPowDividing_ne_one_iff.mp hv))


/-- Finiteness of the set of primes over p, directly from the finite
factorization of the nonzero ideal (p). -/
theorem finite_primes_over_norm (p : ℕ) (hp : p.Prime) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      (v.asIdeal.under ℤ).absNorm = p}.Finite := by
  classical
  let M : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hM : M ≠ 0 := by
    change Ideal.span {(p : 𝓞 K)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  apply Set.Finite.of_finite_image
    (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ v.asIdeal)
  · apply Set.Finite.subset (UniqueFactorizationMonoid.normalizedFactors M).toFinset.finite_toSet
    rintro _ ⟨v, hv, rfl⟩
    have hmem : (p : 𝓞 K) ∈ v.asIdeal := by
      have he := Ideal.absNorm_mem (v.asIdeal.under ℤ)
      rw [show (v.asIdeal.under ℤ).absNorm = p from hv] at he
      change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ v.asIdeal at he
      simpa using he
    have hdvd : v.asIdeal ∣ M := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    exact Multiset.mem_toFinset.mpr
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hM).mpr ⟨v.prime, hdvd⟩)
  · exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn


/-- The finite set of prime ideals over a rational prime. -/
def PrimeAbove (p : Nat.Primes) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
    (v.asIdeal.under ℤ).absNorm = (p : ℕ)}

noncomputable instance (p : Nat.Primes) : Fintype (PrimeAbove K p) :=
  (finite_primes_over_norm K p p.property).fintype

noncomputable def localIdeal (p : Nat.Primes) (e : PrimeAbove K p → ℕ) :
    Ideal (𝓞 K) := ∏ v, v.val.asIdeal ^ e v

theorem local_ideal_norm (p : Nat.Primes) (e : PrimeAbove K p → ℕ) :
    (localIdeal K p e).absNorm =
      (p : ℕ) ^ (∑ v, v.val.asIdeal.inertiaDeg ℤ * e v) := by
  apply local_exponent_norm
  intro v
  let : v.val.asIdeal.IsPrime := v.val.isPrime
  let : NeZero v.val.asIdeal := ⟨v.val.ne_bot⟩
  exact (prime_ideal_norm_prime_power K v.val.asIdeal).2.1.trans
    (congrArg (fun n ↦ n ^ v.val.asIdeal.inertiaDeg ℤ) v.property)

theorem local_ideal_injective (p : Nat.Primes) :
    Function.Injective (localIdeal K p) := by
  classical
  intro e f h
  funext v
  have hc (g : PrimeAbove K p → ℕ) :
      FractionalIdeal.count K v.val
        (localIdeal K p g : FractionalIdeal (𝓞 K)⁰ K) = (g v : ℤ) := by
    unfold localIdeal
    change FractionalIdeal.count K v.val ((FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) (∏ w, w.val.asIdeal ^ g w)) = _
    rw [map_prod]
    simp_rw [show ∀ w : PrimeAbove K p,
      (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) (w.val.asIdeal ^ g w) =
        (w.val.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ g w from
        fun w ↦ FractionalIdeal.coeIdeal_pow _ _ _ _]
    rw [FractionalIdeal.count_prod]
    · simp_rw [FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
      simp [← Subtype.ext_iff, mul_ite]
    · intro w _
      exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.val.ne_bot)
  exact_mod_cast ((hc e).symm.trans ((congrArg
    (fun I : Ideal (𝓞 K) ↦ FractionalIdeal.count K v.val
      (I : FractionalIdeal (𝓞 K)⁰ K)) h).trans (hc f)))

/-- The prime factorization of an ideal of prime-power norm can be restricted
to primes above that rational prime. -/
theorem local_ideal_surjective_on_norm (p : Nat.Primes) (k : ℕ)
    (I : Ideal (𝓞 K)) (hI : I.absNorm = (p : ℕ) ^ k) :
    ∃ e : PrimeAbove K p → ℕ, localIdeal K p e = I := by
  classical
  have hn : I ≠ 0 := by
    intro h
    rw [h, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
    exact (pow_ne_zero k p.property.ne_zero) hI.symm
  let e : PrimeAbove K p → ℕ := fun v ↦
    Multiset.count v.val.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)
  refine ⟨e, ?_⟩
  unfold localIdeal
  simp_rw [e, ← IsDedekindDomain.HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count]
  rw [← finprod_eq_prod_of_fintype]
  let S := {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
    (v.asIdeal.under ℤ).absNorm = (p : ℕ)}
  have hs : Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
    v.maxPowDividing I) ⊆ S :=
    fun v hv ↦ prime_power_factorization_support K p k p.property I hI v hv
  calc
    _ = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.maxPowDividing I := by
      change (∏ᶠ v : S, v.val.maxPowDividing I) = _
      refine (finprod_set_coe_eq_finprod_mem (f := fun v ↦ v.maxPowDividing I) S).trans ?_
      refine (finprod_mem_inter_mulSupport_eq (fun v ↦ v.maxPowDividing I) S Set.univ
        (by rw [Set.inter_eq_right.mpr hs, Set.univ_inter])).trans (finprod_mem_univ (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ v.maxPowDividing I))
    _ = I := Ideal.finprod_heightOneSpectrum_factorization hn

/-- The prime-power coefficient is the number of nonnegative exponent tuples
of weighted degree k, with residue degrees as weights. -/
theorem ideal_count_prime_power (p : Nat.Primes) (k : ℕ) :
    idealCount K ((p : ℕ) ^ k) =
      Nat.card {e : PrimeAbove K p → ℕ //
        ∑ v, v.val.asIdeal.inertiaDeg ℤ * e v = k} := by
  let f : {e : PrimeAbove K p → ℕ // ∑ v, v.val.asIdeal.inertiaDeg ℤ * e v = k} →
      {I : Ideal (𝓞 K) // I.absNorm = (p : ℕ) ^ k} :=
    fun e ↦ ⟨localIdeal K p e.val, (local_ideal_norm K p e.val).trans
      (congrArg (fun n : ℕ ↦ (p : ℕ) ^ n) e.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e g h
      exact Subtype.ext (local_ideal_injective K p (congrArg Subtype.val h))
    · intro I
      obtain ⟨e, he⟩ := local_ideal_surjective_on_norm K p k I.val I.property
      have hpw : (p : ℕ) ^ (∑ v, v.val.asIdeal.inertiaDeg ℤ * e v) = (p : ℕ) ^ k :=
        (local_ideal_norm K p e).symm.trans (he ▸ I.property)
      have hwt := Nat.pow_right_injective p.property.two_le hpw
      exact ⟨⟨e, hwt⟩, Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end PPZ.Chapter01
