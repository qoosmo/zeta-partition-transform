module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.RamificationInertia.Basic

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

end PPZ.Chapter01
