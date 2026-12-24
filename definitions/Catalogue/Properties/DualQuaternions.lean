import Catalogue.DualQuaternions
import Catalogue.Properties.Quaternions
import Catalogue.Properties.DualNumbers

/-! The properties of the dual quaternions `ℍ[D]` that the record O000312 asserts, where
`D = R[ε]/(ε^2)` are the dual numbers over `R`.

* The dual quaternions are a ring, so they are unital, associative, and alternative over every
  commutative ring (`isUnital`, `isAssociative`, `isAlternative`).
* Since `R → D` is injective, `2 ≠ 0` in `R` gives `2 ≠ 0` in `D`, so the dual quaternions, the
  quaternions over `D`, are not commutative when `2 ≠ 0` (`not_isCommutative`) and commutative
  when `2 = 0` (`isCommutative_of_two_eq_zero`).
* The central element `ε` is nonzero with `εε = 0` (`epsilon_mul_self`), so the dual quaternions
  are not a division algebra over any commutative ring (`not_isDivisionAlgebra`), and over a field
  `ε` lies in the Jacobson radical, since `1 + yε` has the inverse `1 - yε`, so they are not
  semisimple (`not_isSemisimple`).
* Over a formally real field `F`, such as the real numbers, a dual quaternion `σ` with
  `σσ̄ = N(σ) ∈ D` is a unit when the constant coefficient of `N(σ)` is nonzero
  (`isUnit_of_normSq`), and this coefficient is a sum of four squares in `F` that cannot vanish for
  both `σ` and `1 - σ`, so the dual quaternions are local (`isLocal`). -/

namespace Catalogue

open OpenTanuki Properties Quaternion Polynomial

namespace DualQuaternions

/-- The polynomial `X ^ 2` has degree at most `2`. -/
private theorem hdeg (R : Type*) [CommRing R] : (X ^ 2 : R[X]).degree ≤ 2 := by compute_degree!

/-- The polynomial `X ^ 2` has coefficient `1` at `X^2`. -/
private theorem hcoeff (R : Type*) [CommRing R] : (X ^ 2 : R[X]).coeff 2 = 1 := by simp

/-- The dual quaternions are unital, with identity `1`, over every commutative ring. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (DualQuaternions R) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- The dual quaternions are associative over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : Properties.IsAssociative (DualQuaternions R) :=
  isAssociative_iff.2 mul_assoc

/-- The dual quaternions are alternative over every commutative ring. -/
theorem isAlternative (R : Type*) [CommRing R] : Properties.IsAlternative (DualQuaternions R) :=
  (isAssociative R).isAlternative

/-- The dual quaternions are not commutative over a commutative ring in which `2 ≠ 0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬Properties.IsCommutative (DualQuaternions R) := by
  refine Quaternions.not_isCommutative fun h => h2 ?_
  rw [← map_ofNat (AdjoinRoot.of (X ^ 2 : R[X])) 2] at h
  exact AdjoinRootTwo.of_injective (hdeg R) (hcoeff R) (h.trans (map_zero _).symm)

/-- The dual quaternions are commutative over a commutative ring in which `2 = 0`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    Properties.IsCommutative (DualQuaternions R) :=
  Quaternions.isCommutative_of_two_eq_zero (by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 : R[X])) 2, h2, map_zero])

/-- The dual quaternion `ε`, the dual number `ε` as a scalar quaternion. -/
noncomputable def epsilon (R : Type*) [CommRing R] : DualQuaternions R :=
  ((AdjoinRoot.root (X ^ 2 : R[X]) : DualNumbers R) : ℍ[DualNumbers R])

/-- The dual quaternion `ε` satisfies `εε = 0`. -/
theorem epsilon_mul_self (R : Type*) [CommRing R] : epsilon R * epsilon R = 0 := by
  rw [epsilon, ← Quaternion.coe_mul, DualNumbers.epsilon_mul_self]
  rfl

/-- Over a nonzero ring, the dual quaternion `ε` is not zero. -/
theorem epsilon_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : epsilon R ≠ 0 :=
  fun h => DualNumbers.epsilon_ne_zero R (congrArg QuaternionAlgebra.re h)

/-- The dual quaternions are not a division algebra over any commutative ring, in particular over
any field. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] :
    ¬Properties.IsDivisionAlgebra (DualQuaternions R) := by
  intro h
  have : Nontrivial (DualQuaternions R) := h.1
  have : Nontrivial (DualNumbers R) := Module.nontrivial (DualNumbers R) (DualQuaternions R)
  have : Nontrivial R := Module.nontrivial R (DualNumbers R)
  exact not_isDivisionAlgebra_of_mul_eq_zero (epsilon_ne_zero R) (epsilon_ne_zero R)
    (epsilon_mul_self R) h

/-- The dual quaternions are not semisimple over any field. -/
theorem not_isSemisimple (K : Type*) [Field K] : ¬Properties.IsSemisimple (DualQuaternions K) := by
  intro hs
  have : IsSemisimpleRing (DualQuaternions K) := hs
  have hcomm : ∀ y : DualQuaternions K, epsilon K * y = y * epsilon K :=
    fun y => Quaternion.coe_commutes _ y
  have hmem : epsilon K ∈ Ring.jacobson (DualQuaternions K) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * epsilon K, ?_⟩
    rw [Ideal.mem_bot]
    calc (1 - y * epsilon K) * y * epsilon K + (1 - y * epsilon K) - 1 =
        -(y * (epsilon K * y) * epsilon K) := by noncomm_ring
      _ = -(y * y * (epsilon K * epsilon K)) := by rw [hcomm y]; noncomm_ring
      _ = 0 := by rw [epsilon_mul_self, mul_zero, neg_zero]
  rw [IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at hmem
  exact epsilon_ne_zero K hmem

/-- Over a field `F`, a dual quaternion `σ` is a unit when the constant coefficient of its norm
`N(σ) = σσ̄ ∈ D` is nonzero. -/
theorem isUnit_of_normSq {F : Type*} [Field F] (σ : DualQuaternions F)
    (hσ : DualNumbers.constantCoeff F (normSq σ) ≠ 0) : IsUnit σ := by
  obtain ⟨u, hu⟩ := DualNumbers.isUnit_of_constantCoeff_ne_zero _ hσ
  refine isUnit_iff_exists.2 ⟨star σ * ((↑u⁻¹ : DualNumbers F) : DualQuaternions F), ?_, ?_⟩
  · rw [← mul_assoc, Quaternion.self_mul_star, ← hu, ← Quaternion.coe_mul, Units.mul_inv]
    rfl
  · rw [mul_assoc, Quaternion.coe_commutes, ← mul_assoc, Quaternion.star_mul_self, ← hu,
      ← Quaternion.coe_mul, Units.mul_inv]
    rfl

/-- The dual quaternions are local over every formally real field, such as the real numbers. -/
theorem isLocal (F : Type*) [Field F] [IsFormallyReal F] :
    Properties.IsLocal (DualQuaternions F) := by
  set φ := DualNumbers.constantCoeff F
  have hn : ∀ τ : DualQuaternions F,
      φ (normSq τ) = φ τ.re ^ 2 + φ τ.imI ^ 2 + φ τ.imJ ^ 2 + φ τ.imK ^ 2 := fun τ => by
    rw [Quaternion.normSq_def']
    simp only [map_add, map_pow]
  have : Nontrivial (DualQuaternions F) := nontrivial_of_ne 0 1 fun h => by
    have := congrArg (fun τ : DualQuaternions F => φ τ.re) h
    simp at this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun σ => ?_
  by_cases h : φ (normSq σ) = 0
  · right
    refine isUnit_of_normSq _ ?_
    rw [hn] at h ⊢
    have hsum : ∑ i : Fin 4, ![φ σ.re, φ σ.imI, φ σ.imJ, φ σ.imK] i ^ 2 = 0 := by
      rw [Fin.sum_univ_four]
      exact h
    have h0 := eq_zero_of_sum_sq_eq_zero hsum
    have h1 : φ σ.re = 0 := h0 0
    have h2 : φ σ.imI = 0 := h0 1
    have h3 : φ σ.imJ = 0 := h0 2
    have h4 : φ σ.imK = 0 := h0 3
    simp [h1, h2, h3, h4]
  · exact Or.inl (isUnit_of_normSq σ h)

end DualQuaternions

end Catalogue
