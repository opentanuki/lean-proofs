import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination

/-! The cyclic bracket basis in dimension three identifies with the trace-zero two-by-two
matrices over a field containing a square root of minus one. Over an ordered field the
cross-product bracket and the split matrix bracket cannot be equivalent. -/

namespace OpenTanuki.RepresentationTheory

open Module LieAlgebra.SpecialLinear
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section CrossBracket

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The cyclic bracket relations of the ordered basis give the cross product in its coordinates. -/
theorem crossBracket_coordinates (b : Basis (Fin 3) R L)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = b 0) (h20 : ⁅b 2, b 0⁆ = b 1)
    (x y : L) :
    b.equivFun ⁅x, y⁆ = crossProduct (b.equivFun x) (b.equivFun y) := by
  let f : L →ₗ[R] L →ₗ[R] (Fin 3 → R) :=
    LinearMap.compr₂ (LieAlgebra.ad R L).toLinearMap b.equivFun.toLinearMap
  let g : L →ₗ[R] L →ₗ[R] (Fin 3 → R) :=
    LinearMap.compl₁₂ (crossProduct (R := R)) b.equivFun.toLinearMap b.equivFun.toLinearMap
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
  have h21 : ⁅b 2, b 1⁆ = -b 0 := by rw [← lie_skew, h12]
  have h02 : ⁅b 0, b 2⁆ = -b 1 := by rw [← lie_skew, h20]
  have hb (i : Fin 3) : b.equivFun (b i) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  have hfg : f = g := b.ext fun i => b.ext fun j => by
    change b.equivFun ⁅b i, b j⁆ = crossProduct (b.equivFun (b i)) (b.equivFun (b j))
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [h01, h12, h20, h10, h21, h02, hb, cross_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun hfg x) y

/-- The cube of the cross-product adjoint operator is minus the squared norm times the operator. -/
theorem crossProduct_ad_cube (x : Fin 3 → R) :
    crossProduct x ^ 3 = -(x ⬝ᵥ x) • crossProduct x := by
  apply LinearMap.ext
  intro y
  funext i
  change (crossProduct x (crossProduct x (crossProduct x y))) i =
    (-(x ⬝ᵥ x) • crossProduct x y) i
  fin_cases i <;> simp [cross_apply, Matrix.vec3_dotProduct] <;> ring

end CrossBracket

section Split

variable {K : Type*} [Field K] [CharZero K]

private def crossMatrix (i : K) (x : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![-i * x 2 / 2, (-i * x 0 - x 1) / 2; (-i * x 0 + x 1) / 2, i * x 2 / 2]

private def crossToSl2 (i : K) (x : Fin 3 → K) : sl (Fin 2) K :=
  ⟨crossMatrix i x, by
    change Matrix.trace (crossMatrix i x) = 0
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    change -i * x 2 / 2 + i * x 2 / 2 = 0
    ring⟩

private def crossOfSl2 (i : K) (A : sl (Fin 2) K) : Fin 3 → K :=
  ![i * (A.val 0 1 + A.val 1 0), A.val 1 0 - A.val 0 1, 2 * i * A.val 0 0]

/-- The Pauli-matrix change of coordinates sends vectors to trace-zero matrices. -/
def crossCoordinatesEquivSl2 (i : K) (hi : i * i = -1) : (Fin 3 → K) ≃ₗ[K] sl (Fin 2) K where
  toFun := crossToSl2 i
  invFun := crossOfSl2 i
  left_inv x := by
    ext j
    fin_cases j
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      linear_combination -(x 0) * hi
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      ring
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      linear_combination -(x 2) * hi
  right_inv A := by
    have ht : A.val 0 0 + A.val 1 1 = 0 := by
      have hz : Matrix.trace A.val = 0 := A.property
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hz
    have hd : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right ht
    apply Subtype.ext
    ext k j
    fin_cases k <;> fin_cases j
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      linear_combination -(A.val 0 0) * hi
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      linear_combination -((A.val 0 1 + A.val 1 0) / 2) * hi
    · simp [crossOfSl2, crossToSl2, crossMatrix]
      linear_combination -((A.val 0 1 + A.val 1 0) / 2) * hi
    · simp [crossOfSl2, crossToSl2, crossMatrix, hd]
      linear_combination A.val 0 0 * hi
  map_add' x y := by
    apply Subtype.ext
    ext k j
    fin_cases k <;> fin_cases j <;>
      simp [crossToSl2, crossMatrix, Pi.add_apply] <;> ring
  map_smul' a x := by
    apply Subtype.ext
    ext k j
    fin_cases k <;> fin_cases j <;>
      simp [crossToSl2, crossMatrix, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The matrix entries are the Pauli linear combinations of the ordered coordinates. -/
theorem crossCoordinatesEquivSl2_apply (i : K) (hi : i * i = -1) (x : Fin 3 → K) :
    (crossCoordinatesEquivSl2 i hi x).val =
      !![-i * x 2 / 2, (-i * x 0 - x 1) / 2; (-i * x 0 + x 1) / 2, i * x 2 / 2] := rfl

/-- The inverse reads the two off-diagonal entries and the first diagonal entry. -/
theorem crossCoordinatesEquivSl2_symm_apply (i : K) (hi : i * i = -1) (A : sl (Fin 2) K) :
    (crossCoordinatesEquivSl2 i hi).symm A =
      ![i * (A.val 0 1 + A.val 1 0), A.val 1 0 - A.val 0 1, 2 * i * A.val 0 0] := rfl

/-- The change of coordinates sends the cross product to the matrix commutator. -/
theorem crossCoordinatesEquivSl2_map_cross (i : K) (hi : i * i = -1) (x y : Fin 3 → K) :
    crossCoordinatesEquivSl2 i hi (crossProduct x y) =
      ⁅crossCoordinatesEquivSl2 i hi x, crossCoordinatesEquivSl2 i hi y⁆ := by
  apply Subtype.ext
  rw [sl_bracket]
  simp only [crossCoordinatesEquivSl2_apply, cross_apply]
  ext j k
  fin_cases j <;> fin_cases k
  · simp
    ring
  · simp
    linear_combination -((x 2 * y 0 - x 0 * y 2) / 2) * hi
  · simp
    linear_combination ((x 2 * y 0 - x 0 * y 2) / 2) * hi
  · simp
    ring

variable {L : Type*} [LieRing L] [LieAlgebra K L]

/-- An ordered cyclic bracket basis identifies the Lie algebra with split sl₂ after choosing
a square root of minus one. -/
noncomputable def crossBasisEquivSl2 (b : Basis (Fin 3) K L)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = b 0) (h20 : ⁅b 2, b 0⁆ = b 1)
    (i : K) (hi : i * i = -1) : L ≃ₗ⁅K⁆ sl (Fin 2) K where
  __ := b.equivFun.trans (crossCoordinatesEquivSl2 i hi)
  map_lie' {x y} := by
    change crossCoordinatesEquivSl2 i hi (b.equivFun ⁅x, y⁆) =
      ⁅crossCoordinatesEquivSl2 i hi (b.equivFun x), crossCoordinatesEquivSl2 i hi (b.equivFun y)⁆
    rw [crossBracket_coordinates b h01 h12 h20, crossCoordinatesEquivSl2_map_cross]

/-- The Lie equivalence has the coordinate formula of the Pauli matrices in the given basis. -/
theorem crossBasisEquivSl2_apply (b : Basis (Fin 3) K L)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = b 0) (h20 : ⁅b 2, b 0⁆ = b 1)
    (i : K) (hi : i * i = -1) (x : L) :
    crossBasisEquivSl2 b h01 h12 h20 i hi x = crossCoordinatesEquivSl2 i hi (b.equivFun x) := rfl

end Split

section Obstruction

variable {K : Type*} [Field K]

private def sl2PositiveRoot : sl (Fin 2) K := single 0 1 (by decide) 1
private def sl2Coroot : sl (Fin 2) K := singleSubSingle 0 1 1

private theorem sl2PositiveRoot_ne_zero : (sl2PositiveRoot : sl (Fin 2) K) ≠ 0 := by
  intro h
  have he := congrArg (fun A : sl (Fin 2) K => A.val 0 1) h
  simp [sl2PositiveRoot] at he

private theorem sl2Coroot_lie_positiveRoot :
    ⁅(sl2Coroot : sl (Fin 2) K), (sl2PositiveRoot : sl (Fin 2) K)⁆ =
      (2 : K) • (sl2PositiveRoot : sl (Fin 2) K) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [sl2Coroot, sl2PositiveRoot, Matrix.mul_apply, Fin.sum_univ_two]
  ring

variable {L : Type*} [LinearOrder K] [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L]

/-- The cyclic bracket Lie algebra over an ordered field admits no equivalence with split sl₂. -/
theorem isEmpty_lieEquivSl2_of_crossBasis (b : Basis (Fin 3) K L)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = b 0) (h20 : ⁅b 2, b 0⁆ = b 1) :
    IsEmpty (L ≃ₗ⁅K⁆ sl (Fin 2) K) := by
  refine ⟨fun e => ?_⟩
  let u := e.symm (sl2Coroot : sl (Fin 2) K)
  let v := e.symm (sl2PositiveRoot : sl (Fin 2) K)
  have hv : v ≠ 0 := by
    intro hz
    apply sl2PositiveRoot_ne_zero (K := K)
    change e.symm (sl2PositiveRoot : sl (Fin 2) K) = 0 at hz
    exact e.symm.toLinearEquiv.injective (hz.trans (map_zero e.symm).symm)
  have he : ⁅u, v⁆ = (2 : K) • v := by
    change ⁅e.symm sl2Coroot, e.symm sl2PositiveRoot⁆ = (2 : K) • e.symm sl2PositiveRoot
    rw [← LieEquiv.map_lie, sl2Coroot_lie_positiveRoot, map_smul]
  have hc := crossBracket_coordinates b h01 h12 h20 u v
  rw [he, map_smul] at hc
  have hd := dot_cross_self (b.equivFun u) (b.equivFun v)
  rw [← hc, dotProduct_smul, smul_eq_mul] at hd
  apply hv
  apply b.equivFun.injective
  rw [map_zero]
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left two_ne_zero)

end Obstruction

end OpenTanuki.RepresentationTheory
