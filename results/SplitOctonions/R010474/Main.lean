import Catalogue.OctonionsCharacteristic2
import OpenTanuki.Bilinear

/-! Over every field of characteristic `2`, octonion multiplication in characteristic `2` and split
octonion multiplication are the same bilinear map. Both algebras use the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` of Zorn's vector matrices, and their two forms of Zorn's
product differ only in the sign of the term `v ⨯₃ y`, which disappears when `-1 = 1`. The structure
constants therefore agree (`Catalogue.OctonionsCharacteristic2.tensor_eq_splitOctonions`), so the
two products have the same coordinates and the same tensor rank, the squaring maps and the norms
have the same polynomials, and the conjugations have the same coordinates. -/

namespace SplitOctonions.R010474

open OpenTanuki Catalogue Module

variable {F : Type*} [Field F] [CharP F 2]

/-- Let `F` be a field of characteristic `2` and `x, y ∈ F^8`. Then octonion multiplication in
characteristic `2` and split octonion multiplication, at the elements with coordinates `x` and `y`
in the bases `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, give values with the same coordinates. -/
theorem coords (x y : Fin 8 → F) (k : Fin 8) :
    (OctonionsCharacteristic2.basis F).repr (octonionMultiplicationCharacteristic2 F
      (∑ i, x i • OctonionsCharacteristic2.basis F i)
      (∑ i, y i • OctonionsCharacteristic2.basis F i)) k =
      (SplitOctonions.basis F).repr (splitOctonionMultiplication F
        (∑ i, x i • SplitOctonions.basis F i) (∑ i, y i • SplitOctonions.basis F i)) k := by
  have hx : (∑ i, x i • OctonionsCharacteristic2.basis F i : OctonionsCharacteristic2 F) = x :=
    (OctonionsCharacteristic2.basis F).sum_repr x
  have hy : (∑ i, y i • OctonionsCharacteristic2.basis F i : OctonionsCharacteristic2 F) = y :=
    (OctonionsCharacteristic2.basis F).sum_repr y
  have hx' : (∑ i, x i • SplitOctonions.basis F i : SplitOctonions F) = x :=
    (SplitOctonions.basis F).sum_repr x
  have hy' : (∑ i, y i • SplitOctonions.basis F i : SplitOctonions F) = y :=
    (SplitOctonions.basis F).sum_repr y
  rw [hx, hy, hx', hy']
  show (∑ i, ∑ j, OctonionsCharacteristic2.tensor F i j k * x i * y j) =
    ∑ i, ∑ j, SplitOctonions.tensor F i j k * x i * y j
  rw [OctonionsCharacteristic2.tensor_eq_splitOctonions]

/-- Let `F` be a field of characteristic `2`. Then octonion multiplication in characteristic `2` and
split octonion multiplication have the same coordinate tensor in the bases
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`. -/
theorem tensor_eq :
    bilinearTensor (OctonionsCharacteristic2.basis F) (OctonionsCharacteristic2.basis F)
        (OctonionsCharacteristic2.basis F) (octonionMultiplicationCharacteristic2 F) =
      bilinearTensor (SplitOctonions.basis F) (SplitOctonions.basis F) (SplitOctonions.basis F)
        (splitOctonionMultiplication F) := by
  funext i j o
  have := coords (F := F) (Pi.single i 1) (Pi.single j 1) o
  simpa [bilinearTensor, Pi.single_apply, ite_smul] using this

/-- Let `F` be a field of characteristic `2`. Then split octonion multiplication and octonion
multiplication in characteristic `2` have the same tensor rank, so the tensor rank `19` of the
latter is that of the former. -/
theorem main :
    bilinearRank (splitOctonionMultiplication F) =
      bilinearRank (octonionMultiplicationCharacteristic2 F) := by
  rw [bilinearRank_eq (SplitOctonions.basis F) (SplitOctonions.basis F) (SplitOctonions.basis F),
    bilinearRank_eq (OctonionsCharacteristic2.basis F) (OctonionsCharacteristic2.basis F)
      (OctonionsCharacteristic2.basis F), tensor_eq]

/-- Let `F` be a field of characteristic `2`. Then octonion squaring in characteristic `2` and split
octonion squaring have the same coordinate polynomials. -/
theorem squaring_eq : octonionSquaringCharacteristic2 F = splitOctonionSquaring F := by
  unfold octonionSquaringCharacteristic2 splitOctonionSquaring diagonalPolynomial
  have h := tensor_eq (F := F)
  unfold octonionMultiplicationCharacteristic2 splitOctonionMultiplication at h
  rw [h]

/-- Let `F` be a field of characteristic `2`. Then the octonion norm in characteristic `2`,
`ab + u ⬝ᵥ v`, and the split octonion norm, `ab - u ⬝ᵥ v`, are the same polynomial. -/
theorem norm_eq : octonionNormCharacteristic2 F = splitOctonionNorm F := by
  funext o
  simp only [octonionNormCharacteristic2, splitOctonionNorm, sub_eq_add_neg, CharTwo.neg_eq]

/-- Let `F` be a field of characteristic `2` and `x ∈ F^8`. Then octonion conjugation in
characteristic `2` and split octonion conjugation, at the elements with coordinates `x`, give values
with the same coordinates. -/
theorem conjugation_coords (x : Fin 8 → F) (k : Fin 8) :
    (OctonionsCharacteristic2.basis F).repr (octonionConjugationCharacteristic2 F
      (∑ i, x i • OctonionsCharacteristic2.basis F i)) k =
      (SplitOctonions.basis F).repr (splitOctonionConjugation F
        (∑ i, x i • SplitOctonions.basis F i)) k := by
  have hx : (∑ i, x i • OctonionsCharacteristic2.basis F i : OctonionsCharacteristic2 F) = x :=
    (OctonionsCharacteristic2.basis F).sum_repr x
  have hx' : (∑ i, x i • SplitOctonions.basis F i : SplitOctonions F) = x :=
    (SplitOctonions.basis F).sum_repr x
  rw [hx, hx']
  show (![x 7, x 1, x 2, x 3, x 4, x 5, x 6, x 0] : Fin 8 → F) k =
    (![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0] : Fin 8 → F) k
  fin_cases k <;> simp [CharTwo.neg_eq]

end SplitOctonions.R010474
