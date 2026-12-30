import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.NonassociativeBounds

/-! Border rank and product counts of the catalogue's bilinear maps given by tensors. The
bilinear map `tensorBilin T` of a tensor `T` and the multiplication of the algebra `StructAlg R T`
with structure constants `T` have coordinate tensor `T` in the standard bases, so their border
rank and their numbers of products are those of `T`. The commutator of `StructAlg R T` has
coordinate tensor `T i j k - T j i k`. -/

namespace OpenTanuki.Phase1

open Module Catalogue StraightLine

section Field

variable {F : Type*} [Field F] {m n k d : ℕ}

/-- The border rank of `tensorBilin T` is the border rank of `T`. -/
theorem bilinearBorderRank_tensorBilin (T : Tensor m n k F) :
    bilinearBorderRank (tensorBilin T) = borderRank T :=
  bilinearBorderRank_of_eval T _ fun _ _ => rfl

/-- The border rank of the multiplication of `StructAlg F T` is the border rank of `T`. -/
theorem bilinearBorderRank_structAlg (T : Tensor d d d F) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) = borderRank T := by
  rw [bilinearBorderRank_mul_eq StructAlg.basis, StructAlg.structureTensor_basis]

/-- The border rank of the commutator `(x, y) ↦ x y - y x` of `StructAlg F T` is the border
rank of `T i j k - T j i k`. -/
theorem bilinearBorderRank_structAlg_commutator (T : Tensor d d d F) :
    bilinearBorderRank
        (LinearMap.mul F (StructAlg F T) - (LinearMap.mul F (StructAlg F T)).flip) =
      borderRank (fun i j k => T i j k - T j i k : Tensor d d d F) := by
  rw [bilinearBorderRank_eq StructAlg.basis StructAlg.basis StructAlg.basis,
    bilinearTensor_structAlg_commutator]

end Field

section Ring

variable {R : Type*} [CommRing R] [StrongRankCondition R] {m n k d : ℕ}

/-- The number of products of a straight-line program for `tensorBilin T` is that for `T`. -/
theorem multiplicativeComplexity_bilinearPolynomials_tensorBilin (T : Tensor m n k R) :
    multiplicativeComplexity (bilinearPolynomials (tensorBilin T)) =
      multiplicativeComplexity T.bilinearPolynomial :=
  multiplicativeComplexity_bilinearPolynomials_of_eval T _ fun _ _ => rfl

/-- The number of products of a quadratic algorithm for `tensorBilin T` is that for `T`. -/
theorem quadraticComplexity_bilinearPolynomials_tensorBilin (T : Tensor m n k R) :
    quadraticComplexity (bilinearPolynomials (tensorBilin T)) =
      quadraticComplexity T.bilinearPolynomial :=
  quadraticComplexity_bilinearPolynomials_of_eval T _ fun _ _ => rfl

/-- The number of products of a straight-line program for the multiplication of `StructAlg R T`
is that for `T`. -/
theorem multiplicativeComplexity_bilinearPolynomials_structAlg (T : Tensor d d d R) :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul R (StructAlg R T))) =
      multiplicativeComplexity T.bilinearPolynomial := by
  rw [multiplicativeComplexity_bilinearPolynomials_mul StructAlg.basis,
    StructAlg.structureTensor_basis]

/-- The number of products of a quadratic algorithm for the multiplication of `StructAlg R T` is
that for `T`. -/
theorem quadraticComplexity_bilinearPolynomials_structAlg (T : Tensor d d d R) :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul R (StructAlg R T))) =
      quadraticComplexity T.bilinearPolynomial := by
  rw [quadraticComplexity_bilinearPolynomials_mul StructAlg.basis,
    StructAlg.structureTensor_basis]

/-- The number of products of a straight-line program for the commutator of `StructAlg R T` is
that for `T i j k - T j i k`. -/
theorem multiplicativeComplexity_bilinearPolynomials_structAlg_commutator (T : Tensor d d d R) :
    multiplicativeComplexity (bilinearPolynomials
        (LinearMap.mul R (StructAlg R T) - (LinearMap.mul R (StructAlg R T)).flip)) =
      multiplicativeComplexity
        (Tensor.bilinearPolynomial (fun i j k => T i j k - T j i k : Tensor d d d R)) := by
  rw [multiplicativeComplexity_bilinearPolynomials StructAlg.basis StructAlg.basis
    StructAlg.basis, bilinearTensor_structAlg_commutator]

/-- The number of products of a quadratic algorithm for the commutator of `StructAlg R T` is that
for `T i j k - T j i k`. -/
theorem quadraticComplexity_bilinearPolynomials_structAlg_commutator (T : Tensor d d d R) :
    quadraticComplexity (bilinearPolynomials
        (LinearMap.mul R (StructAlg R T) - (LinearMap.mul R (StructAlg R T)).flip)) =
      quadraticComplexity
        (Tensor.bilinearPolynomial (fun i j k => T i j k - T j i k : Tensor d d d R)) := by
  rw [quadraticComplexity_bilinearPolynomials StructAlg.basis StructAlg.basis StructAlg.basis,
    bilinearTensor_structAlg_commutator]

end Ring

end OpenTanuki.Phase1
