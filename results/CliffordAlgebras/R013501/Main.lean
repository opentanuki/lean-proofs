import CliffordAlgebras.R013496.Main

/-! The Clifford product for `p = q = 1` agrees up to signed permutations of the coordinates with
split-quaternion multiplication, so result R011446 for the latter holds for the former as well. -/

namespace CliffordAlgebras.R013501

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then the Clifford product for `p = q = 1` at the inputs moved by
a signed permutation of their coordinates has the coordinates of split-quaternion multiplication,
permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 4 → R) (k : Fin 4) :
    (CliffordAlgebras.basis 1 1 R).repr (cliffordProduct 1 1 R (∑ i, ![x 0, x 2, x 1, -x 3] i • CliffordAlgebras.basis 1 1 R i) (∑ i, ![y 0, y 2, y 1, -y 3] i • CliffordAlgebras.basis 1 1 R i)) k =
      ![(SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 0, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 2, (SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 1, -((SplitQuaternions.basis R).repr (splitQuaternionMultiplication R (∑ i, x i • SplitQuaternions.basis R i) (∑ i, y i • SplitQuaternions.basis R i)) 3)] k :=
  CliffordAlgebras.R013496.coords_F01 R x y k

end CliffordAlgebras.R013501
