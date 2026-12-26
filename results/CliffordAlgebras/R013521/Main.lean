import CliffordAlgebras.R013512.Main

/-! The Clifford product for `p = 3` and `q = 0` agrees up to signed permutations of the coordinates
with biquaternion multiplication, so result R013322 for the latter holds for the former as well. -/

namespace CliffordAlgebras.R013521

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then the Clifford product for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion
multiplication, permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (p q : Fin 8 → R) (k : Fin 8) :
    (CliffordAlgebras.basis 3 0 R).repr (cliffordProduct 3 0 R (∑ i, ![p 0, p 5, p 6, -p 3, p 7, p 2, -p 1, p 4] i • CliffordAlgebras.basis 3 0 R i) (∑ i, ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] i • CliffordAlgebras.basis 3 0 R i)) k =
      ![(Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 0, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 5, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 6, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 3), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 7, (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 2, -((Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 1), (Biquaternions.basis R).repr (biquaternionMultiplication R (∑ i, p i • Biquaternions.basis R i) (∑ i, q i • Biquaternions.basis R i)) 4] k :=
  CliffordAlgebras.R013512.coords_F03 R p q k

end CliffordAlgebras.R013521
