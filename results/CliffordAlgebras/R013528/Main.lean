import CliffordAlgebras.R013522.Main

/-! Clifford squaring for `p = 3` and `q = 0` agrees up to signed permutations of the coordinates
with biquaternion squaring, so result R013301 for the latter holds for the former as well. -/

namespace CliffordAlgebras.R013528

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then Clifford squaring for `p = 3` and `q = 0` at the inputs
moved by a signed permutation of their coordinates has the coordinates of biquaternion squaring,
permuted and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (q : Fin 8 → R) (k : Fin 8) :
    eval ![q 0, q 5, q 6, -q 3, q 7, q 2, -q 1, q 4] (cliffordSquaring 3 0 R k) =
      ![eval q (biquaternionSquaring R 0), eval q (biquaternionSquaring R 5), eval q (biquaternionSquaring R 6), -(eval q (biquaternionSquaring R 3)), eval q (biquaternionSquaring R 7), eval q (biquaternionSquaring R 2), -(eval q (biquaternionSquaring R 1)), eval q (biquaternionSquaring R 4)] k :=
  CliffordAlgebras.R013522.coords_F04 R q k

end CliffordAlgebras.R013528
