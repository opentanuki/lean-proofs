import CliffordAlgebras.R013506.Main

/-! Clifford squaring for `p = q = 1` agrees up to signed permutations of the coordinates with
split-quaternion squaring, so result R011324 for the latter holds for the former as well. -/

namespace CliffordAlgebras.R013507

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then Clifford squaring for `p = q = 1` at the inputs moved by a
signed permutation of their coordinates has the coordinates of split-quaternion squaring, permuted
and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (q : Fin 4 → R) (k : Fin 4) :
    eval ![q 0, q 2, q 1, -q 3] (cliffordSquaring 1 1 R k) =
      ![eval q (splitQuaternionSquaring R 0), eval q (splitQuaternionSquaring R 2), eval q (splitQuaternionSquaring R 1), -(eval q (splitQuaternionSquaring R 3))] k :=
  CliffordAlgebras.R013506.coords_F02 R q k

end CliffordAlgebras.R013507
