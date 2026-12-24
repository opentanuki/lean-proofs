import Catalogue.MatrixAlgebras

/-! The matrix rings over the integers modulo a prime power: O000956 (Matrix rings over the
integers modulo a prime power).

The ring `M_n(ℤ/p^k)` is the matrix algebra `Catalogue.MatrixAlgebras n (ZMod (p^k))`, with the
basis of matrix units ordered by rows. Its multiplication, squaring, commutator, transpose, trace,
and determinant are those of the matrix algebras over `ZMod (p^k)`. -/

namespace Catalogue

open Module

/-- The ring `M_n(ℤ/p^k)` of `n × n` matrices over the integers modulo `p^k`. -/
abbrev MatrixRingsOverIntegersModuloPrimePowers (n p k : ℕ) : Type :=
  MatrixAlgebras n (ZMod (p ^ k))

/-- The basis of matrix units `E_11, E_12, …, E_nn` of `M_n(ℤ/p^k)` over `ZMod (p^k)`, ordered by
rows: the element with index `n i + j` is `E_{i+1, j+1}`. -/
noncomputable def MatrixRingsOverIntegersModuloPrimePowers.basis (n p k : ℕ) :
    Basis (Fin (n * n)) (ZMod (p ^ k)) (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  MatrixAlgebras.basis n (ZMod (p ^ k))

end Catalogue
