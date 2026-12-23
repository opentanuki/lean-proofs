import Catalogue.MatrixAlgebras

/-! The matrix power: M001468 (Matrix power), a polynomial map in the entries of the matrix. The
record asks for `d ≥ 1`; the definition also covers `d = 0`, where the power is the identity matrix.
-/

namespace Catalogue

open OpenTanuki MvPolynomial

/-- The power `A^d := A A ⋯ A` with `d` factors of an `n × n` matrix `A` over `R`: its entries in
row-major order as polynomials in the entries of `A` in row-major order. -/
noncomputable def matrixPower (n d : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  vecOfMatrix ((Matrix.of fun i j => X (finProdFinEquiv (i, j)) : Matrix (Fin n) (Fin n) _) ^ d)

end Catalogue
