import Catalogue.MatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.Rosowski

namespace MatrixAlgebras.R001647
open OpenTanuki Catalogue

/-- Rosowski's algorithm for an even inner dimension `2h`: over every commutative ring,
`⟨l, 2h, m + 1⟩` has a quadratic algorithm with `(l (m + 1) + l + m) h` products. -/
theorem quadraticWithin_matMul_even (F : Type*) [CommRing F] (l h m : ℕ) :
    StraightLine.QuadraticWithin
      (Tensor.matMul l (h * 2) (m + 1) : Tensor _ _ _ F).bilinearPolynomial
      ((l * (m + 1) + l + m) * h) := by
  classical
  let N := l * (h * 2) + h * 2 * (m + 1)
  let x : Fin l → Fin (h * 2) → MvPolynomial (Fin N) F := fun i b =>
    MvPolynomial.X (Fin.castAdd (h * 2 * (m + 1)) (finProdFinEquiv (i, b)))
  let y : Fin (h * 2) → Fin (m + 1) → MvPolynomial (Fin N) F := fun b j =>
    MvPolynomial.X (Fin.natAdd (l * (h * 2)) (finProdFinEquiv (b, j)))
  have h2 := StraightLine.quadraticSpan_even x y (fun _ _ => MvPolynomial.isHomogeneous_X F _)
    (fun _ _ => MvPolynomial.isHomogeneous_X F _)
  refine StraightLine.quadraticWithin_of_quadraticSpan (h2.span ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [StraightLine.matMul_bilinearPolynomial]
  exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Rosowski's bound for an even inner dimension over every commutative ring. -/
theorem quadraticComplexity_matMul_even_le (F : Type*) [CommRing F] (l h m c : ℕ)
    (hc : (l * (m + 1) + l + m) * h ≤ c) :
    StraightLine.quadraticComplexity
      (Tensor.matMul l (h * 2) (m + 1) : Tensor _ _ _ F).bilinearPolynomial ≤ c :=
  (StraightLine.quadraticComplexity_le (quadraticWithin_matMul_even F l h m)).trans hc

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R 2 6 12)) ≤ 111 := by
  have _ := hcard
  rw [quadraticComplexity_bilinearPolynomials_of_eval _ _ fun _ _ => rfl]
  exact quadraticComplexity_matMul_even_le R 2 3 11 111 (by norm_num)

end MatrixAlgebras.R001647