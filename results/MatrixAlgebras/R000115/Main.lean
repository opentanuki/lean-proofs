import Catalogue.MatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import OpenTanuki.Catalogue.Rosowski

/-! For even n, Rosowski's commutative algorithm uses (mp + m + p - 1) n/2 products; for odd n, the first inner index costs mp naive products and the remaining even part the same algorithm. -/

namespace MatrixAlgebras.R000115
open OpenTanuki OpenTanuki.StraightLine Catalogue MvPolynomial

/-- An empty family needs no products. -/
theorem quadraticComplexity_eq_zero_of_empty {F : Type*} [CommRing F] {d n : ℕ} (hd : d = 0)
    (f : Fin d → MvPolynomial (Fin n) F) : quadraticComplexity f = 0 := by
  refine Nat.le_zero.mp (quadraticComplexity_le (r := 0) ⟨Fin.elim0, Fin.elim0, fun t => t.elim0,
    fun t => t.elim0, fun k => absurd k.2 (by omega)⟩)

/-- Rosowski's even algorithm: `⟨l, 2h, m + 1⟩` with `(l (m + 1) + l + m) h` products. -/
theorem quadraticWithin_matMul_even (F : Type*) [CommRing F] (l h m : ℕ) :
    QuadraticWithin (Tensor.matMul l (h * 2) (m + 1) : Tensor _ _ _ F).bilinearPolynomial
      ((l * (m + 1) + l + m) * h) := by
  classical
  let N := l * (h * 2) + (h * 2) * (m + 1)
  let x : Fin l → Fin (h * 2) → MvPolynomial (Fin N) F := fun i b =>
    X (Fin.castAdd ((h * 2) * (m + 1)) (finProdFinEquiv (i, b)))
  let y : Fin (h * 2) → Fin (m + 1) → MvPolynomial (Fin N) F := fun b j =>
    X (Fin.natAdd (l * (h * 2)) (finProdFinEquiv (b, j)))
  have h2 := quadraticSpan_even (m := m) x y (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  refine quadraticWithin_of_quadraticSpan (h2.span ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [matMul_bilinearPolynomial]
  exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Splitting off one inner index: `⟨l, 1 + 2h, m + 1⟩` with
`l (m + 1) + (l (m + 1) + l + m) h` products. -/
theorem quadraticWithin_matMul_odd (F : Type*) [CommRing F] (l h m : ℕ) :
    QuadraticWithin (Tensor.matMul l (1 + h * 2) (m + 1) : Tensor _ _ _ F).bilinearPolynomial
      (l * (m + 1) + (l * (m + 1) + l + m) * h) := by
  classical
  let N := l * (1 + h * 2) + (1 + h * 2) * (m + 1)
  let x : Fin l → Fin (1 + h * 2) → MvPolynomial (Fin N) F := fun i b =>
    X (Fin.castAdd ((1 + h * 2) * (m + 1)) (finProdFinEquiv (i, b)))
  let y : Fin (1 + h * 2) → Fin (m + 1) → MvPolynomial (Fin N) F := fun b j =>
    X (Fin.natAdd (l * (1 + h * 2)) (finProdFinEquiv (b, j)))
  have h1 : QuadraticSpan (Set.range fun q : Fin l × Fin (m + 1) =>
      x q.1 (Fin.castAdd (h * 2) 0) * y (Fin.castAdd (h * 2) 0) q.2) (l * (m + 1)) := by
    refine QuadraticSpan.of_fintype (ι := Fin l × Fin (m + 1)) (by simp)
      (fun q => x q.1 (Fin.castAdd (h * 2) 0)) (fun q => y (Fin.castAdd (h * 2) 0) q.2)
      (fun _ => isHomogeneous_X F _) (fun _ => isHomogeneous_X F _) ?_
    rintro _ ⟨q, rfl⟩
    exact Submodule.subset_span ⟨q, rfl⟩
  have h2 := quadraticSpan_even (m := m) (fun i b => x i (Fin.natAdd 1 b))
    (fun b j => y (Fin.natAdd 1 b) j) (fun _ _ => isHomogeneous_X F _)
    (fun _ _ => isHomogeneous_X F _)
  refine quadraticWithin_of_quadraticSpan ((h1.union h2).span ?_)
  rintro _ ⟨o, rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [matMul_bilinearPolynomial, Fin.sum_univ_add, Fin.sum_univ_one]
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩))
    (Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩))

theorem main (R : Type) [Field R] (m n p : ℕ) :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.matrixMultiplication R m n p)) : ℕ) : ℚ) ≤ ((((m : ℚ) * (p : ℚ)) * ((⌈((n : ℚ) / (2 : ℚ))⌉ : ℤ) : ℚ)) + (((m : ℚ) + (p : ℚ)) * ((⌊((n : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ))) := by
  rw [quadraticComplexity_bilinearPolynomials_of_eval (Tensor.matMul m n p) _ (fun _ _ => rfl)]
  rcases p with _ | q
  · rw [quadraticComplexity_eq_zero_of_empty (by simp)]
    have : (0 : ℚ) ≤ ((⌊((n : ℚ) / (2 : ℚ))⌋ : ℤ) : ℚ) := by
      exact Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity))
    push_cast
    nlinarith
  · obtain ⟨h, rfl | rfl⟩ : ∃ h, n = h * 2 ∨ n = 1 + h * 2 := ⟨n / 2, by omega⟩
    · have hq := quadraticComplexity_le (quadraticWithin_matMul_even R m h q)
      have e1 : ⌈(((h * 2 : ℕ) : ℚ) / 2)⌉ = h := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have e2 : ⌊(((h * 2 : ℕ) : ℚ) / 2)⌋ = h := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [e1, e2]
      have hq' : ((quadraticComplexity (Tensor.matMul m (h * 2) (q + 1) : Tensor _ _ _ R).bilinearPolynomial : ℕ) : ℚ) ≤ (((m * (q + 1) + m + q) * h : ℕ) : ℚ) := by
        exact_mod_cast hq
      push_cast at hq' ⊢
      nlinarith
    · have hq := quadraticComplexity_le (quadraticWithin_matMul_odd R m h q)
      have e1 : ⌈(((1 + h * 2 : ℕ) : ℚ) / 2)⌉ = h + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have e2 : ⌊(((1 + h * 2 : ℕ) : ℚ) / 2)⌋ = h := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [e1, e2]
      have hq' : ((quadraticComplexity (Tensor.matMul m (1 + h * 2) (q + 1) : Tensor _ _ _ R).bilinearPolynomial : ℕ) : ℚ) ≤ ((m * (q + 1) + (m * (q + 1) + m + q) * h : ℕ) : ℚ) := by
        exact_mod_cast hq
      push_cast at hq' ⊢
      nlinarith

end MatrixAlgebras.R000115