import OpenTanuki.Standard.MatrixMultiplication
import OpenTanuki.Tensor.FieldChange

/-! Reduction of the complex matrix multiplication rank bound to exclusion of one length. -/

namespace MatrixAlgebras.R017773

open OpenTanuki

/-- A length at most 21 can be padded to length 21. This equivalence uses unrestricted
decompositions and the ordinary tensor rank over the complex numbers. -/
theorem complex_lower_bound_iff :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ↔
    ∀ _ : Decomposition (Tensor.matMul (R := ℂ) 3 3 3) 21, False := by
  constructor
  · intro h d
    exact Nat.not_succ_le_self 21 (h.trans (tensorRank_le d))
  · intro h
    apply Nat.lt_of_not_ge
    intro hr
    obtain ⟨d⟩ := tensorRank_le_iff.mp hr
    exact h d

/-- Matrix multiplication has coefficients zero and one, so the tensor is preserved
by scalar extension. -/
theorem matMul_map_le {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (m n p : ℕ) :
    tensorRank (Tensor.matMul (R := L) m n p) ≤
    tensorRank (Tensor.matMul (R := K) m n p) := by
  have h : (fun i j o => f (Tensor.matMul (R := K) m n p i j o)) =
      Tensor.matMul (R := L) m n p := by
    funext i j o
    simp [Tensor.matMul, apply_ite f]
  exact h ▸ tensorRank_map_le f (Tensor.matMul (R := K) m n p)

/-- Any lower bound proved over the complex numbers also holds over the reals
and the rationals. -/
theorem real_rat_of_complex {b : ℕ}
    (h : b ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3)) :
    b ≤ tensorRank (Tensor.matMul (R := ℝ) 3 3 3) ∧
    b ≤ tensorRank (Tensor.matMul (R := ℚ) 3 3 3) :=
  ⟨h.trans (matMul_map_le Complex.ofRealHom 3 3 3),
   h.trans (matMul_map_le (Rat.castHom ℂ) 3 3 3)⟩

end MatrixAlgebras.R017773
