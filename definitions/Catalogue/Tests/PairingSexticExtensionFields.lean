import Catalogue.PairingSexticExtensionFields

/-! Checks of the sextic pairing field definitions against the records O000380, M001371,
M001372, and M001373, for `p = 7`, `β = 6 = -1`, and `ξ = 2 + u`, which is neither a square nor
a cube in the field with `49` elements. Write `U := u` and `V := v` in the sextic field. The values
were computed outside Lean from the records' formulas: for `a = 1 + 2u + 3v + 5v^2 + 6uv^2` (the
coordinates `(1, 2, 3, 0, 5, 6)`) and `b` with coordinates `(4, 1, 0, 2, 6, 3)`, the product
`(2, 4, 2, 0, 0, 1)`, the square `(0, 1, 1, 2, 2, 4)`, and the inverse `D⁻¹(A + Bv + Cv^2)` with
coordinates `(0, 2, 4, 3, 5, 6)`. Identities are checked as combinations of `v^3 - 2 - u`,
`u^2 - 6`, and `7` with coefficients computed outside Lean. -/

namespace Catalogue.Tests.PairingSexticExtensionFields

open Catalogue OpenTanuki MvPolynomial Module

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The element `ξ := 2 + u`. -/
noncomputable abbrev ξ : PairingQuadraticExtensionFields 7 6 := 2 + AdjoinRoot.root _

abbrev A : Type := PairingSexticExtensionFields 7 6 ξ

noncomputable abbrev b : Basis (Fin 6) (ZMod 7) A := PairingSexticExtensionFields.basis 7 6 ξ

noncomputable abbrev U : A :=
  algebraMap (PairingQuadraticExtensionFields 7 6) A (AdjoinRoot.root _)

noncomputable abbrev V : A := AdjoinRoot.root _

theorem hU : U ^ 2 = 6 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (6 : ZMod 7))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [U, ← map_pow, sub_eq_zero.mp h]
  exact (congrArg (algebraMap (PairingQuadraticExtensionFields 7 6) A) (map_ofNat _ 6)).trans
    (map_ofNat _ 6)

theorem hV : V ^ 3 = 2 + U := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 3 - Polynomial.C ξ)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [sub_eq_zero.mp h, ← AdjoinRoot.algebraMap_eq, map_add]
  exact congrArg (· + U) (map_ofNat _ 2)

theorem h7 : (7 : A) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 7) A) 7, show (OfNat.ofNat 7 : ZMod 7) = 0 from rfl, map_zero]

/-- The basis element of index `2k + i` is `u^i v^k`. -/
theorem bas (i : Fin 2) (k : Fin 3) :
    b (finProdFinEquiv (k, i)) = U ^ (i : ℕ) * V ^ (k : ℕ) := by
  rw [Catalogue.PairingSexticExtensionFields.basis_apply, Algebra.smul_def,
    PairingQuadraticExtensionFields.basis,
    monicQuotientBasis_apply, PairingSexticExtensionFields.basisOverQuadratic,
    monicQuotientBasis_apply, map_pow]

/-- The element with coordinates `c k i` at index `2k + i`. -/
noncomputable def el (c : Fin 3 → Fin 2 → ZMod 7) : A :=
  ∑ k, ∑ i, c k i • b (finProdFinEquiv (k, i))

theorem repr_el (c : Fin 3 → Fin 2 → ZMod 7) (k : Fin 3) (i : Fin 2) :
    b.repr (el c) (finProdFinEquiv (k, i)) = c k i := by
  rw [el, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, b.repr_sum_self, Equiv.symm_apply_apply]

theorem el_eq (c : Fin 3 → Fin 2 → ZMod 7) :
    el c = ∑ k : Fin 3, ∑ i : Fin 2, algebraMap (ZMod 7) A (c k i) * U ^ (i : ℕ) * V ^ (k : ℕ) := by
  simp only [el, bas, Algebra.smul_def, mul_assoc]

/-- The coordinates `(1, 2, 3, 0, 5, 6)`, `(4, 1, 0, 2, 6, 3)`, and so on, as functions of
`k` and `i`. -/
def vec (l : List (ZMod 7)) (k : Fin 3) (i : Fin 2) : ZMod 7 := l.getD (2 * k + i) 0

theorem el_vec (c₀ c₁ c₂ c₃ c₄ c₅ : ZMod 7) :
    el (vec [c₀, c₁, c₂, c₃, c₄, c₅]) = algebraMap (ZMod 7) A c₀ + algebraMap (ZMod 7) A c₁ * U +
      algebraMap (ZMod 7) A c₂ * V + algebraMap (ZMod 7) A c₃ * U * V +
      algebraMap (ZMod 7) A c₄ * V ^ 2 + algebraMap (ZMod 7) A c₅ * U * V ^ 2 := by
  rw [el_eq]
  simp [Fin.sum_univ_three, vec]
  ring

/-! The basis is `1, u, v, uv, v^2, uv^2`. -/

example : b 0 = 1 ∧ b 1 = U ∧ b 2 = V ∧ b 3 = U * V ∧ b 4 = V ^ 2 ∧ b 5 = U * V ^ 2 := by
  refine ⟨(bas 0 0).trans ?_, (bas 1 0).trans ?_, (bas 0 1).trans ?_,
    (bas 1 1).trans ?_, (bas 0 2).trans ?_, (bas 1 2).trans ?_⟩ <;>
    simp

/-! Multiplication, squaring, and the inverse. -/

example : fp6Multiplication 7 6 ξ (el (vec [1, 2, 3, 0, 5, 6])) (el (vec [4, 1, 0, 2, 6, 3])) =
    el (vec [2, 4, 2, 0, 0, 1]) := by
  rw [fp6Multiplication, LinearMap.mul_apply', el_vec, el_vec, el_vec]
  simp only [map_ofNat, map_one, map_zero]
  linear_combination (18*U ^ 2*V + 12*U ^ 2 + 51*U*V + 19*U + 30*V + 18) * hV +
    (18*U*V + 12*U + 12*V ^ 2 + 91*V + 45) * hU +
    (7*U*V ^ 2 + 35*U*V + 19*U + 14*V ^ 2 + 88*V + 44) * h7

theorem sq : el (vec [1, 2, 3, 0, 5, 6]) * el (vec [1, 2, 3, 0, 5, 6]) =
    el (vec [0, 1, 1, 2, 2, 4]) := by
  rw [el_vec, el_vec]
  simp only [map_ofNat, map_one, map_zero]
  linear_combination (36*U ^ 2*V + 60*U*V + 36*U + 25*V + 30) * hV +
    (36*U*V + 24*V ^ 2 + 132*V + 40) * hU +
    (4*U*V ^ 2 + 53*U*V + 15*U + 23*V ^ 2 + 121*V + 43) * h7

theorem repr_vec (l : List (ZMod 7)) :
    ⇑(b.repr (el (vec l))) =
      fun o => vec l (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2 := by
  funext o
  obtain ⟨⟨k, i⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)).surjective o
  rw [repr_el, Equiv.symm_apply_apply]

example : ∀ k i, eval (fun o => vec [1, 2, 3, 0, 5, 6] (finProdFinEquiv.symm o).1
    (finProdFinEquiv.symm o).2) (fp6Squaring 7 6 ξ (finProdFinEquiv (k, i))) =
      vec [0, 1, 1, 2, 2, 4] k i := by
  intro k i
  have e := eval_diagonalPolynomial b b (LinearMap.mul (ZMod 7) A) (el (vec [1, 2, 3, 0, 5, 6]))
    (finProdFinEquiv (k, i))
  rw [repr_vec, LinearMap.mul_apply', sq, repr_el] at e
  exact e

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    let pt := fun o => vec [1, 2, 3, 0, 5, 6] (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2
    (∀ k, fp6Inverse 7 6 ξ k =
        algebraMap _ (StraightLine.Division.RatFun 6 (ZMod 7)) (N k) / algebraMap _ _ P.det) ∧
      aeval pt P.det ≠ 0 ∧
      ∀ k i, aeval pt (N (finProdFinEquiv (k, i))) =
        aeval pt P.det * vec [0, 2, 4, 3, 5, 6] k i := by
  have hinv : el (vec [1, 2, 3, 0, 5, 6]) * el (vec [0, 2, 4, 3, 5, 6]) = 1 := by
    rw [el_vec, el_vec]
    simp only [map_ofNat, map_one, map_zero]
    linear_combination (36*U ^ 2*V + 18*U ^ 2 + 60*U*V + 57*U + 25*V + 35) * hV +
      (36*U*V + 18*U + 24*V ^ 2 + 138*V + 97) * hU +
      (5*U*V ^ 2 + 54*U*V + 37*U + 23*V ^ 2 + 126*V + 93) * h7
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_vec] at h
  refine ⟨h.1, h.2.1, fun k i => ?_⟩
  rw [h.2.2, repr_el]

end Catalogue.Tests.PairingSexticExtensionFields
