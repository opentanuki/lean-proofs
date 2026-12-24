import Catalogue.SymmetricNakayamaAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the symmetric Nakayama algebras `N(r, m)` that the record O000268 asserts,
and their commutativity. The paths have lengths below `L := mr + 1`.

* `N(r, m)` is associative (`isAssociative`) and unital, with the sum of the trivial paths as
  identity (`isUnital`), over every field `F`.
* `N(r, m)` is Frobenius over every field `F` (`isFrobenius`): the linear form that sends each
  path of length `mr` to `1` and every other path to `0` pairs the path of length `l` from `i` with
  the path of length `mr - l` that continues it, and with no other path.
* `N(1, m)` is commutative (`isCommutative`), and for `r ≥ 2` and `m ≥ 1` `N(r, m)` is not
  commutative (`not_isCommutative`): the arrow `α_0` from `0` to `1` satisfies `e_0 α_0 = α_0` and
  `α_0 e_0 = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace SymmetricNakayamaAlgebras

/-- `N(r, m)` is associative over every field `F`. -/
theorem isAssociative (r m : ℕ) (F : Type*) [Field F] :
    IsAssociative (SymmetricNakayamaAlgebras r m F) :=
  isAssociative_ring

/-- `N(r, m)` is unital, with the sum of the trivial paths as identity, over every field `F`. -/
theorem isUnital (r m : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (SymmetricNakayamaAlgebras r m F) :=
  isUnital_ring

/-- Two vertices `i, i' < r` with `i' + l ≡ i + l (mod r)` are equal. -/
theorem vertex_eq {r i i' l : ℕ} (hi : i < r) (hi' : i' < r) (h : (i' + l) % r = (i + l) % r) :
    i' = i := by
  have h' : i' % r = i % r := Nat.ModEq.add_right_cancel' l h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h'

/-- `N(r, m)` is Frobenius over every field `F`: the linear form that sends each path of length
`mr` to `1` and every other path to `0` gives a nondegenerate pairing. -/
theorem isFrobenius (r m : ℕ) (F : Type*) [Field F] :
    IsFrobenius F (SymmetricNakayamaAlgebras r m F) := by
  let c : Fin r × Fin (m * r + 1) → F := fun k => if (k.2 : ℕ) = m * r then 1 else 0
  let p : Fin r × Fin (m * r + 1) → Fin r × Fin (m * r + 1) := fun a =>
    (⟨((a.1 : ℕ) + a.2) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.1.isLt)⟩,
      ⟨m * r - a.2, by omega⟩)
  refine isFrobenius_of_partner_numbered finProdFinEquiv.symm _ c p (fun a => ?_)
    (fun a a' ha' => ?_)
  · have hl := a.2.isLt
    rw [sum_mul_relTensor_of_unique _ _ _ _ _ (a.1, ⟨m * r, by omega⟩) fun k => ?_]
    · simp only [c, ite_true, mul_one]
      exact one_ne_zero
    · constructor
      · rintro ⟨-, h2, h3⟩
        simp only [p] at h3
        exact Prod.ext h2 (Fin.ext (by simp only; omega))
      · rintro rfl
        exact ⟨rfl, rfl, by simp only [p]; omega⟩
  · refine sum_mul_relTensor_eq_zero _ _ _ _ _ fun k ⟨h1, h2, h3⟩ => ?_
    simp only [c]
    rw [ite_eq_right]
    intro hk
    simp only [p] at h1 h3
    have hl := a.2.isLt
    have hl' : (a'.2 : ℕ) = a.2 := by omega
    rw [hl'] at h1
    exact ha' (Prod.ext (Fin.ext (vertex_eq a.1.isLt a'.1.isLt h1)) (Fin.ext hl'))

/-- `N(1, m)`, the algebra `F[x]/(x^{m+1})` of the cycle with one vertex, is commutative over every
field `F`. -/
theorem isCommutative (m : ℕ) (F : Type*) [Field F] :
    IsCommutative (SymmetricNakayamaAlgebras 1 m F) := by
  have h0 : ∀ x : Fin 1, (x : ℕ) = 0 := fun x => by have := x.isLt; omega
  refine isCommutative_relTensor _ _ fun p q w => ?_
  simp only [Nat.mod_one, h0, Subsingleton.elim w.1 p.1, Subsingleton.elim p.1 q.1, true_and,
    Nat.add_comm]

/-- For `r ≥ 2` and `m ≥ 1`, `N(r, m)` is not commutative over any field `F`: the arrow `α_0` from
`0` to `1` satisfies `e_0 α_0 = α_0` and `α_0 e_0 = 0`. -/
theorem not_isCommutative {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (F : Type*) [Field F] :
    ¬IsCommutative (SymmetricNakayamaAlgebras r m F) := by
  have hmr : 1 ≤ m * r := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine not_isCommutative_relTensor _ _ (i := (⟨0, by omega⟩, ⟨0, by omega⟩))
    (j := (⟨0, by omega⟩, ⟨1, by omega⟩)) (k := (⟨0, by omega⟩, ⟨1, by omega⟩))
    ⟨by simp, rfl, rfl⟩ ?_
  rintro ⟨h1, -, -⟩
  simp only [zero_add, Nat.mod_eq_of_lt (show 1 < r by omega)] at h1
  exact absurd h1 one_ne_zero

end SymmetricNakayamaAlgebras

end Catalogue
