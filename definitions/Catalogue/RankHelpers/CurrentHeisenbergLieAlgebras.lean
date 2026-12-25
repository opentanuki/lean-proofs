import OpenTanuki.Algebra.NaiveBounds
import Catalogue.CurrentHeisenbergLieAlgebras

/-! The left annihilator of the current Heisenberg Lie algebra `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)`, the
elements `x` with `[x, y] = 0` for every `y`, lies in the span of `z` and `z t`, and therefore the
bracket has tensor rank at least `4 m`.

The basis element with index `a < 4 m + 2` is `e ⊗ t^s` for `s := a / (2 m + 1)` and the basis
element `e` of `𝔥_{2m+1}` with index `i := a mod (2 m + 1)`, in the order
`x_1, …, x_m, y_1, …, y_m, z`. For `e = x_i` the partner `y_i` gives `[x_i ⊗ t^s, y_i] = z ⊗ t^s`,
and for `e = y_i` the partner `x_i` gives `[y_i ⊗ t^s, x_i] = -z ⊗ t^s`. No other basis element has
a bracket with the partner that involves `z ⊗ t^s`, so the coordinate of `[x, partner]` at
`z ⊗ t^s` is `± x_a`, and an element of the left annihilator has `x_a = 0` for every `a` other
than the indices `2 m` and `4 m + 1` of `z` and `z t`. -/

namespace OpenTanuki.Phase1.CurrentHeisenbergLieAlgebras

open Module Catalogue Catalogue.CurrentHeisenbergLieAlgebras

variable {m : ℕ} {F : Type*} [Field F]

/-- The coordinate `c` of `x y_b`, for the basis element `y_b` with index `b`, is
`∑ a, T a b c x_a`, where `T` is the tensor of structure constants. -/
theorem mul_basis_apply (x : CurrentHeisenbergLieAlgebras m F) (b c : Fin (4 * m + 2)) :
    (x * StructAlg.basis b : CurrentHeisenbergLieAlgebras m F) c =
      ∑ a, tensor m F a b c * x a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b (fun j _ hj => by simp [StructAlg.basis_apply, Ne.symm hj])
    (by simp)]
  simp [StructAlg.basis_apply]

/-- An index `a < 4 m + 2` is `s (2 m + 1) + i` with `s := a / (2 m + 1) ≤ 1` and
`i := a mod (2 m + 1)`. -/
theorem index_cases (a : Fin (4 * m + 2)) :
    ((a : ℕ) / (2 * m + 1) = 0 ∧ (a : ℕ) = (a : ℕ) % (2 * m + 1)) ∨
      ((a : ℕ) / (2 * m + 1) = 1 ∧ (a : ℕ) = 2 * m + 1 + (a : ℕ) % (2 * m + 1)) := by
  have h := Nat.div_add_mod (a : ℕ) (2 * m + 1)
  have hlt : (a : ℕ) / (2 * m + 1) < 2 :=
    Nat.div_lt_of_lt_mul (by have := a.isLt; omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · left
    rw [h0, mul_zero, zero_add] at h
    exact ⟨h0, h.symm⟩
  · right
    rw [h1, mul_one] at h
    exact ⟨h1, h.symm⟩

/-- An element of the left annihilator of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has coordinate `0` at every
index other than those of `z` and `z t`. -/
theorem coord_eq_zero_of_mul_eq_zero (x : CurrentHeisenbergLieAlgebras m F)
    (hx : ∀ y, x * y = 0) (a : Fin (4 * m + 2)) (ha : (a : ℕ) % (2 * m + 1) ≠ 2 * m) :
    x a = 0 := by
  have hpos : 0 < 2 * m + 1 := by omega
  have hmod := Nat.mod_lt (a : ℕ) hpos
  have hca := index_cases a
  -- the partner `b` in degree `0`, and the coordinate `c` of `z ⊗ t^s` for the degree `s` of `a`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((a : ℕ) % (2 * m + 1) < m ∧ j = (a : ℕ) % (2 * m + 1) + m) ∨
      (m ≤ (a : ℕ) % (2 * m + 1) ∧ j = (a : ℕ) % (2 * m + 1) - m) := by
    by_cases h : (a : ℕ) % (2 * m + 1) < m
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℕ, cv = (a : ℕ) - (a : ℕ) % (2 * m + 1) + 2 * m := ⟨_, rfl⟩
  let b : Fin (4 * m + 2) := ⟨j, by omega⟩
  let c : Fin (4 * m + 2) := ⟨cv, by omega⟩
  have hbv : (b : ℕ) = j := rfl
  have hcv' : (c : ℕ) = cv := rfl
  have hcb := index_cases b
  have hcc := index_cases c
  have hbm := Nat.mod_lt (b : ℕ) hpos
  have hcm := Nat.mod_lt (c : ℕ) hpos
  have e := congrFun (hx (StructAlg.basis b)) c
  rw [mul_basis_apply, StructAlg.zero_apply] at e
  -- only the index `a` contributes to the coordinate `c`
  have hT : ∀ a' : Fin (4 * m + 2), a' ≠ a → tensor m F a' b c = 0 := by
    intro a' ha'
    have hca' := index_cases a'
    have ha'm := Nat.mod_lt (a' : ℕ) hpos
    have hne : (a' : ℕ) ≠ a := fun h => ha' (Fin.ext h)
    simp only [tensor, HeisenbergLieAlgebras.tensor]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_eq_single a (fun a' _ ha' => by rw [hT a' ha', zero_mul]) (by simp)] at e
  have hTa : tensor m F a b c = 1 ∨ tensor m F a b c = -1 := by
    simp only [tensor, HeisenbergLieAlgebras.tensor]
    split_ifs <;> first | (left; rfl) | (right; rfl) | (exfalso; omega)
  rcases hTa with h | h <;> rw [h] at e <;> simpa using e

/-- Over every field `F`, the bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` has tensor rank at least
`4 m`: its left annihilator lies in the span of `z` and `z t`, of dimension at most two. -/
theorem le_bilinearRank_bracket (m : ℕ) (F : Type*) [Field F] :
    4 * m ≤ bilinearRank (currentHeisenbergLieBracket m F) := by
  let z₀ : Fin (4 * m + 2) := ⟨2 * m, by omega⟩
  let z₁ : Fin (4 * m + 2) := ⟨4 * m + 1, by omega⟩
  let v : Fin 2 → CurrentHeisenbergLieAlgebras m F := ![StructAlg.basis z₀, StructAlg.basis z₁]
  let Z := Submodule.span F (Set.range v)
  have hZ : ∀ x : CurrentHeisenbergLieAlgebras m F, (∀ y, x * y = 0) → x ∈ Z := by
    intro x hx
    have hx' : x = x z₀ • StructAlg.basis z₀ + x z₁ • StructAlg.basis z₁ := by
      refine StructAlg.ext fun k => ?_
      simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.basis_apply]
      by_cases h0 : z₀ = k
      · subst h0
        have : z₁ ≠ z₀ := fun h => by simp [z₀, z₁, Fin.ext_iff] at h; omega
        simp [this]
      · by_cases h1 : z₁ = k
        · subst h1
          simp [h0]
        · simp only [h0, h1, ↓reduceIte, mul_zero, add_zero]
          refine coord_eq_zero_of_mul_eq_zero x hx k fun hk => ?_
          rcases index_cases k with ⟨g0, ga0⟩ | ⟨g0, ga0⟩
          · exact h0 (Fin.ext (by simp only [z₀]; omega))
          · exact h1 (Fin.ext (by simp only [z₁]; omega))
    rw [hx']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h := finrank_sub_finrank_le_algebraRank Z hZ
  have hZdim : finrank F Z ≤ 2 := by
    have h2 := finrank_range_le_card (R := F) v
    rw [Fintype.card_fin] at h2
    exact h2
  rw [finrank_eq_of_basis (CurrentHeisenbergLieAlgebras.basis m F)] at h
  change _ ≤ algebraRank F (CurrentHeisenbergLieAlgebras m F)
  omega

end OpenTanuki.Phase1.CurrentHeisenbergLieAlgebras
