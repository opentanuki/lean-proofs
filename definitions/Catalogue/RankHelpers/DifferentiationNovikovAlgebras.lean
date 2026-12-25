import Catalogue.DifferentiationNovikovAlgebras

/-! The commutator `[f, g] := f g' - g f'` of the differentiation Novikov algebra on `F[x]/(x^p)`,
over a field `F` of prime characteristic `p`, has no nonzero element `f` with `[f, g] = 0` for
every `g`.

In the basis `x^i`, `0 ≤ i < p`, the product is `x^i ∘ x^j := j x^(i+j-1)`. The commutator of `f`
with `1` is `-f'`, so a commuting `f` has `f' = 0`, and since `1, 2, …, p - 1` are nonzero in `F`
its coefficients at `x, …, x^(p-1)` vanish. The commutator of the constant `f_0` with `x` is `f_0`,
so `f_0 = 0` as well. Hence `f ↦ [f, ·]` is injective. -/

namespace OpenTanuki.Phase1.DifferentiationNovikovAlgebras

open Catalogue Catalogue.DifferentiationNovikovAlgebras

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- The coordinate `k` of `x ∘ x^j` is `∑ i, T i j k x_i`, where `T` is the tensor of structure
constants. -/
theorem mul_basis_apply (x : DifferentiationNovikovAlgebras p F) (j k : Fin p) :
    (x * StructAlg.basis j : DifferentiationNovikovAlgebras p F) k =
      ∑ i, tensor p F i j k * x i := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [StructAlg.basis_apply, Ne.symm hb])
    (by simp)]
  simp [StructAlg.basis_apply]

/-- The coordinate `k` of `x^i ∘ y` is `∑ j, T i j k y_j`, where `T` is the tensor of structure
constants. -/
theorem basis_mul_apply (i : Fin p) (y : DifferentiationNovikovAlgebras p F) (k : Fin p) :
    (StructAlg.basis i * y : DifferentiationNovikovAlgebras p F) k =
      ∑ j, tensor p F i j k * y j := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single i
    (fun a _ ha => by simp [StructAlg.basis_apply, Ne.symm ha]) (by simp)]
  simp [StructAlg.basis_apply]

/-- Over a field of prime characteristic `p`, the map `f ↦ [f, ·]` of the differentiation Novikov
algebra on `F[x]/(x^p)` is injective: only `0` commutes with `1` and `x`. -/
theorem commutator_injective :
    Function.Injective (differentiationNovikovCommutator p F) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hc : ∀ y, x * y = y * x := fun y => by
    have h := LinearMap.congr_fun hx y
    simp only [differentiationNovikovCommutator, commutatorMap, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.zero_apply, sub_eq_zero] at h
    exact h
  have hpos : ∀ j : Fin p, 0 < (j : ℕ) → x j = 0 := by
    intro j hj
    let k : Fin p := ⟨j - 1, by omega⟩
    have e := congrFun (hc (StructAlg.basis ⟨0, by omega⟩)) k
    rw [mul_basis_apply, basis_mul_apply] at e
    have hl : ∑ i, tensor p F i ⟨0, by omega⟩ k * x i = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [tensor]
    have hr : ∑ j', tensor p F ⟨0, by omega⟩ j' k * x j' = (j : F) * x j := by
      rw [Finset.sum_eq_single j (fun j' _ hj' => by
          simp only [tensor, mul_eq_zero, ite_eq_right_iff]
          left
          intro h
          exact absurd (Fin.ext (by simp only [k] at h; omega)) hj') (by simp)]
      congr 1
      unfold tensor
      split_ifs with h
      · rfl
      · exact absurd (by simp only [k]; omega) h
    rw [hl, hr] at e
    have hjF : ((j : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt hj j.isLt
    exact (mul_eq_zero.mp e.symm).resolve_left hjF
  have hzero : x ⟨0, by omega⟩ = 0 := by
    have e := congrFun (hc (StructAlg.basis ⟨1, hp⟩)) ⟨0, by omega⟩
    rw [mul_basis_apply, basis_mul_apply] at e
    have hl : ∑ i, tensor p F i ⟨1, hp⟩ ⟨0, by omega⟩ * x i = x ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by
          simp only [tensor, mul_eq_zero, ite_eq_right_iff]
          left
          intro h
          exact absurd (Fin.ext (by simp at h ⊢; omega)) hi) (by simp)]
      simp [tensor]
    have hr : ∑ j, tensor p F ⟨1, hp⟩ j ⟨0, by omega⟩ * x j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hT : tensor p F ⟨1, hp⟩ j ⟨0, by omega⟩ = 0 := by
          unfold tensor
          split_ifs with h
          · have hj : (j : ℕ) = 0 := by simp only at h; omega
            simp [hj]
          · rfl
        rw [hT, zero_mul]
    rw [hl, hr] at e
    exact e
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.zero_apply]
  by_cases hk : (k : ℕ) = 0
  · have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]
    exact hzero
  · exact hpos k (Nat.pos_of_ne_zero hk)

end OpenTanuki.Phase1.DifferentiationNovikovAlgebras
