import OpenTanuki.Algebra.Structure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A finite-dimensional algebra of dimension `n` without zero divisors has
multiplication rank at least `2 * n - 1`. This applies to associative and nonassociative
division algebras. -/

namespace OpenTanuki

open Finset Module

variable {R : Type*} [CommRing R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {n : ℕ}

/-- The structure tensor evaluates to multiplication in basis coordinates. -/
theorem eval_structureTensor (b : Basis (Fin n) R A) (x y : Vec n R) :
    (structureTensor b).eval x y = b.equivFun (b.equivFun.symm x * b.equivFun.symm y) := by
  funext o
  simp only [Tensor.eval, structureTensor_apply, Basis.equivFun_symm_apply, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Basis.equivFun_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (F : Type*) [Field F] (D : Type*) [NonUnitalNonAssocRing D] [Module F D]
  [SMulCommClass F D D] [IsScalarTower F D D] [Module.Finite F D] [NoZeroDivisors D]

/-- De Groote's bound for the multiplication rank of an algebra without zero divisors. -/
theorem two_finrank_sub_one_le_algebraRank : 2 * finrank F D - 1 ≤ algebraRank F D := by
  classical
  let n := finrank F D
  let b := Module.finBasis F D
  rw [algebraRank_eq b, le_tensorRank_iff]
  intro r dec
  change 2 * n - 1 ≤ r
  by_cases hn : n = 0
  · simp [hn]
  let p := min r (n - 1)
  let e : Fin p ↪ Fin r := Fin.castLEEmb (Nat.min_le_left _ _)
  let L : Matrix (Fin p) (Fin n) F := fun i => dec.a (e i)
  have hp : p < n := (Nat.min_le_right _ _).trans_lt (by omega)
  have hker : LinearMap.ker L.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_fin_fun] using hp)
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp hker
  have hkill (i : Fin p) : dot (dec.a (e i)) x = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) i
  let s := (univ.image e)ᶜ
  let W := Submodule.span F (↑(s.image dec.c) : Set (Vec n F))
  have heval (y : Vec n F) : (structureTensor b).eval x y ∈ W := by
    have hsum : (structureTensor b).eval x y =
        ∑ t ∈ s, (dot (dec.a t) x * dot (dec.b t) y) • dec.c t := by
      rw [dec.eval_eq]
      funext o
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sum_compl_add_sum s, add_eq_right]
      refine sum_eq_zero fun t ht => ?_
      have ht' : t ∈ univ.image e := by simpa [s] using ht
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht'
      simp [hkill]
    rw [hsum]
    exact Submodule.sum_mem _ fun t ht =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem dec.c ht))
  let a := b.equivFun.symm x
  have ha : a ≠ 0 := fun h => hx₀ (b.equivFun.symm.injective (h.trans (map_zero _).symm))
  have hsurj : Function.Surjective (LinearMap.mul F D a) := by
    apply LinearMap.injective_iff_surjective.mp
    intro y z hyz
    have hzero : a * (y - z) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact hyz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha)
  have htop : W = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨y, hy⟩ := hsurj (b.equivFun.symm v)
    have hm := heval (b.equivFun y)
    rw [eval_structureTensor, LinearEquiv.symm_apply_apply] at hm
    change b.equivFun (a * y) ∈ W at hm
    rwa [show a * y = b.equivFun.symm v from hy, LinearEquiv.apply_symm_apply] at hm
  have hdim : n ≤ s.card := by
    calc n = finrank F W := by rw [htop, finrank_top, Module.finrank_fin_fun]
      _ ≤ (s.image dec.c).card := finrank_span_finset_le_card _
      _ ≤ s.card := card_image_le
  have hcard : s.card = r - p := by
    dsimp only [s]
    rw [card_compl, card_image_of_injective _ e.injective]
    simp only [card_univ, Fintype.card_fin]
  rw [hcard] at hdim
  omega

end OpenTanuki
