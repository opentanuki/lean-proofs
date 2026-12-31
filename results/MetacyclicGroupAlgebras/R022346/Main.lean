import Catalogue.MetacyclicGroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Over every field the group algebra of a finite group G needs at least 2|G| - k(G) products (Alder-Strassen over the algebraic closure). For the metacyclic group of order 2m with b a b⁻¹ = a^r, counting commuting pairs gives m² + 3m·gcd(m, r - 1) of them, so k(G) = (m + 3 gcd(m, r - 1))/2 by the class equation for commuting pairs. -/

namespace MetacyclicGroupAlgebras.R022346
open OpenTanuki Catalogue MetacyclicGroups

theorem carry_comm {m t : ℕ} (j j' : Fin 2) : carry m 2 t j j' = carry m 2 t j' j := by
  unfold carry; rw [add_comm]

theorem commute_iff {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)]
    (x y : MetacyclicGroups m 2 r t) :
    Commute x y ↔ x.i + (r : ZMod m) ^ (x.j : ℕ) * y.i = y.i + (r : ZMod m) ^ (y.j : ℕ) * x.i := by
  constructor
  · intro h
    have := congrArg MetacyclicGroups.i h.eq
    simp only [mul_i] at this
    rw [carry_comm] at this
    linear_combination this
  · intro h
    show x * y = y * x
    ext
    · simp only [mul_i]; rw [carry_comm]; linear_combination h
    · simp only [mul_j]; rw [add_comm]

theorem card_ker (m r : ℕ) [NeZero m] (hr : (r : ZMod m) ^ 2 = 1) :
    (Finset.univ.filter fun i : ZMod m => ((r : ZMod m) - 1) * i = 0).card = Nat.gcd m (r - 1) := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod m) (r - 1)
  rw [Nat.card_zmod] at h
  rw [← h, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h01 : (0 : ZMod m) = 1 := by simpa using hr
    have : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one h01
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · rw [Nat.cast_sub hr0, Nat.cast_one]

theorem card_commute (m r t : ℕ) [NeZero m] [hr : Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] :
    Nat.card {p : MetacyclicGroups m 2 r t × MetacyclicGroups m 2 r t // Commute p.1 p.2} =
      m * m + 3 * (m * Nat.gcd m (r - 1)) := by
  classical
  have hg := card_ker m r hr.out
  have hshift : ∀ i : ZMod m,
      (Finset.univ.filter fun i' : ZMod m => ((r : ZMod m) - 1) * (i' - i) = 0).card =
        Nat.gcd m (r - 1) := by
    intro i
    rw [← hg]
    refine Finset.card_bij (fun i' _ => i' - i) (fun i' hi' => by simpa using hi')
      (fun a _ b _ h => by simpa using h) (fun c hc => ⟨c + i, by simpa using hc, by ring⟩)
  have e00 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i) ↔ True := by
    intro i i'; simp only [Fin.val_zero, pow_zero, one_mul, iff_true]; ring
  have e01 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * i = 0 := by
    intro i i'; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    constructor <;> intro h <;> linear_combination -h
  have e10 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * i' = 0 := by
    intro i i'; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    constructor <;> intro h <;> linear_combination h
  have e11 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * (i' - i) = 0 := by
    intro i i'; simp only [Fin.val_one, pow_one]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [commute_iff]
  have hre : ∀ g : MetacyclicGroups m 2 r t → ℕ,
      ∑ x, g x = ∑ i : ZMod m, (g ⟨i, 0⟩ + g ⟨i, 1⟩) := by
    intro g
    rw [← Fintype.sum_equiv equivProd.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rfl
  rw [hre]
  simp only [hre, e00, e01, e10, e11, ite_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
  have s1 : (∑ x : ZMod m, if ((r : ZMod m) - 1) * x = 0 then 1 else 0) = Nat.gcd m (r - 1) := by
    rw [← Finset.card_filter]; exact hg
  have s2 : ∀ x : ZMod m, (∑ x_1 : ZMod m, if ((r : ZMod m) - 1) * (x_1 - x) = 0 then 1 else 0) =
      Nat.gcd m (r - 1) := fun x => by rw [← Finset.card_filter]; exact hshift x
  rw [← Finset.mul_sum, s1, Finset.sum_congr rfl fun x _ => s2 x, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

theorem card_G (m r t : ℕ) [NeZero m] : Nat.card (MetacyclicGroups m 2 r t) = m * 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem two_mul_card_conj (m r t : ℕ) [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] :
    2 * Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) = m + 3 * Nat.gcd m (r - 1) := by
  have h := card_comm_eq_card_conjClasses_mul_card (MetacyclicGroups m 2 r t)
  rw [card_commute, card_G] at h
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : m * (m + 3 * Nat.gcd m (r - 1)) = m * (2 * Nat.card (ConjClasses (MetacyclicGroups m 2 r t))) := by
    rw [mul_add, ← mul_assoc, mul_comm m 3, mul_assoc]
    linarith
  exact (Nat.eq_of_mul_eq_mul_left hm this).symm

theorem value_le (m r t : ℕ) [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)]
    (q : ℕ) (hq : 2 * Nat.card (MetacyclicGroups m 2 r t) -
      Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) ≤ q) :
    ((((7 : ℚ) * (m : ℚ)) - ((3 : ℚ) * ((Nat.gcd m (r - 1) : ℕ) : ℚ))) / (2 : ℚ)) ≤ (q : ℚ) := by
  have hk := two_mul_card_conj m r t
  rw [card_G] at hq
  have hg : Nat.gcd m (r - 1) ≤ m := Nat.gcd_le_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hq' : ((2 * (m * 2) - Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) : ℕ) : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast hq
  rw [Nat.cast_sub (by omega)] at hq'
  have hk' : (2 : ℚ) * (Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) : ℚ) =
      (m : ℚ) + 3 * (Nat.gcd m (r - 1) : ℚ) := by exact_mod_cast hk
  push_cast at hq'
  linarith

theorem main (m r t : ℕ) [NeZero m] [NeZero 2] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type) [Field R] :
    ((((7 : ℚ) * (m : ℚ)) - ((3 : ℚ) * ((Nat.gcd m (r - 1) : ℕ) : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.bilinearRank (Catalogue.metacyclicGroupAlgebraMultiplication m 2 r t R) : ℕ) : ℚ) := by
  refine value_le m r t _ ?_
  exact (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (MetacyclicGroups m 2 r t)).trans
    (quadraticComplexity_bilinearPolynomials_le_bilinearRank _)

end MetacyclicGroupAlgebras.R022346