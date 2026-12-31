import Catalogue.IncidenceAlgebrasPreorders
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Bilinear.NaiveBounds
import Mathlib.Basic.Complex.Basic

namespace IncidenceAlgebrasPreorders.R004349
open OpenTanuki Catalogue

section Incidence

variable {N : ℕ} {P : Fin N → Fin N → Prop} [DecidableRel P]

/-- The chains `i ⪯ j ⪯ l` of a relation on `Fin N`. -/
def chains (P : Fin N → Fin N → Prop) [DecidableRel P] : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun p => P p.1 p.2.1 ∧ P p.2.1 p.2.2

/-- The entry `x i j` of an element of the incidence algebra, as a linear form. -/
def entry (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F]
    (i j : Fin N) : IncidenceAlgebrasPreorders N P hrefl htrans F →ₗ[F] F where
  toFun x := (x : Matrix (Fin N) (Fin N) F) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix unit `E_il` when `i ⪯ l`, and zero otherwise. -/
noncomputable def unitE (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (F : Type*) [Field F] (i l : Fin N) : IncidenceAlgebrasPreorders N P hrefl htrans F :=
  if h : P i l then
    ⟨Matrix.single i l 1, fun a b hab => by
      rw [Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd h hab⟩
  else 0

theorem entry_apply (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (F : Type*) [Field F] (i j : Fin N) (x : IncidenceAlgebrasPreorders N P hrefl htrans F) :
    entry hrefl htrans F i j x = (x : Matrix (Fin N) (Fin N) F) i j := rfl

theorem coe_unitE (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (F : Type*) [Field F] {i l : Fin N} (h : P i l) :
    ((unitE hrefl htrans F i l : IncidenceAlgebrasPreorders N P hrefl htrans F) :
      Matrix (Fin N) (Fin N) F) = Matrix.single i l 1 := by
  simp [unitE, h]

/-- The product of the incidence algebra as one product of entries for each chain
`i ⪯ j ⪯ l`: `xy = ∑ x_ij y_jl E_il`. -/
theorem mul_eq_sum (hrefl : ∀ i, P i i) (htrans : ∀ i j k, P i j → P j k → P i k)
    (F : Type*) [Field F] (x y : IncidenceAlgebrasPreorders N P hrefl htrans F) :
    LinearMap.mul F (IncidenceAlgebrasPreorders N P hrefl htrans F) x y =
      ∑ p ∈ chains P, (entry hrefl htrans F p.1 p.2.1 x * entry hrefl htrans F p.2.1 p.2.2 y) •
        unitE hrefl htrans F p.1 p.2.2 := by
  rw [LinearMap.mul_apply']
  apply Subtype.ext
  ext a b
  rw [Subalgebra.coe_mul, Matrix.mul_apply]
  rw [show ((∑ p ∈ chains P, (entry hrefl htrans F p.1 p.2.1 x *
      entry hrefl htrans F p.2.1 p.2.2 y) • unitE hrefl htrans F p.1 p.2.2 :
        IncidenceAlgebrasPreorders N P hrefl htrans F) : Matrix (Fin N) (Fin N) F) a b =
      ∑ p ∈ chains P, (entry hrefl htrans F p.1 p.2.1 x * entry hrefl htrans F p.2.1 p.2.2 y) *
        ((unitE hrefl htrans F p.1 p.2.2 : IncidenceAlgebrasPreorders N P hrefl htrans F) :
          Matrix (Fin N) (Fin N) F) a b by
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    rfl]
  have h1 : ∑ p ∈ chains P, (entry hrefl htrans F p.1 p.2.1 x *
      entry hrefl htrans F p.2.1 p.2.2 y) *
        ((unitE hrefl htrans F p.1 p.2.2 : IncidenceAlgebrasPreorders N P hrefl htrans F) :
          Matrix (Fin N) (Fin N) F) a b =
      ∑ p ∈ (chains P).filter (fun p => p.1 = a ∧ p.2.2 = b),
        (x : Matrix (Fin N) (Fin N) F) p.1 p.2.1 * (y : Matrix (Fin N) (Fin N) F) p.2.1 p.2.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    rw [coe_unitE hrefl htrans F (htrans _ _ _ hp'.1 hp'.2), Matrix.single_apply]
    split_ifs <;> simp [entry_apply]
  have h2 : ∑ p ∈ (chains P).filter (fun p => p.1 = a ∧ p.2.2 = b),
        (x : Matrix (Fin N) (Fin N) F) p.1 p.2.1 * (y : Matrix (Fin N) (Fin N) F) p.2.1 p.2.2 =
      ∑ k ∈ Finset.univ.filter (fun k => P a k ∧ P k b),
        (x : Matrix (Fin N) (Fin N) F) a k * (y : Matrix (Fin N) (Fin N) F) k b := by
    refine Finset.sum_nbij' (fun p => p.2.1) (fun k => (a, k, b)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j, l⟩ hp
      simp only [chains, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hij, rfl, rfl⟩ := hp
      exact hij
    · intro k hk
      simp only [chains, Finset.mem_filter, Finset.mem_univ, true_and, and_self, and_true] at hk ⊢
      exact hk
    · rintro ⟨i, j, l⟩ hp
      simp only [chains, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨_, rfl, rfl⟩ := hp
      rfl
    · intro k _
      rfl
    · rintro ⟨i, j, l⟩ hp
      simp only [chains, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨_, rfl, rfl⟩ := hp
      rfl
  have h3 : ∑ k ∈ Finset.univ.filter (fun k => P a k ∧ P k b),
        (x : Matrix (Fin N) (Fin N) F) a k * (y : Matrix (Fin N) (Fin N) F) k b =
      ∑ k, (x : Matrix (Fin N) (Fin N) F) a k * (y : Matrix (Fin N) (Fin N) F) k b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · by_cases hak : P a k
      · have hkb : ¬P k b := fun hkb => h ⟨hak, hkb⟩
        rw [y.2 k b hkb, mul_zero]
      · rw [x.2 a k hak, zero_mul]
  rw [h1, h2, h3]

end Incidence

/-- Inclusion of subsets of `{1, …, n}` written in binary is bitwise. -/
theorem testBit_of_subsetRel {n : ℕ} {S T : Fin (2 ^ n)}
    (h : IncidenceAlgebrasPreorders.subsetRel n S T) (s : ℕ) (hs : (S : ℕ).testBit s = true) :
    (T : ℕ).testBit s = true := by
  unfold IncidenceAlgebrasPreorders.subsetRel at h
  rw [← h, Nat.testBit_or, hs, Bool.true_or]

/-- A number below `2 ^ n` is determined by its first `n` bits. -/
theorem fin_eq_of_testBit {n : ℕ} {A B : Fin (2 ^ n)}
    (h : ∀ s : Fin n, (A : ℕ).testBit s = (B : ℕ).testBit s) : A = B := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h ⟨i, hi⟩
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le A.2 hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le B.2 hle)]

/-- The chains `S ⊆ T ⊆ U` of subsets of `{1, …, n}` number at most `4 ^ n`: each element lies
in none of them, in `U` only, in `T` and `U`, or in all three. -/
theorem card_chains_le (n : ℕ) :
    (chains (IncidenceAlgebrasPreorders.subsetRel n)).card ≤ 4 ^ n := by
  classical
  let X := {b : Bool × Bool × Bool // (b.1 = true → b.2.1 = true) ∧ (b.2.1 = true → b.2.2 = true)}
  have hX : Fintype.card X = 4 := by decide
  let g : {p // p ∈ chains (IncidenceAlgebrasPreorders.subsetRel n)} → (Fin n → X) :=
    fun p s =>
      ⟨((p.1.1 : ℕ).testBit s, (p.1.2.1 : ℕ).testBit s, (p.1.2.2 : ℕ).testBit s),
        ⟨testBit_of_subsetRel (Finset.mem_filter.mp p.2).2.1 s,
          testBit_of_subsetRel (Finset.mem_filter.mp p.2).2.2 s⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨S, T, U⟩, hp⟩ ⟨⟨S', T', U'⟩, hq⟩ h
    have hb : ∀ s : Fin n, (S : ℕ).testBit s = (S' : ℕ).testBit s ∧
        (T : ℕ).testBit s = (T' : ℕ).testBit s ∧ (U : ℕ).testBit s = (U' : ℕ).testBit s := by
      intro s
      have := congrArg (fun f => (f s).1) h
      simpa [g] using this
    have e1 := fin_eq_of_testBit fun s => (hb s).1
    have e2 := fin_eq_of_testBit fun s => (hb s).2.1
    have e3 := fin_eq_of_testBit fun s => (hb s).2.2
    subst e1 e2 e3
    rfl
  have := Fintype.card_le_of_injective g hg
  rwa [Fintype.card_fun, hX, Fintype.card_fin, Fintype.card_coe] at this

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.booleanLatticeIncidenceMultiplication n ℂ) ≤ (4 ^ n) := by
  have _ := h_n
  refine (bilinearBorderRank_le_bilinearRank _).trans ?_
  refine (bilinearRank_le_card_of_eq_sum (chains (IncidenceAlgebrasPreorders.subsetRel n))
    (fun p => entry _ _ ℂ p.1 p.2.1) (fun p => entry _ _ ℂ p.2.1 p.2.2)
    (fun p => unitE _ _ ℂ p.1 p.2.2) fun x y => mul_eq_sum _ _ ℂ x y).trans ?_
  exact card_chains_le n

end IncidenceAlgebrasPreorders.R004349