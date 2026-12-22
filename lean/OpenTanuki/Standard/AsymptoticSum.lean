import OpenTanuki.Border.Powers
import OpenTanuki.Standard.BatchedMultiplication
import OpenTanuki.Tensor.FamilySum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Schönhage's asymptotic sum inequality for border rank. The Kronecker
powers of a direct sum are grouped by the multiplicities of their summands.
Each group is a batch of identical matrix multiplications. -/

namespace OpenTanuki

open Finset Filter
open scoped Topology

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {m n p : ι → ℕ}

namespace Tensor

/-- The direct sum of the matrix multiplications with the given dimensions. -/
noncomputable def matMulFamily (m n p : ι → ℕ) :
    Tensor (∑ i, m i * n i) (∑ i, n i * p i) (∑ i, m i * p i) F :=
  directSumFamily (fun i => matMul (m i) (n i) (p i))

private def wordDimension {N : ℕ} (d : ι → ℕ) (w : Fin N → ι) : ℕ := ∏ j, d (w j)

private theorem matMulFamily_kronPow_reindex (m n p : ι → ℕ) (N : ℕ) :
    ∃ f g h, ((matMulFamily (F := F) m n p).kronPow N).reindex f g h =
      matMulFamily (wordDimension m : (Fin N → ι) → ℕ) (wordDimension n) (wordDimension p) := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
    rw [kronPow_zero]
    funext i j o
    obtain ⟨⟨a, i⟩, rfl⟩ := (familyIndex (fun w : Fin 0 → ι =>
      wordDimension m w * wordDimension n w)).surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := (familyIndex (fun w : Fin 0 → ι =>
      wordDimension n w * wordDimension p w)).surjective j
    obtain ⟨⟨c, o⟩, rfl⟩ := (familyIndex (fun w : Fin 0 → ι =>
      wordDimension m w * wordDimension p w)).surjective o
    have hb : b = a := funext fun x => x.elim0
    have hc : c = a := funext fun x => x.elim0
    subst b
    subst c
    simp only [reindex, matMulFamily, directSumFamily_apply]
    change (1 : F) = matMul (wordDimension m a) (wordDimension n a) (wordDimension p a) i j o
    have hs (d : ι → ℕ) : Subsingleton (Fin (wordDimension d a)) := by
      rw [show wordDimension d a = 1 by simp [wordDimension]]
      infer_instance
    unfold matMul
    symm
    apply ite_eq_left
    exact ⟨@Subsingleton.elim _ (hs m) _ _, @Subsingleton.elim _ (hs n) _ _,
      @Subsingleton.elim _ (hs p) _ _⟩
  | succ N ih =>
    let s : (Fin (N + 1) → ι) ≃ (Fin N → ι) × ι :=
      (Fin.snocEquiv (fun _ => ι)).symm.trans (Equiv.prodComm _ _)
    have hs (d : ι → ℕ) (w : Fin (N + 1) → ι) :
        wordDimension d w = wordDimension d (s w).1 * d (s w).2 := by
      simpa [wordDimension, s, Fin.snocEquiv, Fin.init] using Fin.prod_univ_castSucc (fun j => d (w j))
    let U (w : (Fin N → ι) × ι) : Tensor _ _ _ F :=
      (matMul (wordDimension m w.1) (wordDimension n w.1) (wordDimension p w.1)).kron
        (matMul (m w.2) (n w.2) (p w.2))
    let V (w : Fin (N + 1) → ι) : Tensor _ _ _ F :=
      matMul (wordDimension m w) (wordDimension n w) (wordDimension p w)
    have hu (w : Fin (N + 1) → ι) : ∃ f g h, (U (s w)).reindex f g h = V w := by
      dsimp only [U, V]
      rw [hs m w, hs n w, hs p w]
      exact ⟨_, _, _, matMul_kron_reindex _ _ _ _ _ _⟩
    choose f₀ g₀ h₀ he₀ using hu
    obtain ⟨f₁, g₁, h₁, he₁⟩ := directSumFamily_reindex U V s s.injective f₀ g₀ h₀ he₀
    obtain ⟨f₂, g₂, h₂, he₂⟩ := directSumFamily_kron_reindex
      (fun w : Fin N → ι => matMul (wordDimension m w) (wordDimension n w) (wordDimension p w))
      (fun i => (matMul (m i) (n i) (p i) : Tensor _ _ _ F))
    obtain ⟨f₃, g₃, h₃, he₃⟩ := ih
    let T := (matMulFamily (F := F) m n p).kronPow N
    let B := matMulFamily (F := F) m n p
    have he := kron_reindex T B f₃ g₃ h₃ id id id
    rw [he₃, reindex_id] at he
    refine ⟨kronMapIndex f₃ id ∘ f₂ ∘ f₁, kronMapIndex g₃ id ∘ g₂ ∘ g₁,
      kronMapIndex h₃ id ∘ h₂ ∘ h₁, ?_⟩
    change (((T.kron B).reindex _ _ _).reindex f₂ g₂ h₂).reindex f₁ g₁ h₁ = _
    rw [← he]
    dsimp only [B, matMulFamily]
    rw [he₂]
    exact he₁

end Tensor

open Tensor

private noncomputable def wordType {N : ℕ} (w : Fin N → ι) : ι → Fin (N + 1) := by
  classical
  exact fun i => ⟨Fintype.card {j // w j = i}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_le_of_injective Subtype.val (Subtype.val_injective :
      Function.Injective (Subtype.val : {j // w j = i} → Fin N)))⟩

private theorem wordDimension_eq_of_wordType {N : ℕ} (d : ι → ℕ) {u v : Fin N → ι}
    (h : wordType u = wordType v) : wordDimension d u = wordDimension d v := by
  classical
  unfold wordDimension
  rw [← Fintype.prod_fiberwise' u d, ← Fintype.prod_fiberwise' v d]
  apply prod_congr rfl
  intro i _
  simp only [prod_const, card_univ]
  exact congrArg (fun x : Fin (N + 1) => d i ^ x.val) (congrFun h i)

omit [Fintype ι] in
private theorem wordDimension_pos (d : ι → ℕ) (hd : ∀ i, 0 < d i) {N : ℕ} (w : Fin N → ι) :
    0 < wordDimension d w := prod_pos fun _ _ => hd _

private theorem sum_wordType_le_rank (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < p i)
    (N : ℕ) (a : ι → Fin (N + 1)) :
    (∑ w : {w : Fin N → ι // wordType w = a},
      ((wordDimension m w.1 * wordDimension n w.1 * wordDimension p w.1 : ℕ) : ℝ) ^
        (matMulExponent F / 3)) ≤
      tensorRank (matMulFamily (F := F) (wordDimension m : (Fin N → ι) → ℕ)
        (wordDimension n) (wordDimension p)) := by
  classical
  let I := {w : Fin N → ι // wordType w = a}
  by_cases hi : Nonempty I
  · obtain ⟨u⟩ := hi
    have hw (d : ι → ℕ) (w : I) : wordDimension d w.1 = wordDimension d u.1 :=
      wordDimension_eq_of_wordType d (w.2.trans u.2.symm)
    let T (w : Fin N → ι) : Tensor _ _ _ F :=
      matMul (wordDimension m w) (wordDimension n w) (wordDimension p w)
    let U : Tensor _ _ _ F := T u.1
    have he (w : I) : ∃ f g h, (T w.1).reindex f g h = U := by
      dsimp only [T, U]
      rw [hw m w, hw n w, hw p w]
      exact ⟨id, id, id, reindex_id _⟩
    choose f g h hh using he
    obtain ⟨x, y, z, he₁⟩ := directSumFamily_reindex T (fun _ : I => U) Subtype.val Subtype.val_injective f g h hh
    obtain ⟨x', y', z', he₂⟩ := kron_unit_reindex_directSumFamily (ι := I) U
    have hr : tensorRank (batchedMatMul (F := F) (Fintype.card I) (wordDimension m u.1)
        (wordDimension n u.1) (wordDimension p u.1)) ≤ tensorRank (directSumFamily T) := by
      have hr₁ := tensorRank_reindex_le (directSumFamily T) x y z
      have hr₂ := tensorRank_reindex_le (directSumFamily (fun _ : I => U)) x' y' z'
      rw [he₁] at hr₁
      rw [he₂] at hr₂
      exact hr₂.trans hr₁
    calc
      _ = (Fintype.card I : ℝ) *
          ((wordDimension m u.1 * wordDimension n u.1 * wordDimension p u.1 : ℕ) : ℝ) ^
            (matMulExponent F / 3) := by
        simp only [hw m, hw n, hw p, sum_const, card_univ, nsmul_eq_mul]
        congr 1
      _ ≤ _ := (batch_volume_le_tensorRank (F := F) (Fintype.card I) (wordDimension_pos m hm u.1)
        (wordDimension_pos n hn u.1) (wordDimension_pos p hp u.1)).trans (by exact_mod_cast hr)
  · have : IsEmpty I := not_nonempty_iff.mp hi
    change (∑ _w : I, _) ≤ _
    simp

private theorem word_volume_le_rank_pow (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < p i)
    (N : ℕ) :
    (∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ N ≤
      ((N + 1 : ℕ) : ℝ) ^ Fintype.card ι * tensorRank ((matMulFamily (F := F) m n p).kronPow N) := by
  classical
  let V (w : Fin N → ι) :=
    ((wordDimension m w * wordDimension n w * wordDimension p w : ℕ) : ℝ) ^ (matMulExponent F / 3)
  let T := matMulFamily (F := F) (wordDimension m : (Fin N → ι) → ℕ) (wordDimension n) (wordDimension p)
  have hv (w : Fin N → ι) :
      (∏ j, ((m (w j) * n (w j) * p (w j) : ℕ) : ℝ) ^ (matMulExponent F / 3)) = V w := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    simp only [V, wordDimension, ← prod_mul_distrib, Nat.cast_prod]
  obtain ⟨f, g, h, he⟩ := matMulFamily_kronPow_reindex (F := F) m n p N
  have hr : (tensorRank T : ℝ) ≤ tensorRank ((matMulFamily (F := F) m n p).kronPow N) := by
    have hr := tensorRank_reindex_le ((matMulFamily (F := F) m n p).kronPow N) f g h
    rw [he] at hr
    exact_mod_cast hr
  rw [Fintype.sum_pow]
  simp_rw [hv]
  rw [← Fintype.sum_fiberwise wordType V]
  calc
    _ ≤ ∑ _a : ι → Fin (N + 1), (tensorRank T : ℝ) :=
      sum_le_sum fun a _ => sum_wordType_le_rank (F := F) hm hn hp N a
    _ = ((N + 1 : ℕ) : ℝ) ^ Fintype.card ι * tensorRank T := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private theorem le_of_pow_le_polynomial_mul_pow {s t C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (D : ℕ)
    (h : ∀ N : ℕ, 1 ≤ N → s ^ N ≤ C * (N : ℝ) ^ D * t ^ N) : s ≤ t := by
  by_contra! hlt
  have hs' : 0 < s := ht.trans_lt hlt
  have hlim : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ D * (t / s) ^ N)) atTop (𝓝 0) := by
    have hlim := tendsto_pow_const_mul_const_pow_of_lt_one D (div_nonneg ht hs)
      ((div_lt_one hs').mpr hlt)
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hlim
  have hb : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ C * ((N : ℝ) ^ D * (t / s) ^ N) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, le_div_iff₀ (pow_pos hs' _), one_mul]
    exact h N hN
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (ge_of_tendsto hlim hb)

private theorem power_overhead_le (A B N : ℕ) (hN : 1 ≤ N) :
    (N + 1) ^ A * ((3 * N + 1) ^ B * (9 * N ^ 2 + 1) * (9 * N ^ 2 + 2).choose 2) ≤
      (2 ^ A * 4 ^ B * 10 * 11 ^ 2) * N ^ (A + B + 6) := by
  have h₀ : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have h₁ : (N + 1) ^ A ≤ (2 * N) ^ A := Nat.pow_le_pow_left (by omega) _
  have h₂ : (3 * N + 1) ^ B ≤ (4 * N) ^ B := Nat.pow_le_pow_left (by omega) _
  have h₃ : 9 * N ^ 2 + 1 ≤ 10 * N ^ 2 := by omega
  have h₄ : (9 * N ^ 2 + 2).choose 2 ≤ (11 * N ^ 2) ^ 2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.mul_le_mul h₁ (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₃) h₄)).trans_eq ?_
  simp only [mul_pow, pow_add]
  ring

/-- Schönhage's asymptotic sum inequality with a bound on the border rank of the direct sum. -/
theorem BorderRankLE.asymptoticSum {r : ℕ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hp : ∀ i, 0 < p i) (h : BorderRankLE (matMulFamily (F := F) m n p) r) :
    (∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ≤ r := by
  let A := Fintype.card ι
  let B := r * ((∑ i, m i * n i) + ((∑ i, n i * p i) + (∑ i, m i * p i)))
  refine le_of_pow_le_polynomial_mul_pow (sum_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
    (Nat.cast_nonneg _) (C := ((2 ^ A * 4 ^ B * 10 * 11 ^ 2 : ℕ) : ℝ)) (A + B + 6)
    (fun N hN => ?_)
  have hb := h.tensorRank_kronPow_le N
  have hRank := word_volume_le_rank_pow (F := F) hm hn hp N
  exact hRank.trans (by
    have hOverhead := Nat.mul_le_mul (Nat.le_refl ((N + 1) ^ A)) hb
    rw [← Nat.mul_assoc] at hOverhead
    have hFinal := hOverhead.trans (Nat.mul_le_mul_right (r ^ N) (power_overhead_le A B N hN))
    exact_mod_cast hFinal)

/-- The volume contributions of a direct sum of matrix multiplications sum to at most its border rank. -/
theorem asymptoticSum_borderRank (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < p i) :
    (∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ (matMulExponent F / 3)) ≤
      borderRank (matMulFamily (F := F) m n p) :=
  (borderRankLE_borderRank _).asymptoticSum hm hn hp

/-- If at least one block has volume greater than one, Schönhage's `τ` bound gives
`ω ≤ 3 * τ` whenever the sum of the volumes to power `τ` reaches the border-rank bound. -/
theorem BorderRankLE.matMulExponent_le_of_tau {r : ℕ} {τ : ℝ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < p i)
    (h : BorderRankLE (matMulFamily (F := F) m n p) r)
    (hvol : ∃ i, 1 < m i * n i * p i)
    (hτ : (r : ℝ) ≤ ∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ τ) :
    matMulExponent F ≤ 3 * τ := by
  classical
  by_contra! hω
  have hlt : τ < matMulExponent F / 3 := by linarith
  obtain ⟨i, hi⟩ := hvol
  have hsum : (∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ τ) <
      ∑ i, ((m i * n i * p i : ℕ) : ℝ) ^ (matMulExponent F / 3) := by
    apply Finset.sum_lt_sum
    · intro j _
      have hj : 1 ≤ m j * n j * p j := mul_pos (mul_pos (hm j) (hn j)) (hp j)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj) hlt.le
    · exact ⟨i, mem_univ i, (Real.rpow_lt_rpow_left_iff (by exact_mod_cast hi)).2 hlt⟩
  exact (hτ.trans_lt hsum).not_ge (h.asymptoticSum hm hn hp)

end OpenTanuki
