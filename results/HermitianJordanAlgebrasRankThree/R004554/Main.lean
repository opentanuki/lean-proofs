import Catalogue.HermitianJordanAlgebrasRankThree
import Catalogue.RankHelpers.BilinearQuantities
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Tensor.Substitution
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Real.Basic

namespace HermitianJordanAlgebrasRankThree.R004554
open OpenTanuki Catalogue HermitianJordanAlgebrasRankThree

theorem cdSign_zero_right : ∀ n i, cdSign n i 0 = 1
  | 0, _ => rfl
  | n + 1, i => by
    unfold cdSign
    have h0 : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n
    by_cases hi : i < 2 ^ n
    · simp [hi, h0, cdSign_zero_right n i]
    · simp [hi, h0, cdSign_zero_right n (i - 2 ^ n)]

theorem cdSign_zero_left : ∀ n j, cdSign n 0 j = 1
  | 0, _ => rfl
  | n + 1, j => by
    unfold cdSign
    have h0 : (0 : ℕ) < 2 ^ n := Nat.two_pow_pos n
    by_cases hj : j < 2 ^ n
    · simp [hj, h0, cdSign_zero_left n j]
    · simp [hj, h0, cdSign_zero_right n (j - 2 ^ n)]

theorem xor_eq_zero {u v : ℕ} (h : u ^^^ v = 0) : u = v := by
  have := congrArg (u ^^^ ·) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
  exact this.symm

variable {m : ℕ} {K : Type*} [Field K]

/-- The unit `e_0` of `A` as a coordinate vector. -/
def d0 (m : ℕ) (K : Type*) [Field K] : Fin m → K := fun u => if (u : ℕ) = 0 then 1 else 0

/-- The basis vector `e_u` of `A` as a coordinate vector. -/
def dl (K : Type*) [Field K] (u : Fin m) : Fin m → K := fun v => if v = u then 1 else 0

theorem cdMul_zero_left (b : Fin m → K) : cdMul m K 0 b = 0 := by
  funext k; simp [cdMul]

theorem cdMul_zero_right (a : Fin m → K) : cdMul m K a 0 = 0 := by
  funext k; simp [cdMul]

theorem cdMul_d0_left (b : Fin m → K) : cdMul m K (d0 m K) b = b := by
  funext k
  unfold cdMul d0
  rw [Finset.sum_eq_single_of_mem (⟨0, Nat.zero_lt_of_lt k.2⟩ : Fin m) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [cdSign_zero_left]
    · intro j _ hjk
      have : ¬((j : ℕ) = k) := fun h => hjk (Fin.ext h)
      simp [this]
  · intro i _ hi
    have : ¬((i : ℕ) = 0) := fun h => hi (Fin.ext h)
    simp [this]

theorem cdMul_d0_right (a : Fin m → K) : cdMul m K a (d0 m K) = a := by
  funext k
  unfold cdMul d0
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (⟨0, Nat.zero_lt_of_lt k.2⟩ : Fin m) (Finset.mem_univ _)]
    · simp [cdSign_zero_right]
    · intro j _ hj
      have : ¬((j : ℕ) = 0) := fun h => hj (Fin.ext h)
      simp [this]
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · have : ¬((i : ℕ) ^^^ (j : ℕ) = k) := by
        rw [hj, Nat.xor_zero]; exact fun h => hik (Fin.ext h)
      simp [this]
    · simp [hj]

theorem cdMul_supp (a b : Fin m → K) (u v : Fin m) (ha : ∀ i, i ≠ u → a i = 0)
    (hb : ∀ j, j ≠ v → b j = 0) (k : Fin m) (hk : (u : ℕ) ^^^ (v : ℕ) ≠ k) :
    cdMul m K a b k = 0 := by
  unfold cdMul
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · by_cases hi : i = u
    · by_cases hj : j = v
      · subst hi hj; exact absurd h hk
      · rw [hb j hj, mul_zero]
    · rw [ha i hi, mul_zero, zero_mul]
  · rfl

theorem dl_supp (u : Fin m) : ∀ i, i ≠ u → dl K u i = 0 := by
  intro i hi; simp [dl, hi]

theorem cdConj_dl_supp (u : Fin m) : ∀ i, i ≠ u → cdConj m K (dl K u) i = 0 := by
  intro i hi; simp [cdConj, dl, hi]

theorem cdConj_zero : cdConj m K 0 = 0 := by
  funext k; simp [cdConj]

/-- The index of the diagonal basis matrix `E_ii`. -/
def dg (m : ℕ) (i : Fin 3) : Fin (3 + 3 * m) := ⟨i, by omega⟩

theorem od_lt (p : Fin 3) (u : Fin m) : 3 + (p : ℕ) * m + u < 3 + 3 * m := by
  have hp : (p : ℕ) * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
  have := u.2
  omega

/-- The index of the basis matrix with `e_u` at the position `p`. -/
def od (p : Fin 3) (u : Fin m) : Fin (3 + 3 * m) := ⟨3 + (p : ℕ) * m + u, od_lt p u⟩

theorem idx_inj {q p u v : ℕ} (hu : u < m) (hv : v < m) (h : q * m + u = p * m + v) :
    q = p ∧ u = v := by
  rcases lt_trichotomy q p with hqp | rfl | hqp
  · have : (q + 1) * m ≤ p * m := Nat.mul_le_mul_right m hqp
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have : (p + 1) * m ≤ q * m := Nat.mul_le_mul_right m hqp
    rw [Nat.succ_mul] at this
    omega

theorem coordAt_single (a : Fin (3 + 3 * m)) (k : ℕ) :
    coordAt (Pi.single a (1 : K)) k = if k = (a : ℕ) then 1 else 0 := by
  unfold coordAt
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, ite_eq_right_iff]; exact fun h => absurd (by rw [← h]) h2
  · exact absurd (h2 ▸ a.2) h1
  · rfl

theorem entry_dg (i0 i j : Fin 3) :
    entry m K (Pi.single (dg m i0) 1) i j = if i = j ∧ i = i0 then d0 m K else 0 := by
  unfold entry
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i0
    · subst hi; funext u; simp [coordAt_single, dg, d0]
    · have : ¬((i : ℕ) = i0) := fun h => hi (Fin.ext h)
      funext u; simp [coordAt_single, dg, this, hi]
  · have hne : ∀ u : ℕ, ¬(3 + ((i : ℕ) + j - 1) * m + u = ((dg m i0 : Fin (3 + 3 * m)) : ℕ)) := by
      intro u h; simp [dg] at h; omega
    have h0 : (fun u : Fin m => coordAt (Pi.single (dg m i0) (1 : K))
        (3 + ((i : ℕ) + j - 1) * m + u)) = 0 := by
      funext u; simp [coordAt_single, hne]
    simp only [hij, false_and, ite_false]
    rw [h0, cdConj_zero]
    simp

theorem entry_od (p : Fin 3) (u : Fin m) (i j : Fin 3) :
    entry m K (Pi.single (od p u) 1) i j =
      if i < j ∧ (i : ℕ) + j - 1 = p then dl K u
      else if j < i ∧ (i : ℕ) + j - 1 = p then cdConj m K (dl K u) else 0 := by
  have key : ∀ v : Fin m, (3 + ((i : ℕ) + j - 1) * m + v = ((od p u : Fin (3 + 3 * m)) : ℕ)) ↔
      ((i : ℕ) + j - 1 = p ∧ v = u) := by
    intro v
    simp only [od]
    constructor
    · intro h
      have := idx_inj v.2 u.2 (by omega : ((i : ℕ) + j - 1) * m + v = (p : ℕ) * m + u)
      exact ⟨this.1, Fin.ext this.2⟩
    · rintro ⟨h1, rfl⟩; rw [h1]
  unfold entry
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (i < i) := lt_irrefl _
    simp only [ite_true, h1, false_and, ite_false]
    funext v
    have : ¬((i : ℕ) = ((od p u : Fin (3 + 3 * m)) : ℕ)) := by simp [od]; omega
    simp [coordAt_single, this]
  · have A : (fun v : Fin m => coordAt (Pi.single (od p u) (1 : K))
        (3 + ((i : ℕ) + j - 1) * m + v)) = if (i : ℕ) + j - 1 = p then dl K u else 0 := by
      funext v
      rw [coordAt_single]; simp only [key]
      by_cases hp : (i : ℕ) + j - 1 = p
      · simp [hp, dl]
      · simp [hp]
    simp only [hij, ite_false]
    rw [A]
    by_cases hp : (i : ℕ) + j - 1 = p
    · by_cases hlt : i < j
      · simp [hp, hlt]
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        simp [hp, hlt, hgt]
    · simp [hp, cdConj_zero]

theorem jordanCoords_comm (x y : Fin (3 + 3 * m) → K) :
    jordanCoords m K x y = jordanCoords m K y x := by
  unfold jordanCoords
  congr 1
  funext i k u
  ring

theorem coord_congr (Z Z' : Fin 3 → Fin 3 → Fin m → K)
    (hup : ∀ i j : Fin 3, (i : ℕ) < j → Z i j = Z' i j)
    (hd : ∀ i : Fin 3, coordAt (Z i i) 0 = coordAt (Z' i i) 0) : coord m K Z = coord m K Z' := by
  funext c
  unfold coord
  split_ifs with h
  · exact hd ⟨c, h⟩
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hh
    · rw [hup i j hh.1]
    · rfl

theorem coord_zero : coord m K (fun _ _ _ => 0) = 0 := by
  funext c
  unfold coord coordAt
  split_ifs <;> simp

theorem matMul_dg_left (i0 : Fin 3) (Y : Fin 3 → Fin 3 → Fin m → K) (i k : Fin 3) :
    matMul m K (entry m K (Pi.single (dg m i0) 1)) Y i k = if i = i0 then Y i0 k else 0 := by
  unfold matMul
  simp only [entry_dg]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : i = i0
    · subst h; simp [cdMul_d0_left]
    · simp [h, cdMul_zero_left]
  · intro l _ hl
    simp [Ne.symm hl, cdMul_zero_left]

theorem matMul_dg_right (i0 : Fin 3) (Y : Fin 3 → Fin 3 → Fin m → K) (i k : Fin 3) :
    matMul m K Y (entry m K (Pi.single (dg m i0) 1)) i k = if k = i0 then Y i i0 else 0 := by
  unfold matMul
  simp only [entry_dg]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · by_cases h : k = i0
    · subst h; simp [cdMul_d0_right]
    · simp [h, cdMul_zero_right]
  · intro l _ hl
    simp [hl, cdMul_zero_right]

/-- The positions `(1,2), (1,3), (2,3)` as pairs `lo p < hi p` of indices. -/
def lo : Fin 3 → Fin 3 := ![0, 0, 1]
def hi : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Fact A: `E_ii ∘ E_jj = 0` for `i ≠ j`. -/
theorem fact_A (i0 j0 : Fin 3) (h : i0 ≠ j0) :
    jordanCoords m K (Pi.single (dg m i0) 1) (Pi.single (dg m j0) 1) = 0 := by
  have hh : ∀ i : Fin 3, (i = i0 ∧ i = j0) ↔ False := fun i =>
    ⟨fun ⟨a, b⟩ => h (a ▸ b), False.elim⟩
  have hh' : ∀ i : Fin 3, (i = j0 ∧ i = i0) ↔ False := fun i =>
    ⟨fun ⟨a, b⟩ => h (b ▸ a), False.elim⟩
  unfold jordanCoords
  rw [← coord_zero (m := m) (K := K)]
  apply coord_congr
  · intro i k _
    funext v
    simp only [matMul_dg_right, entry_dg, hh, hh']
    simp
  · intro i
    simp only [matMul_dg_right, entry_dg, hh, hh']
    simp

theorem entry_od_out (p : Fin 3) (u : Fin m) (k0 : Fin 3) (h1 : k0 ≠ lo p) (h2 : k0 ≠ hi p)
    (b : Fin 3) : entry m K (Pi.single (od p u) 1) k0 b = 0 ∧
      entry m K (Pi.single (od p u) 1) b k0 = 0 := by
  rw [entry_od, entry_od]
  fin_cases p <;> fin_cases k0 <;> fin_cases b <;> simp_all [lo, hi]

/-- Fact B: `E_kk ∘ F = 0` for an off-diagonal `F` at a position not containing `k`. -/
theorem fact_B (p : Fin 3) (u : Fin m) (k0 : Fin 3) (h1 : k0 ≠ lo p) (h2 : k0 ≠ hi p) :
    jordanCoords m K (Pi.single (dg m k0) 1) (Pi.single (od p u) 1) = 0 := by
  unfold jordanCoords
  rw [← coord_zero (m := m) (K := K)]
  have hz := entry_od_out (K := K) p u k0 h1 h2
  apply coord_congr
  · intro i k _
    funext v
    simp only [matMul_dg_left, matMul_dg_right]
    split_ifs <;> simp [(hz _).1, (hz _).2]
  · intro i
    simp only [matMul_dg_left, matMul_dg_right]
    split_ifs <;> simp [(hz _).1, (hz _).2, coordAt]

/-- Fact C: `E_ii ∘ F = E_jj ∘ F` for an off-diagonal `F` at the position `(i, j)`. -/
theorem fact_C (p : Fin 3) (u : Fin m) :
    jordanCoords m K (Pi.single (dg m (hi p)) 1) (Pi.single (od p u) 1) =
      jordanCoords m K (Pi.single (dg m (lo p)) 1) (Pi.single (od p u) 1) := by
  unfold jordanCoords
  apply coord_congr
  · intro i k hik
    funext v
    simp only [matMul_dg_left, matMul_dg_right, entry_od]
    fin_cases p <;> fin_cases i <;> fin_cases k <;> simp_all [lo, hi]
  · intro i
    simp only [matMul_dg_left, matMul_dg_right, entry_od]
    fin_cases p <;> fin_cases i <;> simp [lo, hi]

theorem cd_zero_index (u v : Fin m) (huv : u ≠ v) (h : 0 < m) :
    cdMul m K (dl K u) (cdConj m K (dl K v)) ⟨0, h⟩ = 0 ∧
      cdMul m K (cdConj m K (dl K u)) (dl K v) ⟨0, h⟩ = 0 := by
  have hx : (u : ℕ) ^^^ (v : ℕ) ≠ ((⟨0, h⟩ : Fin m) : ℕ) := fun hh =>
    huv (Fin.ext (xor_eq_zero hh))
  exact ⟨cdMul_supp _ _ u v (dl_supp u) (cdConj_dl_supp v) _ hx,
    cdMul_supp _ _ u v (cdConj_dl_supp u) (dl_supp v) _ hx⟩

/-- Fact D: `F_p(u) ∘ F_p(v) = 0` for `u ≠ v`. -/
theorem fact_D (p : Fin 3) (u v : Fin m) (huv : u ≠ v) :
    jordanCoords m K (Pi.single (od p u) 1) (Pi.single (od p v) 1) = 0 := by
  unfold jordanCoords
  rw [← coord_zero (m := m) (K := K)]
  apply coord_congr
  · intro i k hik
    funext w
    simp only [matMul, entry_od, Finset.sum_apply, Fin.sum_univ_three]
    fin_cases p <;> fin_cases i <;> fin_cases k <;>
      simp_all [cdMul_zero_left, cdMul_zero_right]
  · intro i
    have h1 := cd_zero_index (K := K) u v huv
    have h2 := cd_zero_index (K := K) v u (Ne.symm huv)
    unfold coordAt
    split_ifs with hm
    · simp only [matMul, entry_od, Finset.sum_apply, Fin.sum_univ_three]
      fin_cases p <;> fin_cases i <;>
        simp [cdMul_zero_right, (h1 hm).1, (h1 hm).2, (h2 hm).1, (h2 hm).2]
    · rfl

theorem decode (a : Fin (3 + 3 * m)) (ha : ¬ (a : ℕ) < 3) : ∃ p u, a = od (m := m) p u := by
  have hm : 0 < m := by have := a.2; omega
  refine ⟨⟨((a : ℕ) - 3) / m, ?_⟩, ⟨((a : ℕ) - 3) % m, Nat.mod_lt _ hm⟩, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hm]; have := a.2; omega
  · apply Fin.ext
    simp only [od]
    have := Nat.div_add_mod' ((a : ℕ) - 3) m
    omega

theorem od_inj {p q : Fin 3} {u v : Fin m} (h : od p u = od q v) : p = q ∧ u = v := by
  have h' : (p : ℕ) * m + u = (q : ℕ) * m + v := by
    have := congrArg Fin.val h; simp only [od] at this; omega
  have := idx_inj u.2 v.2 h'
  exact ⟨Fin.ext this.1, Fin.ext this.2⟩

theorem od_val (p : Fin 3) (u : Fin m) : ¬ ((od p u : Fin (3 + 3 * m)) : ℕ) < 3 := by
  show ¬ (3 + (p : ℕ) * m + u < 3)
  omega

theorem dg_inj {i j : Fin 3} (h : dg m i = dg m j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa [dg] using this)

/-- The six ordered pairs of distinct positions. -/
def pr : Fin 6 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

theorem exists_pr (p q : Fin 3) (h : p ≠ q) : ∃ r, pr r = (p, q) := by
  fin_cases p <;> fin_cases q
  all_goals first
    | exact absurd rfl h
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩

/-- The structure tensor of `H_3(A)`. -/
abbrev T (m : ℕ) (K : Type*) [Field K] := HermitianJordanAlgebrasRankThree.tensor m K

theorem T_apply (a b c : Fin (3 + 3 * m)) :
    T m K a b c = jordanCoords m K (Pi.single a 1) (Pi.single b 1) c := rfl

/-- The products of two diagonal or two off-diagonal basis matrices. -/
def T1 (m : ℕ) (K : Type*) [Field K] : Tensor (3 + 3 * m) (3 + 3 * m) (3 + 3 * m) K :=
  fun a b c => if ((a : ℕ) < 3 ↔ (b : ℕ) < 3) then T m K a b c else 0

/-- The products of a diagonal and an off-diagonal basis matrix. -/
def T2 (m : ℕ) (K : Type*) [Field K] : Tensor (3 + 3 * m) (3 + 3 * m) (3 + 3 * m) K :=
  fun a b c => if (a : ℕ) < 3 ∧ ¬ (b : ℕ) < 3 then T m K a b c else 0

/-- The products of an off-diagonal and a diagonal basis matrix. -/
def T3 (m : ℕ) (K : Type*) [Field K] : Tensor (3 + 3 * m) (3 + 3 * m) (3 + 3 * m) K :=
  fun a b c => if ¬ (a : ℕ) < 3 ∧ (b : ℕ) < 3 then T m K a b c else 0

theorem T_split : T m K = T1 m K + T2 m K + T3 m K := by
  funext a b c
  simp only [Pi.add_apply, T1, T2, T3]
  by_cases ha : (a : ℕ) < 3 <;> by_cases hb : (b : ℕ) < 3 <;> simp [ha, hb]

theorem rank_T1 : tensorRank (T1 m K) ≤ 3 + (3 * m + 6 * m * m) := by
  let g : Fin 3 ⊕ (Fin 3 × Fin m) ⊕ (Fin 6 × Fin m × Fin m) →
      Fin (3 + 3 * m) × Fin (3 + 3 * m) :=
    Sum.elim (fun i => (dg m i, dg m i)) (Sum.elim (fun x => (od x.1 x.2, od x.1 x.2))
      (fun x => (od (pr x.1).1 x.2.1, od (pr x.1).2 x.2.2)))
  have hcard : Fintype.card (Fin 3 ⊕ (Fin 3 × Fin m) ⊕ (Fin 6 × Fin m × Fin m)) =
      3 + (3 * m + 6 * m * m) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcard]
  refine Phase1.tensorRank_le_card_of_support _ g fun a b c h => ?_
  unfold T1 at h
  split_ifs at h with hab
  · by_cases ha : (a : ℕ) < 3
    · have hb := hab.mp ha
      by_cases e : (⟨a, ha⟩ : Fin 3) = ⟨b, hb⟩
      · refine ⟨Sum.inl ⟨a, ha⟩, ?_⟩
        have e' : (a : ℕ) = b := Fin.mk.inj_iff.mp e
        simp only [g, Sum.elim_inl, Prod.mk.injEq]
        exact ⟨Fin.ext rfl, Fin.ext e'⟩
      · exfalso
        apply h
        have ea : a = dg m ⟨a, ha⟩ := Fin.ext rfl
        have eb : b = dg m ⟨b, hb⟩ := Fin.ext rfl
        rw [T_apply, ea, eb, fact_A _ _ e]
        rfl
    · have hb : ¬ (b : ℕ) < 3 := fun hb => ha (hab.mpr hb)
      obtain ⟨p, u, rfl⟩ := decode a ha
      obtain ⟨q, v, rfl⟩ := decode b hb
      by_cases hpq : p = q
      · subst hpq
        by_cases huv : u = v
        · subst huv
          exact ⟨Sum.inr (Sum.inl (p, u)), rfl⟩
        · exfalso
          apply h
          rw [T_apply, fact_D _ _ _ huv]
          rfl
      · obtain ⟨r, hr⟩ := exists_pr p q hpq
        refine ⟨Sum.inr (Sum.inr (r, u, v)), ?_⟩
        simp only [g, Sum.elim_inr, hr]
  · exact absurd rfl h

/-- The indicator of the two diagonal indices of the position `p`. -/
def alpha (m : ℕ) (K : Type*) [Field K] (p : Fin 3) : Fin (3 + 3 * m) → K :=
  fun a => if a = dg m (lo p) ∨ a = dg m (hi p) then 1 else 0

theorem T_dg_od (k q : Fin 3) (v : Fin m) (c : Fin (3 + 3 * m)) :
    T m K (dg m k) (od q v) c = alpha m K q (dg m k) * T m K (dg m (lo q)) (od q v) c := by
  unfold alpha
  by_cases h1 : k = lo q
  · subst h1; simp
  · by_cases h2 : k = hi q
    · subst h2
      rw [T_apply, T_apply, fact_C]
      simp
    · have hn : ¬(dg m k = dg m (lo q) ∨ dg m k = dg m (hi q)) := by
        rintro (h | h)
        · exact h1 (dg_inj h)
        · exact h2 (dg_inj h)
      rw [T_apply, fact_B q v k h1 h2]
      simp [hn]

theorem alpha_out (p : Fin 3) (a : Fin (3 + 3 * m)) (ha : ¬ (a : ℕ) < 3) : alpha m K p a = 0 := by
  unfold alpha
  have : ¬(a = dg m (lo p) ∨ a = dg m (hi p)) := by
    rintro (h | h) <;> (subst h; simp [dg] at ha)
  simp [this]

theorem rank_T2 : tensorRank (T2 m K) ≤ 3 * m := by
  have hc : (Finset.univ : Finset (Fin 3 × Fin m)).card = 3 * m := by simp
  refine le_trans ?_ hc.le
  rw [tensorRank_le_iff]
  refine hasDecomposition_of_finsetSum _ (fun x => alpha m K x.1)
    (fun x => Pi.single (od x.1 x.2) 1) (fun x c => T m K (dg m (lo x.1)) (od x.1 x.2) c) ?_
  funext a b c
  simp only [Finset.sum_apply, Tensor.pure, T2]
  by_cases ha : (a : ℕ) < 3
  · by_cases hb : (b : ℕ) < 3
    · simp only [ha, hb, not_true_eq_false, and_false, ite_false]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      have : b ≠ od x.1 x.2 := fun h => od_val x.1 x.2 (h ▸ hb)
      simp [this]
    · obtain ⟨q, v, rfl⟩ := decode b hb
      have ea : a = dg m ⟨a, ha⟩ := Fin.ext rfl
      simp only [ha, hb, not_false_eq_true, and_self, ite_true]
      rw [Finset.sum_eq_single_of_mem (q, v) (Finset.mem_univ _)]
      · rw [ea, T_dg_od]
        simp
      · intro x _ hx
        have : od q v ≠ od x.1 x.2 := fun h => hx (by
          obtain ⟨h1, h2⟩ := od_inj h; exact Prod.ext h1.symm h2.symm)
        simp [this]
  · simp only [ha, false_and, ite_false]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [alpha_out x.1 a ha]

theorem rank_T3 : tensorRank (T3 m K) ≤ 3 * m := by
  have hc : (Finset.univ : Finset (Fin 3 × Fin m)).card = 3 * m := by simp
  refine le_trans ?_ hc.le
  rw [tensorRank_le_iff]
  refine hasDecomposition_of_finsetSum _ (fun x => Pi.single (od x.1 x.2) 1)
    (fun x => alpha m K x.1) (fun x c => T m K (dg m (lo x.1)) (od x.1 x.2) c) ?_
  funext a b c
  simp only [Finset.sum_apply, Tensor.pure, T3]
  by_cases hb : (b : ℕ) < 3
  · by_cases ha : (a : ℕ) < 3
    · simp only [ha, hb, not_true_eq_false, false_and, ite_false]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      have : a ≠ od x.1 x.2 := fun h => od_val x.1 x.2 (h ▸ ha)
      simp [this]
    · obtain ⟨q, v, rfl⟩ := decode a ha
      have eb : b = dg m ⟨b, hb⟩ := Fin.ext rfl
      simp only [ha, hb, not_false_eq_true, and_self, ite_true]
      rw [Finset.sum_eq_single_of_mem (q, v) (Finset.mem_univ _)]
      · rw [eb, T_apply, jordanCoords_comm, ← T_apply, T_dg_od]
        simp
      · intro x _ hx
        have : od q v ≠ od x.1 x.2 := fun h => hx (by
          obtain ⟨h1, h2⟩ := od_inj h; exact Prod.ext h1.symm h2.symm)
        simp [this]
  · simp only [hb, and_false, ite_false]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [alpha_out x.1 b hb]

theorem main (m : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.hermitianRankThreeJordanProduct m ℝ) ≤ (3 + 9 * m + 6 * m ^ 2) := by
  unfold hermitianRankThreeJordanProduct
  rw [Phase1.bilinearBorderRank_structAlg]
  refine (borderRank_le_tensorRank _).trans ?_
  have h := tensorRank_add_le (T1 m ℝ + T2 m ℝ) (T3 m ℝ)
  have h' := tensorRank_add_le (T1 m ℝ) (T2 m ℝ)
  have e : HermitianJordanAlgebrasRankThree.tensor m ℝ = T1 m ℝ + T2 m ℝ + T3 m ℝ := T_split
  rw [e]
  have h1 := rank_T1 (m := m) (K := ℝ)
  have h2 := rank_T2 (m := m) (K := ℝ)
  have h3 := rank_T3 (m := m) (K := ℝ)
  nlinarith

end HermitianJordanAlgebrasRankThree.R004554