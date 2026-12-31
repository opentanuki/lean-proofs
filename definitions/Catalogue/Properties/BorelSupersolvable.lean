import Catalogue.Properties.BorelSubgroupsOverFiniteFields
import Mathlib.Algebra.CharP.CharAndCard

/-! The Borel subgroups `B_n(p)` over a prime field are supersolvable.

Give the position `(i, j)`, `i < j`, the key `κ(i, j) := (n - 1 - (j - i)) n + i`, so that positions
of larger height `j - i` have smaller keys. For `t ≤ n^2` let `N_t` be the set of unitriangular
matrices whose entries at the positions of key at least `t` vanish. A product `(gh)_{ij} =
∑_k g_{ik} h_{kj}` and a conjugate `(b g b^{-1})_{ij}` only involve entries of `g` at positions
`(k, l)` with `i ≤ k < l ≤ j`, whose keys are larger unless `(k, l) = (i, j)`; so each `N_t` is a
subgroup normal in `B_n(p)`, `N_0 = 1`, and `N_{n^2}` is the unitriangular group. The group
`N_{t+1}` is generated modulo `N_t` by `1 + e_{ab}` for the position `(a, b)` of key `t`, since every
element of `𝔽_p` is an integer. The quotient of `B_n(p)` by the unitriangular group is abelian
(diagonal entries multiply), hence supersolvable, which completes a chain of normal subgroups
with cyclic quotients. -/

namespace Catalogue.Properties.BorelSupersolvable

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix
open Catalogue.BorelSubgroupsOverFiniteFields

variable {n : ℕ} {K : Type} [Field K]

/-- The key `κ(i, j) := (n - 1 - (j - i)) n + i` of a position. -/
def key (n : ℕ) (i j : Fin n) : ℕ := (n - 1 - (j.val - i.val)) * n + i.val

theorem key_lt_key {i j k l : Fin n} (h : l.val - k.val < j.val - i.val) : key n i j < key n k l := by
  unfold key
  have hj : j.val < n := j.isLt
  have hi : i.val < n := i.isLt
  have h1 : n - 1 - (j.val - i.val) + 1 ≤ n - 1 - (l.val - k.val) := by omega
  calc (n - 1 - (j.val - i.val)) * n + i.val < (n - 1 - (j.val - i.val)) * n + n := by omega
    _ = (n - 1 - (j.val - i.val) + 1) * n := by ring
    _ ≤ (n - 1 - (l.val - k.val)) * n := Nat.mul_le_mul_right n h1
    _ ≤ (n - 1 - (l.val - k.val)) * n + k.val := Nat.le_add_right _ _

theorem key_lt (i j : Fin n) : key n i j < n * n := by
  unfold key
  have hi : i.val < n := i.isLt
  calc (n - 1 - (j.val - i.val)) * n + i.val < (n - 1 - (j.val - i.val)) * n + n := by omega
    _ = (n - 1 - (j.val - i.val) + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n (by omega)

theorem key_inj {i j k l : Fin n} (hij : i < j) (hkl : k < l) (h : key n i j = key n k l) :
    i = k ∧ j = l := by
  unfold key at h
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  have e1 := congrArg (· % n) h
  simp only [Nat.mul_add_mod_of_lt hi, Nat.mul_add_mod_of_lt hk] at e1
  have e2 : (n - 1 - (j.val - i.val)) * n = (n - 1 - (l.val - k.val)) * n := by omega
  have e3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) e2
  have hij' : i.val < j.val := hij
  have hkl' : k.val < l.val := hkl
  have hj : j.val < n := j.isLt
  have hl : l.val < n := l.isLt
  exact ⟨Fin.ext e1, Fin.ext (by omega)⟩

/-- The entries of an element of `B_n(K)`. -/
abbrev ent (g : BorelSubgroupsOverFiniteFields n K) (i j : Fin n) : K := g.1.val i j

theorem ent_lower (g : BorelSubgroupsOverFiniteFields n K) {i j : Fin n} (h : j < i) : ent g i j = 0 :=
  (mem_iff n K g.1).1 g.2 h

theorem ent_mul (g h : BorelSubgroupsOverFiniteFields n K) (i j : Fin n) :
    ent (g * h) i j = ∑ k, ent g i k * ent h k j := by
  simp [ent, Matrix.mul_apply]

/-- Membership in `N_t`: unitriangular, with zero entries at the positions of key at least `t`. -/
def InN (t : ℕ) (g : BorelSubgroupsOverFiniteFields n K) : Prop :=
  (∀ i, ent g i i = 1) ∧ ∀ i j, i < j → t ≤ key n i j → ent g i j = 0

theorem inN_one (t : ℕ) : InN t (1 : BorelSubgroupsOverFiniteFields n K) :=
  ⟨fun i => by simp [ent], fun i j hij _ => by simp [ent, hij.ne]⟩

theorem inN_mul {t : ℕ} {g h : BorelSubgroupsOverFiniteFields n K} (hg : InN t g) (hh : InN t h) :
    InN t (g * h) := by
  refine ⟨fun i => by
    have h1 := hg.1 i
    have h2 := hh.1 i
    simp only [ent] at h1 h2 ⊢
    rw [diag_mul, h1, h2, one_mul], fun i j hij ht => ?_⟩
  rw [ent_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [ent_lower g hk, zero_mul]
  · rw [hh.2 k j hij ht, mul_zero]
  · rcases lt_trichotomy k j with hkj | rfl | hkj
    · rw [hg.2 i k hk (ht.trans (key_lt_key (by
        have : i.val < k.val := hk
        have : k.val < j.val := hkj
        omega)).le), zero_mul]
    · rw [hg.2 i k hij ht, zero_mul]
    · rw [ent_lower h hkj, mul_zero]

theorem inN_pow {t : ℕ} {g : BorelSubgroupsOverFiniteFields n K} (hg : InN t g) (m : ℕ) :
    InN t (g ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact inN_one t
  | succ m ih => rw [pow_succ]; exact inN_mul ih hg

/-- Let `g ∈ N_t` and `b ∈ B_n(K)`. Then the term `b_{ik} g_{kl} (b^{-1})_{lj}` of the entry `(i, j)` of
`b g b^{-1}`, for a position `(i, j)` of key at least `t`, vanishes unless `k = l`. -/
theorem conj_term {t : ℕ} {g : BorelSubgroupsOverFiniteFields n K} (hg : InN t g)
    (b : BorelSubgroupsOverFiniteFields n K) {i j : Fin n} (hij : i < j) (ht : t ≤ key n i j) (k l : Fin n) :
    ent b i k * ent g k l * ent b⁻¹ l j = if k = l then ent b i k * ent b⁻¹ k j else 0 := by
  split_ifs with hkl
  · subst hkl; rw [hg.1, mul_one]
  rcases lt_or_gt_of_ne hkl with hkl' | hkl'
  · by_cases hki : k < i
    · rw [ent_lower b hki, zero_mul, zero_mul]
    by_cases hlj : j < l
    · rw [ent_lower b⁻¹ hlj, mul_zero]
    have hik : i.val ≤ k.val := by simpa using hki
    have hlj' : l.val ≤ j.val := by simpa using hlj
    have hkl'' : k.val < l.val := hkl'
    have hij' : i.val < j.val := hij
    by_cases hh : l.val - k.val < j.val - i.val
    · rw [hg.2 k l hkl' (ht.trans (key_lt_key hh).le), mul_zero, zero_mul]
    · have hk : k = i := Fin.ext (by omega)
      have hl : l = j := Fin.ext (by omega)
      subst hk hl
      rw [hg.2 k l hkl' ht, mul_zero, zero_mul]
  · rw [ent_lower g hkl', mul_zero, zero_mul]

set_option linter.unusedSimpArgs false in
/-- The elementary matrix `1 + c e_{ab}` for `a < b`, an element of `B_n(K)`. -/
noncomputable def elem {a b : Fin n} (hab : a < b) (c : K) : BorelSubgroupsOverFiniteFields n K :=
  ⟨⟨1 + Matrix.single a b c, 1 - Matrix.single a b c,
      by simp [add_mul, mul_sub, hab.ne'],
      by simp [sub_mul, mul_add, hab.ne']⟩,
    (mem_iff n K _).2 fun i j hji => by
      have h2 : ¬ (a = i ∧ b = j) := fun h => by
        obtain ⟨rfl, rfl⟩ := h
        exact absurd hab (not_lt.2 hji.le)
      have h1 : i ≠ j := fun h => by subst h; exact lt_irrefl _ hji
      simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2]⟩

theorem ent_elem {a b : Fin n} (hab : a < b) (c : K) (i j : Fin n) :
    ent (elem hab c) i j = (1 + Matrix.single a b c) i j := rfl

theorem elem_mul {a b : Fin n} (hab : a < b) (c d : K) : elem hab c * elem hab d = elem hab (c + d) := by
  apply Subtype.ext; apply Units.ext
  show (1 + Matrix.single a b c) * (1 + Matrix.single a b d) = 1 + Matrix.single a b (c + d)
  simp [add_mul, mul_add, hab.ne', Matrix.single_add]
  abel

theorem elem_zero {a b : Fin n} (hab : a < b) : elem hab (0 : K) = 1 := by
  apply Subtype.ext; apply Units.ext
  show 1 + Matrix.single a b (0 : K) = 1
  simp

theorem elem_pow {a b : Fin n} (hab : a < b) (m : ℕ) : elem hab (1 : K) ^ m = elem hab (m : K) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, elem_zero]
  | succ m ih => rw [pow_succ, ih, elem_mul, Nat.cast_succ]

theorem elem_inv {a b : Fin n} (hab : a < b) (c : K) : (elem hab c)⁻¹ = elem hab (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [elem_mul, add_neg_cancel, elem_zero])

section Fin

variable [Finite K]

instance : Finite (BorelSubgroupsOverFiniteFields n K) := Subtype.finite

/-- The subgroup `N_t`. -/
def N (t : ℕ) : Subgroup (BorelSubgroupsOverFiniteFields n K) where
  carrier := {g | InN t g}
  one_mem' := inN_one t
  mul_mem' := inN_mul
  inv_mem' := fun {g} hg => by
    have h := pow_orderOf_eq_one g
    have hpos := orderOf_pos g
    have : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, h]
    show InN t g⁻¹
    rw [this]; exact inN_pow hg _

/-- The subgroup `N_t` is normal in `B_n(K)`. -/
theorem N_normal (t : ℕ) : (N (n := n) (K := K) t).Normal := by
  refine ⟨fun g hg b => ⟨fun i => ?_, fun i j hij ht => ?_⟩⟩
  · have h1 := hg.1 i
    have h2 := diag_mul n K b b⁻¹ i
    simp only [ent] at h1 ⊢
    rw [diag_mul, diag_mul, h1, mul_one, ← h2, mul_inv_cancel]
    simp
  · rw [ent_mul]
    simp only [ent_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [conj_term hg b hij ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← ent_mul, mul_inv_cancel]
    simp [ent, hij.ne]

theorem N_mono (t : ℕ) : N (n := n) (K := K) t ≤ N (t + 1) :=
  fun _ hg => ⟨hg.1, fun i j hij ht => hg.2 i j hij (by omega)⟩

/-- The elementary matrix `1 + c e_{ab}` lies in `N_{t+1}` when `(a, b)` has key `t`. -/
theorem elem_mem {a b : Fin n} (hab : a < b) (c : K) {t : ℕ} (hk : key n a b = t) :
    elem hab c ∈ N (t + 1) := by
  refine ⟨fun i => ?_, fun i j hij ht => ?_⟩
  · rw [ent_elem, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hab.ne
    · rw [add_zero]
  have hne : ¬ (a = i ∧ b = j) := by
    rintro ⟨rfl, rfl⟩; omega
  simp [ent_elem, hij.ne, hne]

/-- Let every element of `K` be a natural number. Then `N_{t+1}` is cyclic over `N_t`. -/
theorem isCyclicOver_N (hK : ∀ c : K, ∃ m : ℕ, (m : K) = c) (t : ℕ) :
    IsCyclicOver (N (n := n) (K := K) t) (N (t + 1)) := by
  by_cases hpos : ∃ a b : Fin n, a < b ∧ key n a b = t
  · obtain ⟨a, b, hab, hk⟩ := hpos
    refine ⟨elem hab 1, elem_mem hab 1 hk, fun u hu => ?_⟩
    obtain ⟨m, hm⟩ := hK (ent u a b)
    refine ⟨m, ?_⟩
    rw [zpow_natCast, elem_pow, elem_inv]
    refine ⟨fun i => ?_, fun i j hij ht => ?_⟩
    · have h1 := hu.1 i
      simp only [ent] at h1 ⊢
      rw [diag_mul, h1, mul_one]
      show (1 + Matrix.single a b (-(m : K))) i i = 1
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hab.ne
      · rw [add_zero]
    · show ((1 + Matrix.single a b (-(m : K))) * u.1.val) i j = 0
      rw [add_mul, one_mul, Matrix.add_apply]
      by_cases hia : a = i
      · subst hia
        rw [Matrix.single_mul_apply_same]
        by_cases hjb : j = b
        · subst hjb
          have hjj := hu.1 j
          simp only [ent] at hjj hm
          rw [hjj, mul_one, ← hm, add_neg_cancel]
        · have hkey : t + 1 ≤ key n a j := by
            rcases (Nat.lt_or_ge t (key n a j)) with h | h
            · omega
            · have : key n a j = key n a b := by omega
              exact absurd (key_inj hij hab this).2 hjb
          change ent u a j + -(m : K) * ent u b j = 0
          rw [hu.2 a j hij hkey, zero_add]
          rcases lt_or_ge b j with hbj | hbj
          · rw [hu.2 b j hbj (hkey.trans (key_lt_key (by
              have : a.val < b.val := hab
              have : b.val < j.val := hbj
              omega)).le), mul_zero]
          · have : j < b := lt_of_le_of_ne hbj hjb
            rw [ent_lower u this, mul_zero]
      · rw [Matrix.single_mul_apply_of_ne (h := Ne.symm hia), add_zero]
        have hkey : t + 1 ≤ key n i j := by
          rcases (Nat.lt_or_ge t (key n i j)) with h | h
          · omega
          · have : key n i j = key n a b := by omega
            exact absurd (key_inj hij hab this).1.symm hia
        exact hu.2 i j hij hkey
  · refine ⟨1, Subgroup.one_mem _, fun u hu => ⟨0, ?_⟩⟩
    rw [zpow_zero, inv_one, one_mul]
    refine ⟨hu.1, fun i j hij ht => hu.2 i j hij ?_⟩
    rcases (Nat.lt_or_ge t (key n i j)) with h | h
    · omega
    · exact absurd ⟨i, j, hij, by omega⟩ hpos

/-- The group `N_0` is trivial. -/
theorem N_zero : N (n := n) (K := K) 0 = ⊥ := by
  refine eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 ?_
  apply Subtype.ext; apply Units.ext
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [Matrix.one_apply, h.ne] using hg.2 i j h (Nat.zero_le _)
  · simpa using hg.1 i
  · simpa [Matrix.one_apply, h.ne'] using ent_lower g h

/-- The group `N_{n^2}` is the kernel of the diagonal. -/
theorem N_top : N (n := n) (K := K) (n * n) = (diagHom n K).ker := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    funext i
    apply Units.ext
    simpa [diagHom] using hg.1 i
  · intro hg
    refine ⟨fun i => ?_, fun i j hij ht => absurd ht (not_le.2 (key_lt i j))⟩
    have := congrArg (fun f : Fin n → Kˣ => (f i : K)) hg
    simpa [diagHom] using this

/-- The quotient of `B_n(K)` by the kernel of the diagonal is abelian, hence supersolvable. -/
theorem chain_ker : SupersolvableChain (diagHom n K).ker := by
  have hcomm : ∀ x y : BorelSubgroupsOverFiniteFields n K ⧸ (diagHom n K).ker, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, MonoidHom.mem_ker,
          map_mul, map_inv, map_mul, map_mul, mul_comm (diagHom n K a), inv_mul_cancel]
  have : Fintype (BorelSubgroupsOverFiniteFields n K ⧸ (diagHom n K).ker) := Fintype.ofFinite _
  have h := (isSupersolvableGroup_iff_chain.mp (isSupersolvableGroup_of_comm_of_fintype hcomm)).comap
    (QuotientGroup.mk' (diagHom n K).ker)
  rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at h

/-- Let every element of `K` be a natural number. Then `N_t` starts a supersolvable chain for every
`t ≤ n^2`. -/
theorem chain_N (hK : ∀ c : K, ∃ m : ℕ, (m : K) = c) (d : ℕ) (hd : d ≤ n * n) :
    SupersolvableChain (N (n := n) (K := K) (n * n - d)) := by
  induction d with
  | zero => rw [Nat.sub_zero, N_top]; exact chain_ker
  | succ d ih =>
    have ih := ih (by omega)
    have e : n * n - d = n * n - (d + 1) + 1 := by omega
    rw [e] at ih
    exact SupersolvableChain.step (N_normal _) (N_mono _) (isCyclicOver_N hK _) ih

end Fin

/-- Let `K` be a field with a prime number of elements. Then the Borel subgroup `B_n(K)` is
supersolvable. -/
theorem isSupersolvableGroup [Fintype K] (hK : (Fintype.card K).Prime) :
    IsSupersolvableGroup (BorelSubgroupsOverFiniteFields n K) := by
  have : Fact (Fintype.card K).Prime := ⟨hK⟩
  have : CharP K (Fintype.card K) := charP_of_card_eq_prime rfl
  have hnat : ∀ c : K, ∃ m : ℕ, (m : K) = c := by
    intro c
    obtain ⟨z, hz⟩ := (ZMod.castHom_bijective K rfl).2 c
    exact ⟨z.val, by rw [← hz, ← map_natCast (ZMod.castHom (dvd_refl _) K) z.val,
      ZMod.natCast_zmod_val]⟩
  rw [isSupersolvableGroup_iff_chain, ← N_zero]
  simpa using chain_N hnat (n * n) le_rfl

end Catalogue.Properties.BorelSupersolvable
