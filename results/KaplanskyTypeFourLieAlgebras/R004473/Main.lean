import Catalogue.KaplanskyTypeFourLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.Families.ModularLieAlgebras
import OpenTanuki.Catalogue.IntTables
import Mathlib.Algebra.BigOperators.Field
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Tensor.Substitution
import OpenTanuki.Border.Degeneration

/-! The basis of `Kap_{4,a}(2m)` is indexed by `Γ = {u ∈ 𝔽_2^{2m} : Q(u) = 1}`, of size
`D = 2^{2m-1} - (-1)^a 2^{m-1}`, and `[e_u, e_v] = B(u, v) e_{u+v}` with the alternating form `B`.
Two upper bounds hold. First, `x_u y_v + x_v y_u = (x_u + x_v)(y_u + y_v) - x_u y_u - x_v y_v`: one
product for each pair `u < v` with `B(u, v) = 1` and one product `x_u y_u` for each `u`. Each `u ∈ Γ`
has `c = 2^{2m-2} - (-1)^a 2^{m-1}` partners (a sign sum), so the rank, and so the border rank, is
at most `D + D c / 2`. Second, in characteristic two the group algebra of `𝔽_2^{2m}` is
`F[t_1, …, t_{2m}]/(t_i^2)` with `g_i = 1 + t_i`. Each factor `F[t]/(t^2)` has border rank two,
`(1 + ε a)(1 + ε b)(1 + ε) - 1 = ε (1 + a + b) + O(ε^2)` and `(1 + ε a)(1 + ε b) - 1 = ε (a + b) + O(ε^2)`,
so the group algebra has border rank at most `4^m`. The bracket is the sum over the `2m` terms of
`B` of restrictions of its product, so the border rank is at most `2m · 4^m`. -/


namespace KaplanskyTypeFourLieAlgebras.R004473
open OpenTanuki Catalogue Catalogue.KaplanskyTypeFourLieAlgebras

/-- The sign `(-1)^z` of `z ∈ 𝔽_2`. -/
def chi (z : ZMod 2) : ℚ := (-1) ^ z.val

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  rw [chi, chi, chi, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem chi_zero : chi 0 = 1 := by
  simp [chi]

theorem chi_one : chi 1 = -1 := by
  rw [chi, show ZMod.val (1 : ZMod 2) = 1 from rfl]
  norm_num

theorem chi_natCast (a : ℕ) : chi (a : ZMod 2) = (-1) ^ a := by
  rw [chi, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi_add, ih]

theorem ind_one (z : ZMod 2) : (if z = 1 then (1 : ℚ) else 0) = (1 - chi z) / 2 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  by_cases h : z.val = 0
  · have hz : z = 0 := (ZMod.val_eq_zero z).mp h
    subst hz
    rw [chi_zero, ite_eq_right (by decide)]
    norm_num
  · have h1 : z.val = 1 := by omega
    have hz : z = 1 := by rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one]
    subst hz
    rw [chi_one, ite_eq_left rfl]
    norm_num

theorem sum_zmod2 (f : ZMod 2 → ℚ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

/-- Vectors of `𝔽_2^{2m}` as `m` pairs `(u_i, u_{m+i})`. -/
def pairEquiv (m : ℕ) : (Fin m → ZMod 2 × ZMod 2) ≃ (Fin (2 * m) → ZMod 2) where
  toFun φ k := if h : (k : ℕ) < m then (φ ⟨k, h⟩).1 else (φ ⟨k - m, by omega⟩).2
  invFun u i := (u ⟨i, by omega⟩, u ⟨m + i, by omega⟩)
  left_inv φ := by
    funext i
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [dite_eq_right (by omega)]
    simp
  right_inv u := by
    funext k
    by_cases h : (k : ℕ) < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      simp only
      omega

theorem sum_quad (m a : ℕ) (hm : 1 ≤ m) :
    ∑ u : Fin (2 * m) → ZMod 2, chi (quadForm m a u) = 2 ^ m * (-1) ^ a := by
  let i0 : Fin m := ⟨0, hm⟩
  let g : Fin m → ZMod 2 × ZMod 2 → ℚ := fun i p =>
    chi (p.1 * p.2) * (if i = i0 then chi ((a : ZMod 2) * (p.1 ^ 2 + p.2 ^ 2)) else 1)
  have hQ : ∀ u : Fin (2 * m) → ZMod 2, chi (quadForm m a u) =
      ∏ i, g i ((pairEquiv m).symm u i) := by
    intro u
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [quadForm, dite_eq_left (by omega : 0 < m), chi_add, chi_sum]
    rfl
  rw [Finset.sum_congr rfl fun u _ => hQ u, ← Equiv.sum_comp (pairEquiv m),
    Fintype.sum_congr _ _ (fun φ => by rw [Equiv.symm_apply_apply])]
  rw [← Fintype.prod_sum]
  have hs : ∀ i, ∑ p : ZMod 2 × ZMod 2, g i p = 2 * (if i = i0 then (-1) ^ a else 1) := by
    intro i
    rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases hi : i = i0
    · simp only [g, hi, ↓reduceIte, mul_zero, mul_one, one_mul, chi_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, one_pow, h11,
        chi_one, chi_natCast]
      ring
    · simp only [g, hi, ↓reduceIte, mul_zero, mul_one, chi_zero, chi_one]
      ring
  rw [Fintype.prod_congr _ _ hs, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp

theorem card_quad (m a : ℕ) (hm : 1 ≤ m) :
    (((Finset.univ.filter fun u : Fin (2 * m) → ZMod 2 => quadForm m a u = 1).card : ℕ) : ℚ) =
      2 ^ (2 * m - 1) - (-1) ^ a * 2 ^ (m - 1) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ind_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_quad m a hm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega]
  push_cast
  ring

theorem length_gamma (m a : ℕ) :
    (gamma m a).length =
      (Finset.univ.filter fun u : Fin (2 * m) → ZMod 2 => quadForm m a u = 1).card := by
  have h1 : (gamma m a).length =
      ((Finset.range (2 ^ (2 * m))).filter fun t => quadForm m a (vec m t) = 1).card := rfl
  rw [h1]
  apply Finset.card_bij (fun t _ => vec m t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht.2
  · intro t ht t' ht' h
    simp only [Finset.mem_filter, Finset.mem_range] at ht ht'
    exact cast_digitsVec_injective (2 * m) ht.1 ht'.1 (fun i => congrFun h i)
  · intro u hu
    obtain ⟨t, ht, htu⟩ := exists_cast_digitsVec_eq (b := 2) (2 * m) u
    have hv : vec m t = u := funext htu
    refine ⟨t, ?_, hv⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨ht, hv ▸ hu⟩

/-- The polar form of `Q` is the standard alternating form `∑ (u_i v_{m+i} + u_{m+i} v_i)`. -/
theorem polar_eq (m a : ℕ) (hm : 0 < m) (u v : Fin (2 * m) → ZMod 2) :
    polar m a u v = ∑ i : Fin m, (u ⟨i, by omega⟩ * v ⟨m + i, by omega⟩ +
      u ⟨m + i, by omega⟩ * v ⟨i, by omega⟩) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have e : ∀ i : Fin m, (u ⟨i, by omega⟩ + v ⟨i, by omega⟩) *
      (u ⟨m + i, by omega⟩ + v ⟨m + i, by omega⟩) =
      u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩ + v ⟨i, by omega⟩ * v ⟨m + i, by omega⟩ +
      (u ⟨i, by omega⟩ * v ⟨m + i, by omega⟩ + u ⟨m + i, by omega⟩ * v ⟨i, by omega⟩) :=
    fun i => by ring
  unfold polar quadForm
  rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]
  simp only [Pi.add_apply, e, Finset.sum_add_distrib]
  linear_combination ((∑ i : Fin m, u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩) +
    (∑ i : Fin m, v ⟨i, by omega⟩ * v ⟨m + i, by omega⟩) +
    (a : ZMod 2) * (u ⟨0, by omega⟩ ^ 2 + u ⟨m, by omega⟩ ^ 2 + v ⟨0, by omega⟩ ^ 2 +
      v ⟨m, by omega⟩ ^ 2 + u ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
      u ⟨m, by omega⟩ * v ⟨m, by omega⟩)) * h2

theorem quadForm_add (m a : ℕ) (u v : Fin (2 * m) → ZMod 2) :
    quadForm m a (u + v) = polar m a u v - quadForm m a u - quadForm m a v := by
  unfold polar
  ring

theorem polar_self_add (m a : ℕ) (hm : 0 < m) (u w : Fin (2 * m) → ZMod 2) :
    polar m a u (u + w) = polar m a u w := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [polar_eq m a hm, polar_eq m a hm]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have : ∑ i : Fin m, (u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩ +
      u ⟨m + i, by omega⟩ * u ⟨i, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    linear_combination (u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩) * h2
  rw [Finset.sum_add_distrib] at this
  linear_combination this

/-- A finite check: in two hyperbolic pairs, the first of which meets `w`, some vector has
`Q = 1` and pairs to `1` with `w`. -/
theorem fin_choice : ∀ wp wmp wq wmq ap aq : ZMod 2, (wp ≠ 0 ∨ wmp ≠ 0) → ap * aq = 0 →
    ∃ α β γ δ : ZMod 2, α * wmp + β * wp + (γ * wmq + δ * wq) = 1 ∧
      α * β + γ * δ + (ap * (α ^ 2 + β ^ 2) + aq * (γ ^ 2 + δ ^ 2)) = 1 := by
  decide

/-- For `m ≥ 2` and every `w` with `Q(w) = 1` some `u` has `Q(u) = 1` and `B(u, w) = 1`. -/
theorem exists_witness (m a : ℕ) (hm : 2 ≤ m) (w : Fin (2 * m) → ZMod 2)
    (hw : quadForm m a w = 1) : ∃ u, quadForm m a u = 1 ∧ polar m a u w = 1 := by
  have hm0 : 0 < m := by omega
  -- a hyperbolic pair that meets `w`
  obtain ⟨p, hp⟩ : ∃ p : Fin m, w ⟨p, by omega⟩ ≠ 0 ∨ w ⟨m + p, by omega⟩ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    have hw0 : w = 0 := by
      funext k
      by_cases hk : (k : ℕ) < m
      · exact (hcon ⟨k, hk⟩).1
      · have := (hcon ⟨k - m, by omega⟩).2
        rw [show (⟨m + (k - m), by omega⟩ : Fin (2 * m)) = k from Fin.ext (by simp; omega)] at this
        exact this
    rw [hw0] at hw
    simp [quadForm] at hw
  let i0 : Fin m := ⟨0, hm0⟩
  let q : Fin m := if p = i0 then ⟨1, by omega⟩ else i0
  have hpq : p ≠ q := by
    simp only [q]
    split_ifs with h
    · rw [h]; exact fun e => absurd (congrArg Fin.val e) (by simp [i0])
    · exact h
  let ap : ZMod 2 := if p = i0 then (a : ZMod 2) else 0
  let aq : ZMod 2 := if p = i0 then 0 else (a : ZMod 2)
  obtain ⟨α, β, γ, δ, hB, hQ⟩ := fin_choice (w ⟨p, by omega⟩) (w ⟨m + p, by omega⟩)
    (w ⟨q, by omega⟩) (w ⟨m + q, by omega⟩) ap aq hp (by simp only [ap, aq]; split_ifs <;> simp)
  let u : Fin (2 * m) → ZMod 2 := fun k =>
    if (k : ℕ) = p then α else if (k : ℕ) = m + p then β else
      if (k : ℕ) = q then γ else if (k : ℕ) = m + q then δ else 0
  have ulow : ∀ i : Fin m, u ⟨i, by omega⟩ = if i = p then α else if i = q then γ else 0 := by
    intro i
    simp only [u, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have uhigh : ∀ i : Fin m, u ⟨m + i, by omega⟩ = if i = p then β else if i = q then δ else 0 := by
    intro i
    simp only [u, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨u, ?_, ?_⟩
  · unfold quadForm
    rw [dite_eq_left hm0]
    have hsum : ∑ i : Fin m, u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩ = α * β + γ * δ := by
      rw [Fintype.sum_eq_add p q hpq]
      · rw [ulow, uhigh, ulow, uhigh]
        simp [hpq.symm]
      · intro x hx
        rw [ulow, uhigh, ite_eq_right hx.1, ite_eq_right hx.2, zero_mul]
    have h0 : u ⟨0, by omega⟩ = if i0 = p then α else if i0 = q then γ else 0 := ulow i0
    have hmm : u ⟨m, by omega⟩ = if i0 = p then β else if i0 = q then δ else 0 := by
      have := uhigh i0
      simpa [i0] using this
    rw [hsum, h0, hmm]
    by_cases hp0 : p = i0
    · have hq0 : q ≠ i0 := by rw [← hp0]; exact hpq.symm
      simp only [hp0, ↓reduceIte, ap, aq] at hQ ⊢
      linear_combination hQ
    · have hq0 : q = i0 := by simp [q, hp0]
      have hi0p : ¬ i0 = p := fun e => hp0 e.symm
      simp only [hi0p, hq0, ↓reduceIte, ap, aq, hp0] at hQ ⊢
      linear_combination hQ
  · rw [polar_eq m a hm0]
    rw [Fintype.sum_eq_add p q hpq]
    · rw [ulow, uhigh, ulow, uhigh]
      simp only [↓reduceIte, ite_eq_right hpq.symm]
      linear_combination hB
    · intro x hx
      simp only [ulow, uhigh, hx.1, hx.2, ↓reduceIte, zero_mul, add_zero]


theorem lt_of_mem_gamma {m a t : ℕ} (h : t ∈ gamma m a) : t < 2 ^ (2 * m) := by
  simp only [gamma, List.mem_filter, List.mem_range] at h
  exact h.1

theorem quad_of_mem_gamma {m a t : ℕ} (h : t ∈ gamma m a) : quadForm m a (vec m t) = 1 := by
  simp only [gamma, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact h.2


/-- The vector of the basis element with index `k`. -/
def gv (m a k : ℕ) : Fin (2 * m) → ZMod 2 := vec m ((gamma m a).getD k 0)

theorem gv_inj {m a : ℕ} {k k' : Fin (gamma m a).length} (h : gv m a k = gv m a k') : k = k' := by
  have hk : (gamma m a).getD k 0 ∈ gamma m a := by
    rw [List.getD_eq_getElem _ _ k.2]; exact List.getElem_mem k.2
  have hk' : (gamma m a).getD k' 0 ∈ gamma m a := by
    rw [List.getD_eq_getElem _ _ k'.2]; exact List.getElem_mem k'.2
  have h1 := cast_digitsVec_injective (b := 2) (2 * m) (lt_of_mem_gamma hk) (lt_of_mem_gamma hk')
    (fun i => congrFun h i)
  rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ k'.2] at h1
  exact Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp h1)

theorem quad_gv (m a : ℕ) (k : Fin (gamma m a).length) : quadForm m a (gv m a k) = 1 := by
  apply quad_of_mem_gamma
  rw [List.getD_eq_getElem _ _ k.2]; exact List.getElem_mem k.2

theorem exists_idx (m a : ℕ) (u : Fin (2 * m) → ZMod 2) (hu : quadForm m a u = 1) :
    ∃ k : Fin (gamma m a).length, gv m a k = u := by
  obtain ⟨t, ht, htu⟩ := exists_cast_digitsVec_eq (b := 2) (2 * m) u
  have hv : vec m t = u := funext htu
  have hmem : t ∈ gamma m a := by
    simp only [gamma, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨ht, hv ▸ hu⟩
  refine ⟨⟨(gamma m a).idxOf t, List.idxOf_lt_length_of_mem hmem⟩, ?_⟩
  simp only [gv]
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  exact hv

/-- The index of a vector with `Q = 1`. -/
noncomputable def idx (m a : ℕ) (u : Fin (2 * m) → ZMod 2) (hu : quadForm m a u = 1) :
    Fin (gamma m a).length :=
  Classical.choose (exists_idx m a u hu)

theorem gv_idx (m a : ℕ) (u : Fin (2 * m) → ZMod 2) (hu : quadForm m a u = 1) :
    gv m a (idx m a u hu) = u :=
  Classical.choose_spec (exists_idx m a u hu)

theorem tensor_eq (m a : ℕ) (F : Type) [Field F] [CharP F 2] (i j k : Fin (gamma m a).length) :
    tensor m a F i j k = if gv m a k = gv m a i + gv m a j then
      ZMod.castHom (dvd_refl 2) F (polar m a (gv m a i) (gv m a j)) else 0 := rfl

theorem add_self_vec {m : ℕ} (x : Fin (2 * m) → ZMod 2) : x + x = 0 := by
  funext k
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (x k)

/-- Every basis element `e_w` is a bracket `[e_u, e_{u+w}]`, so the third flattening contains an
identity matrix. -/
theorem length_le_borderRank (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 2 ≤ m) :
    (gamma m a).length ≤ borderRank (tensor m a F) := by
  have hm0 : 0 < m := by omega
  choose U hU using fun c : Fin (gamma m a).length =>
    exists_witness m a hm (gv m a c) (quad_gv m a c)
  have hV : ∀ c, quadForm m a (U c + gv m a c) = 1 := by
    intro c
    rw [quadForm_add, (hU c).2, (hU c).1, quad_gv]
    decide
  refine le_borderRank_of_selection_third (tensor m a F)
    (fun c => (idx m a (U c) (hU c).1, idx m a (U c + gv m a c) (hV c))) ?_
  intro o o'
  rw [tensor_eq, gv_idx, gv_idx, ← add_assoc, add_self_vec, zero_add]
  by_cases h : o = o'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, polar_self_add m a hm0, (hU o).2, map_one]
  · rw [ite_eq_right (fun e => h (gv_inj e)), ite_eq_right h]


/-- The coordinates at `0` and at `m` of the vectors `e_1`, `e_{m+1}`, `e_1 + e_{m+1}`. -/
def x0 : Fin 3 → ZMod 2 := ![1, 0, 1]
/-- See `x0`. -/
def xm : Fin 3 → ZMod 2 := ![0, 1, 1]

/-- The vectors `e_1`, `e_{m+1}` and `e_1 + e_{m+1}` of the first hyperbolic pair. -/
def cv (m : ℕ) (s : Fin 3) : Fin (2 * m) → ZMod 2 := fun k =>
  if (k : ℕ) = 0 then x0 s else if (k : ℕ) = m then xm s else 0

theorem cv_zero {m : ℕ} (hm : 0 < m) (s : Fin 3) : cv m s ⟨0, by omega⟩ = x0 s := by
  simp [cv]

theorem cv_m {m : ℕ} (hm : 0 < m) (s : Fin 3) : cv m s ⟨m, by omega⟩ = xm s := by
  simp [cv, show m ≠ 0 by omega]

theorem cv_low {m : ℕ} (s : Fin 3) (i : Fin m) (hi : (i : ℕ) ≠ 0) :
    cv m s ⟨i, by omega⟩ = 0 := by
  simp only [cv, hi, ↓reduceIte, show (i : ℕ) ≠ m by omega]

theorem cv_high {m : ℕ} (s : Fin 3) (i : Fin m) (hi : (i : ℕ) ≠ 0) :
    cv m s ⟨m + i, by omega⟩ = 0 := by
  simp only [cv, show m + (i : ℕ) ≠ 0 by omega, show m + (i : ℕ) ≠ m by omega, ↓reduceIte]

theorem cv_high0 {m : ℕ} (hm : 0 < m) (s : Fin 3) (i : Fin m) (hi : (i : ℕ) = 0) :
    cv m s ⟨m + i, by omega⟩ = xm s := by
  simp only [cv, hi, Nat.add_zero, show m ≠ 0 by omega, ↓reduceIte]

theorem cv_low0 {m : ℕ} (s : Fin 3) (i : Fin m) (hi : (i : ℕ) = 0) :
    cv m s ⟨i, by omega⟩ = x0 s := by
  simp only [cv, hi, ↓reduceIte]

/-- A sum over the pairs that only the first pair contributes to. -/
theorem sum_first {m : ℕ} (hm : 0 < m) (f : Fin m → ZMod 2) (h : ∀ i : Fin m, (i : ℕ) ≠ 0 → f i = 0) :
    ∑ i, f i = f ⟨0, hm⟩ :=
  Fintype.sum_eq_single _ fun i hi => h i (fun e => hi (Fin.ext e))

theorem quad_cv (m a : ℕ) (hm : 0 < m) (ha : (a : ZMod 2) = 1) (s : Fin 3) :
    quadForm m a (cv m s) = 1 := by
  unfold quadForm
  rw [dite_eq_left hm, sum_first hm _ (fun i hi => by rw [cv_low s i hi, zero_mul])]
  rw [cv_low0 s ⟨0, hm⟩ rfl, cv_high0 hm s ⟨0, hm⟩ rfl, cv_m hm, ha]
  fin_cases s <;> decide

theorem polar_cv (m a : ℕ) (hm : 0 < m) (s c : Fin 3) :
    polar m a (cv m s) (cv m c) = if s = c then 0 else 1 := by
  rw [polar_eq m a hm, sum_first hm _ (fun i hi => by rw [cv_low s i hi, cv_high s i hi]; ring)]
  rw [cv_low0 s ⟨0, hm⟩ rfl, cv_high0 hm s ⟨0, hm⟩ rfl, cv_low0 c ⟨0, hm⟩ rfl,
    cv_high0 hm c ⟨0, hm⟩ rfl]
  fin_cases s <;> fin_cases c <;> decide

/-- The vectors that vanish at `0` and `m` and have `Q = 0`. -/
abbrev S3 (m a : ℕ) (hm : 0 < m) : Type :=
  {v : Fin (2 * m) → ZMod 2 // v ⟨0, by omega⟩ = 0 ∧ v ⟨m, by omega⟩ = 0 ∧ quadForm m a v = 0}

theorem polar_cv_S (m a : ℕ) (hm : 0 < m) (s : Fin 3) (v : S3 m a hm) :
    polar m a (cv m s) v.1 = 0 := by
  rw [polar_eq m a hm, sum_first hm _ (fun i hi => by rw [cv_low s i hi, cv_high s i hi]; ring)]
  rw [cv_low0 s ⟨0, hm⟩ rfl, cv_high0 hm s ⟨0, hm⟩ rfl]
  have h0 : v.1 ⟨((⟨0, hm⟩ : Fin m) : ℕ), by omega⟩ = 0 := v.2.1
  have hmm : v.1 ⟨m + ((⟨0, hm⟩ : Fin m) : ℕ), by omega⟩ = 0 := by
    have := v.2.2.1
    simpa using this
  rw [h0, hmm]
  ring

theorem polar_add_right' (m a : ℕ) (hm : 0 < m) (u v w : Fin (2 * m) → ZMod 2) :
    polar m a u (v + w) = polar m a u v + polar m a u w := by
  rw [polar_eq m a hm, polar_eq m a hm, polar_eq m a hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem quad_S_add (m a : ℕ) (hm : 0 < m) (ha : (a : ZMod 2) = 1) (v : S3 m a hm) (c : Fin 3) :
    quadForm m a (v.1 + cv m c) = 1 := by
  rw [quadForm_add, polar_swap, polar_cv_S, v.2.2.2, quad_cv m a hm ha]
  decide

theorem cv_add_iff {m : ℕ} (hm : 0 < m) (s c c' : Fin 3) :
    cv m c' = cv m s + cv m c ↔ (x0 c' = x0 s + x0 c ∧ xm c' = xm s + xm c) := by
  constructor
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨m, by omega⟩
    simp only [Pi.add_apply, cv_zero hm, cv_m hm] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    funext k
    simp only [Pi.add_apply, cv]
    split_ifs
    · exact h0
    · exact h1
    · simp

theorem eq_iff {m a : ℕ} (hm : 0 < m) (v v' : S3 m a hm) (s c c' : Fin 3) :
    v'.1 + cv m c' = cv m s + (v.1 + cv m c) ↔ (v' = v ∧ cv m c' = cv m s + cv m c) := by
  constructor
  · intro h
    have hv : v'.1 = v.1 := by
      funext k
      have hk := congrFun h k
      simp only [Pi.add_apply, cv] at hk
      by_cases k0 : (k : ℕ) = 0
      · have e : k = ⟨0, by omega⟩ := Fin.ext k0
        rw [e, v.2.1, v'.2.1]
      · by_cases km : (k : ℕ) = m
        · have e : k = ⟨m, by omega⟩ := Fin.ext km
          rw [e, v.2.2.1, v'.2.2.1]
        · simp only [k0, km, ↓reduceIte, add_zero, zero_add] at hk
          exact hk
    refine ⟨Subtype.ext hv, ?_⟩
    rw [hv] at h
    funext k
    have hk := congrFun h k
    simp only [Pi.add_apply] at hk ⊢
    linear_combination hk
  · rintro ⟨rfl, h⟩
    rw [h]
    abel


/-- The pairs `(0, 1)`, `(0, 2)`, `(1, 2)` of the Koszul flattening. -/
def pr : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The Koszul flattening inside one coset of `{0, e_1, e_{m+1}, e_1 + e_{m+1}}`: rows `(t, c)`,
columns `(P, c')`. -/
def E9 (t c P c' : Fin 3) : ZMod 2 :=
  (if t = (pr P).1 ∧ x0 c' = x0 (pr P).2 + x0 c ∧ xm c' = xm (pr P).2 + xm c then
    (if (pr P).2 = c then 0 else 1) else 0) -
  (if t = (pr P).2 ∧ x0 c' = x0 (pr P).1 + x0 c ∧ xm c' = xm (pr P).1 + xm c then
    (if (pr P).1 = c then 0 else 1) else 0)

/-- The restriction of the first factor to `e_1`, `e_{m+1}`, `e_1 + e_{m+1}`. -/
noncomputable def T3 (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m)
    (ha : (a : ZMod 2) = 1) : Tensor 3 (gamma m a).length (gamma m a).length F :=
  Tensor.mapFirst (fun s x => if x = idx m a (cv m s) (quad_cv m a hm ha s) then 1 else 0)
    (tensor m a F)

theorem T3_apply (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m) (ha : (a : ZMod 2) = 1)
    (s : Fin 3) (y z : Fin (gamma m a).length) :
    T3 m a F hm ha s y z = tensor m a F (idx m a (cv m s) (quad_cv m a hm ha s)) y z := by
  simp only [T3, Tensor.mapFirst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem koszul_entry (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m)
    (ha : (a : ZMod 2) = 1) (v v' : S3 m a hm) (t c P c' : Fin 3) :
    (T3 m a F hm ha).koszulFirst (t, idx m a (v.1 + cv m c) (quad_S_add m a hm ha v c))
      (pr P, idx m a (v'.1 + cv m c') (quad_S_add m a hm ha v' c')) =
      if v = v' then ZMod.castHom (dvd_refl 2) F (E9 t c P c') else 0 := by
  have hlt : (pr P).1 < (pr P).2 := by fin_cases P <;> decide
  simp only [Tensor.koszulFirst, ite_eq_left hlt, T3_apply, tensor_eq, gv_idx]
  simp only [eq_iff hm v v', polar_add_right' m a hm, polar_cv_S, zero_add, polar_cv m a hm,
    cv_add_iff hm]
  unfold E9
  by_cases hv : v' = v
  · subst hv
    simp only [true_and, ↓reduceIte, map_sub]
    split_ifs <;> simp_all
  · have hv' : ¬ v = v' := fun e => hv e.symm
    simp [hv, hv']

/-- The rows kept in each coset. -/
def rowsel : Fin 8 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
/-- The columns kept in each coset. -/
def colsel : Fin 8 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- The kept `8 × 8` block. -/
def M8 : Matrix (Fin 8) (Fin 8) (ZMod 2) := fun k k' =>
  E9 (rowsel k).1 (rowsel k).2 (colsel k').1 (colsel k').2

/-- Its inverse. -/
def Inv8 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0]

theorem M8_mul_Inv8 : M8 * Inv8 = 1 := by
  decide +kernel


/-- The Koszul bound for odd `a`: in each of the cosets of `{0, e_1, e_{m+1}, e_1 + e_{m+1}}` with
three elements in `Γ`, the Koszul flattening has an invertible `8 × 8` block. -/
theorem koszul_bound (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m)
    (ha : (a : ZMod 2) = 1) :
    8 * Fintype.card (S3 m a hm) ≤ 2 * borderRank (tensor m a F) := by
  let φ := ZMod.castHom (dvd_refl 2) F
  let e : Fin (Fintype.card (Fin 8 × S3 m a hm)) ≃ Fin 8 × S3 m a hm := (Fintype.equivFin _).symm
  let rows : Fin (Fintype.card (Fin 8 × S3 m a hm)) → Fin 3 × Fin (gamma m a).length := fun i =>
    ((rowsel (e i).1).1, idx m a ((e i).2.1 + cv m (rowsel (e i).1).2)
      (quad_S_add m a hm ha (e i).2 _))
  let cols : Fin (Fintype.card (Fin 8 × S3 m a hm)) → (Fin 3 × Fin 3) × Fin (gamma m a).length := fun i =>
    (pr (colsel (e i).1).1, idx m a ((e i).2.1 + cv m (colsel (e i).1).2)
      (quad_S_add m a hm ha (e i).2 _))
  have hK : (T3 m a F hm ha).koszulFirst.submatrix rows cols =
      (Matrix.blockDiagonal (fun _ : S3 m a hm => M8.map φ)).submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, rows, cols]
    rw [koszul_entry]
    rfl
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_mul_eq_one (T3 m a F hm ha) rows cols
    ((Matrix.blockDiagonal (fun _ : S3 m a hm => Inv8.map φ)).submatrix e e) (by
      change (T3 m a F hm ha).koszulFirst.submatrix rows cols * _ = 1
      rw [hK, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
      simp only [← Matrix.map_mul, M8_mul_Inv8, Matrix.map_one _ (map_zero φ) (map_one φ)]
      rw [show (fun _ : S3 m a hm => (1 : Matrix (Fin 8) (Fin 8) F)) = 1 from rfl, Matrix.blockDiagonal_one,
        Matrix.submatrix_one_equiv])
  have h2 : borderRank (T3 m a F hm ha) ≤ borderRank (tensor m a F) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  have hc : Fintype.card (Fin 8 × S3 m a hm) = 8 * Fintype.card (S3 m a hm) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this, hc] at h
  omega

/-- The sign of `Q` as a product over the hyperbolic pairs. -/
theorem chi_quad_prod (m a : ℕ) (hm : 1 ≤ m) (u : Fin (2 * m) → ZMod 2) :
    chi (quadForm m a u) = ∏ i, (chi (((pairEquiv m).symm u i).1 * ((pairEquiv m).symm u i).2) *
      (if i = (⟨0, hm⟩ : Fin m) then chi ((a : ZMod 2) * (((pairEquiv m).symm u i).1 ^ 2 +
        ((pairEquiv m).symm u i).2 ^ 2)) else 1)) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [quadForm, dite_eq_left (by omega : 0 < m), chi_add, chi_sum]
  rfl

theorem prod_ite_one {m : ℕ} (i0 : Fin m) (c d : ℚ) :
    ∏ i : Fin m, (if i = i0 then c else d) = c * d ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), ite_eq_left rfl,
    Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem ind_zero (z : ZMod 2) : (if z = 0 then (1 : ℚ) else 0) = (1 + chi z) / 2 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  by_cases h : z.val = 0
  · have hz : z = 0 := (ZMod.val_eq_zero z).mp h
    subst hz
    rw [chi_zero, ite_eq_left rfl]
    norm_num
  · have h1 : z.val = 1 := by omega
    have hz : z = 1 := by rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one]
    subst hz
    rw [chi_one, ite_eq_right (by decide)]
    norm_num

theorem card_S3 (m a : ℕ) (hm : 2 ≤ m) :
    ((Fintype.card (S3 m a (by omega)) : ℕ) : ℚ) = 2 ^ (2 * m - 3) + 2 ^ (m - 2) := by
  have hm1 : 1 ≤ m := by omega
  let i0 : Fin m := ⟨0, by omega⟩
  let g : Fin m → ZMod 2 × ZMod 2 → ℚ := fun i p => chi (p.1 * p.2) *
    (if i = i0 then chi ((a : ZMod 2) * (p.1 ^ 2 + p.2 ^ 2)) else 1)
  let h1 : Fin m → ZMod 2 × ZMod 2 → ℚ := fun i p => if i = i0 then (if p = 0 then 1 else 0) else 1
  have hterm : ∀ u : Fin (2 * m) → ZMod 2,
      (if u ⟨0, by omega⟩ = 0 ∧ u ⟨m, by omega⟩ = 0 ∧ quadForm m a u = 0 then (1 : ℚ) else 0) =
      (∏ i, h1 i ((pairEquiv m).symm u i) +
        ∏ i, h1 i ((pairEquiv m).symm u i) * g i ((pairEquiv m).symm u i)) / 2 := by
    intro u
    have hp : (pairEquiv m).symm u i0 = (u ⟨0, by omega⟩, u ⟨m, by omega⟩) := by
      simp [pairEquiv, i0]
    have hind : ∏ i, h1 i ((pairEquiv m).symm u i) =
        if u ⟨0, by omega⟩ = 0 ∧ u ⟨m, by omega⟩ = 0 then 1 else 0 := by
      simp only [h1, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, hp, Prod.mk_eq_zero]
    have hchi := chi_quad_prod m a hm1 u
    rw [Finset.prod_mul_distrib, hind]
    simp only [g] at hchi ⊢
    rw [← hchi]
    by_cases h0 : u ⟨0, by omega⟩ = 0 ∧ u ⟨m, by omega⟩ = 0
    · rw [ite_eq_left h0, one_mul, ← ind_zero]
      simp [h0]
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 ⟨h.1, h.2.1⟩)]
      norm_num
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_div, Finset.sum_add_distrib,
    Equiv.sum_comp (pairEquiv m).symm (fun φ => ∏ i, h1 i (φ i)),
    Equiv.sum_comp (pairEquiv m).symm (fun φ => ∏ i, h1 i (φ i) * g i (φ i)),
    ← Fintype.prod_sum, ← Fintype.prod_sum (fun i p => h1 i p * g i p)]
  have s1 : ∀ i, ∑ p : ZMod 2 × ZMod 2, h1 i p = if i = i0 then 1 else 4 := by
    intro i
    rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
    by_cases hi : i = i0
    · simp only [h1, hi, ↓reduceIte, Prod.mk_eq_zero]
      norm_num
    · simp only [h1, hi, ↓reduceIte]
      norm_num
  have s2 : ∀ i, ∑ p : ZMod 2 × ZMod 2, h1 i p * g i p = if i = i0 then 1 else 2 := by
    intro i
    rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
    have h11 : (1 : ZMod 2) * 1 = 1 := by decide
    by_cases hi : i = i0
    · simp only [h1, g, hi, ↓reduceIte, Prod.mk_eq_zero]
      simp [chi_zero]
    · simp only [h1, g, hi, ↓reduceIte, one_mul, mul_one, mul_zero, chi_zero, h11, chi_one]
      norm_num
  rw [Fintype.prod_congr _ _ s1, Fintype.prod_congr _ _ s2, prod_ite_one, prod_ite_one]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, show 2 * (k + 2) - 3 = 2 * k + 1 by omega,
    show k + 2 - 2 = k by omega]
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring



/-- The first and second coordinates of the three pairs `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def aa : Fin 3 → ZMod 2 := ![0, 1, 0]
/-- See `aa`. -/
def bb : Fin 3 → ZMod 2 := ![0, 0, 1]

/-- The indicator of `p ≤ q` in `𝔽_2`. -/
def le2 (F : Type) [Field F] (p q : ZMod 2) : F := if p = 1 ∧ q = 0 then 0 else 1

/-- `le2` with values in `ℕ`. -/
def le2n (p q : ZMod 2) : ℕ := if p = 1 ∧ q = 0 then 0 else 1

theorem coord_nat : ∀ p q r : ZMod 2,
    (∑ s : Fin 3, le2n (aa s) p * le2n (bb s) q * le2n r (aa s + bb s)) % 2 =
      if r = p + q then 1 else 0 := by
  decide

theorem le2_eq (F : Type) [Field F] (p q : ZMod 2) : le2 F p q = ((le2n p q : ℕ) : F) := by
  unfold le2 le2n
  split_ifs <;> simp

/-- One coordinate of the identity `g^u g^v = g^{u+v}` in the basis `t^A` of the group algebra
of `𝔽_2^{2m}` in characteristic two, `t = g + 1`. -/
theorem coord_sum (F : Type) [Field F] [CharP F 2] (p q r : ZMod 2) :
    ∑ s : Fin 3, le2 F (aa s) p * le2 F (bb s) q * le2 F r (aa s + bb s) =
      if r = p + q then 1 else 0 := by
  simp only [le2_eq]
  rw [show (∑ s : Fin 3, ((le2n (aa s) p : ℕ) : F) * ((le2n (bb s) q : ℕ) : F) *
      ((le2n r (aa s + bb s) : ℕ) : F)) =
      ((∑ s : Fin 3, le2n (aa s) p * le2n (bb s) q * le2n r (aa s + bb s) : ℕ) : F) by
    push_cast; rfl]
  rw [CharP.cast_eq_mod F 2, coord_nat]
  split_ifs <;> simp

theorem group_sum (F : Type) [Field F] [CharP F 2] {N : ℕ} (u v w : Fin N → ZMod 2) :
    ∑ σ : Fin N → Fin 3, ∏ c, (le2 F (aa (σ c)) (u c) * le2 F (bb (σ c)) (v c) *
      le2 F (w c) (aa (σ c) + bb (σ c))) = if w = u + v then 1 else 0 := by
  rw [← Fintype.prod_sum (fun c s => le2 F (aa s) (u c) * le2 F (bb s) (v c) *
    le2 F (w c) (aa s + bb s))]
  simp only [coord_sum]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  simp only [Finset.mem_univ, true_implies, funext_iff, Pi.add_apply]

/-- `u_l` or `u_{m+l}`. -/
def fst2 (m : ℕ) (h : Fin 2) (l : Fin m) (u : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  if h = 0 then u ⟨l, by omega⟩ else u ⟨m + l, by omega⟩
/-- `v_{m+l}` or `v_l`. -/
def snd2 (m : ℕ) (h : Fin 2) (l : Fin m) (v : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  if h = 0 then v ⟨m + l, by omega⟩ else v ⟨l, by omega⟩

/-- The bracket is a sum of `2m` restrictions of the multiplication of the group algebra of
`𝔽_2^{2m}`, each of rank at most `3^{2m}`. -/
theorem tensorRank_le_group (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m) :
    tensorRank (tensor m a F) ≤ m * (2 * 3 ^ (2 * m)) := by
  classical
  let φ := ZMod.castHom (dvd_refl 2) F
  let X : Fin m × Fin 2 × (Fin (2 * m) → Fin 3) → Fin (gamma m a).length → F := fun t x =>
    φ (fst2 m t.2.1 t.1 (gv m a x)) * ∏ c, le2 F (aa (t.2.2 c)) (gv m a x c)
  let Y : Fin m × Fin 2 × (Fin (2 * m) → Fin 3) → Fin (gamma m a).length → F := fun t y =>
    φ (snd2 m t.2.1 t.1 (gv m a y)) * ∏ c, le2 F (bb (t.2.2 c)) (gv m a y c)
  let Z : Fin m × Fin 2 × (Fin (2 * m) → Fin 3) → Fin (gamma m a).length → F := fun t z =>
    ∏ c, le2 F (gv m a z c) (aa (t.2.2 c) + bb (t.2.2 c))
  have hcard : (Finset.univ : Finset (Fin m × Fin 2 × (Fin (2 * m) → Fin 3))).card =
      m * (2 * 3 ^ (2 * m)) := by
    simp [Finset.card_univ, Fintype.card_prod]
  rw [← hcard]
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum Finset.univ X Y Z ?_
  funext x y z
  simp only [Finset.sum_apply, Tensor.pure, X, Y, Z]
  rw [tensor_eq, Fintype.sum_prod_type]
  have inner : ∀ l : Fin m, ∀ h : Fin 2,
      ∑ σ : Fin (2 * m) → Fin 3, φ (fst2 m h l (gv m a x)) * (∏ c, le2 F (aa (σ c)) (gv m a x c)) *
        (φ (snd2 m h l (gv m a y)) * ∏ c, le2 F (bb (σ c)) (gv m a y c)) *
        (∏ c, le2 F (gv m a z c) (aa (σ c) + bb (σ c))) =
      φ (fst2 m h l (gv m a x) * snd2 m h l (gv m a y)) *
        (if gv m a z = gv m a x + gv m a y then 1 else 0) := by
    intro l h
    rw [← group_sum F (gv m a x) (gv m a y) (gv m a z), Finset.mul_sum, map_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp only [Fintype.sum_prod_type, inner]
  rw [polar_eq m a hm]
  simp only [Fin.sum_univ_two, fst2, snd2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  split_ifs
  · simp only [mul_one, map_sum, map_add, map_mul]
    rfl
  · simp


/-- The pairs `i < j` of basis elements with `[e_i, e_j] ≠ 0`. -/
noncomputable def Pairs (m a : ℕ) : Finset (Fin (gamma m a).length × Fin (gamma m a).length) :=
  Finset.univ.filter fun t => t.1 < t.2 ∧ polar m a (gv m a t.1) (gv m a t.2) = 1

theorem polar_swap' (m a : ℕ) (u v : Fin (2 * m) → ZMod 2) : polar m a u v = polar m a v u :=
  (polar_swap m a u v).symm

theorem quad_ne_zero_vec {m a : ℕ} (u : Fin (2 * m) → ZMod 2) (hu : quadForm m a u = 1) : u ≠ 0 := by
  rintro rfl
  simp [quadForm] at hu

theorem polar_zmod (m a : ℕ) (u v : Fin (2 * m) → ZMod 2) :
    polar m a u v = 0 ∨ polar m a u v = 1 := by
  generalize polar m a u v = z
  have hlt : z.val < 2 := ZMod.val_lt z
  by_cases h : z.val = 0
  · exact Or.inl ((ZMod.val_eq_zero z).mp h)
  · right
    rw [← ZMod.natCast_zmod_val z, show z.val = 1 by omega, Nat.cast_one]

/-- The indicator of `x = i`. -/
def ind (F : Type) [Field F] {L : ℕ} (x i : Fin L) : F := if x = i then 1 else 0

theorem gv_add_cancel {m a : ℕ} {x z k : Fin (gamma m a).length}
    (e : gv m a z = gv m a x + gv m a k) : gv m a k = gv m a z + gv m a x := by
  rw [e, add_comm (gv m a x), add_assoc, add_self_vec, add_zero]

/-- The sum over the pairs, for two equal or two different basis elements. -/
theorem pair_sum (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 2 ≤ m)
    (x y z : Fin (gamma m a).length) :
    ∑ t ∈ Pairs m a, (ind F x t.1 + ind F x t.2) * (ind F y t.1 + ind F y t.2) *
      (if gv m a z = gv m a t.1 + gv m a t.2 then 1 else 0) =
    if x = y then ZMod.castHom (dvd_refl 2) F (polar m a (gv m a x) (gv m a z))
    else (if gv m a z = gv m a x + gv m a y then
      ZMod.castHom (dvd_refl 2) F (polar m a (gv m a x) (gv m a y)) else 0) := by
  have hm0 : 0 < m := by omega
  have memP : ∀ t, t ∈ Pairs m a ↔ t.1 < t.2 ∧ polar m a (gv m a t.1) (gv m a t.2) = 1 := by
    intro t; simp [Pairs]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    by_cases hB : polar m a (gv m a x) (gv m a z) = 1
    · have hQ : quadForm m a (gv m a z + gv m a x) = 1 := by
        rw [quadForm_add, polar_swap, hB, quad_gv, quad_gv]; decide
      set j := idx m a (gv m a z + gv m a x) hQ with hj
      have hgj : gv m a j = gv m a z + gv m a x := gv_idx _ _ _ _
      have hjx : j ≠ x := by
        intro e
        rw [e] at hgj
        have h2 := congrArg (· + gv m a x) hgj
        simp only [add_assoc, add_self_vec, add_zero] at h2
        exact quad_ne_zero_vec _ (quad_gv m a z) h2.symm
      have hBj : polar m a (gv m a x) (gv m a j) = 1 := by
        rw [hgj, polar_add_right' m a hm0, polar_self m a, add_zero, hB]
      have hzj : gv m a z = gv m a x + gv m a j := by
        rw [hgj, add_comm (gv m a z), ← add_assoc, add_self_vec, zero_add]
      rw [hB, map_one]
      -- every other pair contributes zero
      have hother : ∀ t ∈ Pairs m a, t ≠ (min x j, max x j) →
          (ind F x t.1 + ind F x t.2) * (ind F x t.1 + ind F x t.2) *
            (if gv m a z = gv m a t.1 + gv m a t.2 then (1 : F) else 0) = 0 := by
        rintro ⟨i, k⟩ ht hne
        rw [memP] at ht
        by_cases hi : x = i
        · subst hi
          have hk : k ≠ j := by
            intro e; subst e
            exact hne (Prod.ext (by simp [min_eq_left ht.1.le]) (by simp [max_eq_right ht.1.le]))
          have : ¬ gv m a z = gv m a x + gv m a k := fun e => hk (gv_inj (by rw [hgj]; exact gv_add_cancel e))
          simp [this]
        · by_cases hk : x = k
          · subst hk
            have hi' : i ≠ j := by
              intro e; subst e
              exact hne (Prod.ext (by simp [min_eq_right ht.1.le]) (by simp [max_eq_left ht.1.le]))
            have : ¬ gv m a z = gv m a i + gv m a x := by
              intro e
              rw [add_comm] at e
              exact hi' (gv_inj (by rw [hgj]; exact gv_add_cancel e))
            simp [this]
          · simp [ind, hi, hk]
      rw [Finset.sum_eq_single (min x j, max x j) hother]
      · rcases lt_or_gt_of_ne hjx with hlt | hlt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          simp [ind, Ne.symm hjx, hzj, add_comm]
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          simp [ind, Ne.symm hjx, hzj]
      · intro h
        exfalso
        apply h
        rw [memP]
        rcases lt_or_gt_of_ne hjx with hlt | hlt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨hlt, by rw [polar_swap', hBj]⟩
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hlt, hBj⟩
    · have hB0 : polar m a (gv m a x) (gv m a z) = 0 := (polar_zmod m a _ _).resolve_right hB
      rw [hB0, map_zero]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [memP] at ht
      by_cases hz : gv m a z = gv m a t.1 + gv m a t.2
      · by_cases h1 : x = t.1
        · exfalso
          apply hB
          rw [hz, polar_add_right' m a hm0, ← h1, polar_self, zero_add, h1, ht.2]
        · by_cases h2 : x = t.2
          · exfalso
            apply hB
            rw [hz, polar_add_right' m a hm0, ← h2, polar_self, add_zero, h2, polar_swap', ht.2]
          · simp [ind, h1, h2]
      · simp [hz]
  · rw [ite_eq_right hxy]
    have hyx : ¬ y = x := fun e => hxy e.symm
    have hother : ∀ t ∈ Pairs m a, t ≠ (min x y, max x y) →
        (ind F x t.1 + ind F x t.2) * (ind F y t.1 + ind F y t.2) *
          (if gv m a z = gv m a t.1 + gv m a t.2 then (1 : F) else 0) = 0 := by
      rintro ⟨i, k⟩ ht hne
      rw [memP] at ht
      by_cases hi : x = i
      · subst hi
        by_cases hk : y = k
        · subst hk
          exact absurd (Prod.ext (by simp [min_eq_left ht.1.le]) (by simp [max_eq_right ht.1.le])) hne
        · simp [ind, hk, hyx]
      · by_cases hk : x = k
        · subst hk
          by_cases hi' : y = i
          · subst hi'
            exact absurd (Prod.ext (by simp [min_eq_right ht.1.le]) (by simp [max_eq_left ht.1.le])) hne
          · simp [ind, hi', hyx]
        · simp [ind, hi, hk]
    by_cases hB : polar m a (gv m a x) (gv m a y) = 1
    · rw [Finset.sum_eq_single (min x y, max x y) hother]
      · rcases lt_or_gt_of_ne hxy with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le, hB, map_one]
          simp [ind, hxy, hyx]
        · rw [min_eq_right hlt.le, max_eq_left hlt.le, hB, map_one]
          simp [ind, hxy, Ne.symm hxy, add_comm (gv m a x)]
      · intro h
        exfalso
        apply h
        rw [memP]
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hlt, hB⟩
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨hlt, by rw [polar_swap', hB]⟩
    · have hB0 : polar m a (gv m a x) (gv m a y) = 0 := (polar_zmod m a _ _).resolve_right hB
      rw [hB0, map_zero, ite_self]
      refine Finset.sum_eq_zero fun t ht => ?_
      by_cases ht0 : t = (min x y, max x y)
      · subst ht0
        rw [memP] at ht
        exfalso
        apply hB
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
          exact ht.2
        · rw [min_eq_right hlt.le, max_eq_left hlt.le] at ht
          rw [polar_swap']; exact ht.2
      · exact hother t ht ht0


/-- One product `(x_i + x_j)(y_i + y_j)` for each pair `i < j` with `[e_i, e_j] ≠ 0` and one
product `x_i y_i` for each `i`: rank at most `D + |Pairs|`. -/
theorem tensorRank_le_pairs (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 2 ≤ m) :
    tensorRank (tensor m a F) ≤ (gamma m a).length + (Pairs m a).card := by
  classical
  let φ := ZMod.castHom (dvd_refl 2) F
  let A : Fin (gamma m a).length ⊕ (Fin (gamma m a).length × Fin (gamma m a).length) →
      Fin (gamma m a).length → F := fun t x => match t with
    | .inl i => ind F x i
    | .inr p => ind F x p.1 + ind F x p.2
  let Cv : Fin (gamma m a).length ⊕ (Fin (gamma m a).length × Fin (gamma m a).length) →
      Fin (gamma m a).length → F := fun t z => match t with
    | .inl i => φ (polar m a (gv m a i) (gv m a z))
    | .inr p => if gv m a z = gv m a p.1 + gv m a p.2 then 1 else 0
  have hcard : ((Finset.univ : Finset (Fin (gamma m a).length)).disjSum (Pairs m a)).card =
      (gamma m a).length + (Pairs m a).card := by
    rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum _ A A Cv ?_
  funext x y z
  simp only [Finset.sum_apply, Tensor.pure, Finset.sum_disjSum, A, Cv]
  rw [pair_sum m a F hm x y z, tensor_eq]
  have hdiag : ∑ i : Fin (gamma m a).length, ind F x i * ind F y i *
      φ (polar m a (gv m a i) (gv m a z)) = if x = y then φ (polar m a (gv m a x) (gv m a z)) else 0 := by
    rw [Finset.sum_eq_single x (fun i _ hi => by simp [ind, Ne.symm hi]) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp [ind]
    · simp [ind, hxy, Ne.symm hxy]
  rw [hdiag]
  by_cases hxy : x = y
  · subst hxy
    have hz : ¬ gv m a z = gv m a x + gv m a x := by
      rw [add_self_vec]; exact quad_ne_zero_vec _ (quad_gv m a z)
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hz, ← two_mul, CharTwo.two_eq_zero, zero_mul]
  · rw [ite_eq_right hxy, ite_eq_right hxy, zero_add]

/-- For `u ∈ Γ` there are `c = 2^{2m-2} - (-1)^a 2^{m-1}` vectors `v ∈ Γ` with `B(u, v) = 1`. -/
theorem count_partners (m a : ℕ) (hm : 2 ≤ m) (u : Fin (2 * m) → ZMod 2)
    (hu : quadForm m a u = 1) :
    (((Finset.univ.filter fun v : Fin (2 * m) → ZMod 2 =>
      quadForm m a v = 1 ∧ polar m a u v = 1).card : ℕ) : ℚ) =
      2 ^ (2 * m - 2) - (-1) ^ a * 2 ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  obtain ⟨v0, -, hv0⟩ := exists_witness m a hm u hu
  have hB0 : polar m a u v0 = 1 := by rw [polar_swap', hv0]
  have hSB : ∑ v : Fin (2 * m) → ZMod 2, chi (polar m a u v) = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight v0) (fun v => chi (polar m a u v))
    simp only [Equiv.coe_addRight, polar_add_right' m a hm0, chi_add, hB0, chi_one, mul_neg,
      mul_one, Finset.sum_neg_distrib] at h
    linarith
  have hSQB : ∑ v : Fin (2 * m) → ZMod 2, chi (quadForm m a v) * chi (polar m a u v) =
      -(2 ^ m * (-1) ^ a) := by
    have e : ∀ v, chi (quadForm m a v) * chi (polar m a u v) = - chi (quadForm m a (v + u)) := by
      intro v
      rw [← chi_add, quadForm_add, polar_swap', hu]
      have h2 : ∀ z w : ZMod 2, z + w = (w - z - 1) + 1 := by decide
      rw [h2, chi_add, chi_one]
      ring_nf
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_neg_distrib,
      show ∑ x, chi (quadForm m a (x + u)) = ∑ x, chi (quadForm m a x) from
        Equiv.sum_comp (Equiv.addRight u) (fun v => chi (quadForm m a v)), sum_quad m a (by omega)]
  rw [Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ v : Fin (2 * m) → ZMod 2,
      (((if quadForm m a v = 1 ∧ polar m a u v = 1 then 1 else 0 : ℕ)) : ℚ) =
      (1 - chi (quadForm m a v) - chi (polar m a u v) +
        chi (quadForm m a v) * chi (polar m a u v)) / 4 := by
    intro v
    have h1 := ind_one (quadForm m a v)
    have h2 := ind_one (polar m a u v)
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_and]
    by_cases hq : quadForm m a v = 1
    · rw [ite_eq_left hq] at h1 ⊢
      have hc : chi (quadForm m a v) = -1 := by linarith
      rw [hc, h2]
      ring
    · rw [ite_eq_right hq] at h1 ⊢
      have hc : chi (quadForm m a v) = 1 := by linarith
      rw [hc]
      ring
  simp only [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hSB, hSQB, sum_quad m a (by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
  push_cast
  ring


theorem card_partners_idx (m a : ℕ) (hm : 2 ≤ m) (i : Fin (gamma m a).length) :
    (((Finset.univ.filter fun j : Fin (gamma m a).length =>
      polar m a (gv m a i) (gv m a j) = 1).card : ℕ) : ℚ) =
      2 ^ (2 * m - 2) - (-1) ^ a * 2 ^ (m - 1) := by
  rw [← count_partners m a hm (gv m a i) (quad_gv m a i)]
  congr 1
  apply Finset.card_bij (fun (j : Fin (gamma m a).length) _ => gv m a j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨quad_gv m a j, hj⟩
  · intro j _ j' _ h
    exact gv_inj h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨idx m a v hv.1, ?_, gv_idx m a v hv.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gv_idx]
    exact hv.2

theorem card_pairs (m a : ℕ) (hm : 2 ≤ m) :
    (((Pairs m a).card : ℕ) : ℚ) =
      (((gamma m a).length : ℕ) : ℚ) * (2 ^ (2 * m - 2) - (-1) ^ a * 2 ^ (m - 1)) / 2 := by
  let P := (Finset.univ : Finset (Fin (gamma m a).length × Fin (gamma m a).length)).filter
    fun t => polar m a (gv m a t.1) (gv m a t.2) = 1
  let Q := (Pairs m a).map (Equiv.prodComm _ _).toEmbedding
  have hsplit : P = Pairs m a ∪ Q := by
    ext ⟨i, j⟩
    simp only [P, Q, Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap]
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inl ⟨hij, h⟩
      · rw [polar_self] at h
        exact absurd h (by decide)
      · exact Or.inr ⟨hij, by rw [polar_swap']; exact h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · rw [polar_swap']; exact h
  have hdisj : Disjoint (Pairs m a) Q := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Q, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h1 h2
    exact absurd (h1.1.trans h2.1) (lt_irrefl _)
  have hcardP : P.card = 2 * (Pairs m a).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    ring
  have hsum : ((P.card : ℕ) : ℚ) = ∑ i : Fin (gamma m a).length,
      (((Finset.univ.filter fun j : Fin (gamma m a).length =>
        polar m a (gv m a i) (gv m a j) = 1).card : ℕ) : ℚ) := by
    simp only [P, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    rfl
  simp only [card_partners_idx m a hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [hcardP] at hsum
  push_cast at hsum
  linarith


/-- One coordinate of a degeneration of the group algebra of `𝔽_2` in characteristic two. -/
noncomputable def Qc (F : Type) [Field F] [CharP F 2] (p q r : ZMod 2) : Polynomial F :=
  let A := Polynomial.C (ZMod.castHom (dvd_refl 2) F p)
  let B := Polynomial.C (ZMod.castHom (dvd_refl 2) F q)
  if r = 0 then (1 + A + B) + Polynomial.X * (A + B + A * B) + Polynomial.X ^ 2 * (A * B)
  else (A + B) + Polynomial.X * (A * B)

/-- The first and second factors of the two terms. -/
noncomputable def al (F : Type) [Field F] [CharP F 2] (s : Fin 2) (p : ZMod 2) : Polynomial F :=
  if s = 0 then 1 + Polynomial.X * Polynomial.C (ZMod.castHom (dvd_refl 2) F p) else 1

/-- The third factors of the two terms. -/
noncomputable def ga (F : Type) [Field F] (s : Fin 2) (r : ZMod 2) : Polynomial F :=
  if s = 0 then (if r = 0 then 1 + Polynomial.X else 1) else -1

theorem two_terms (F : Type) [Field F] [CharP F 2] (p q r : ZMod 2) :
    ∑ s : Fin 2, al F s p * al F s q * ga F s r = Polynomial.X * Qc F p q r := by
  simp only [Fin.sum_univ_two, al, ga, Qc, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  split_ifs <;> ring

theorem zmod_table : ∀ p q r : ZMod 2,
    (if r = 0 then 1 + p + q else p + q) = if r = p + q then 1 else 0 := by
  decide

theorem Qc_zero (F : Type) [Field F] [CharP F 2] (p q r : ZMod 2) :
    (Qc F p q r).eval 0 = if r = p + q then 1 else 0 := by
  have h := congrArg (ZMod.castHom (dvd_refl 2) F) (zmod_table p q r)
  simp only [apply_ite (ZMod.castHom (dvd_refl 2) F), map_add, map_one, map_zero] at h
  simp only [Qc]
  split_ifs at h ⊢ <;> simp_all

/-- Border rank at most `2m · 4^m`: each factor `F[t]/(t^2)` of the group algebra has border
rank two. -/
theorem borderRank_le_group (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 0 < m) :
    borderRank (tensor m a F) ≤ m * (2 * 2 ^ (2 * m)) := by
  classical
  let φ := ZMod.castHom (dvd_refl 2) F
  let K := Polynomial F
  let FK := FractionRing (Polynomial F)
  let ι := Fin m × Fin 2 × (Fin (2 * m) → Fin 2)
  have hcard : (Finset.univ : Finset ι).card = m * (2 * 2 ^ (2 * m)) := by
    simp [ι, Finset.card_univ, Fintype.card_prod]
  rw [← hcard]
  refine HasPolynomialDegeneration.borderRank_le ⟨fun x y z => ∑ l : Fin m, ∑ h : Fin 2,
    Polynomial.C (φ (fst2 m h l (gv m a x))) * Polynomial.C (φ (snd2 m h l (gv m a y))) *
      ∏ c, Qc F (gv m a x c) (gv m a y c) (gv m a z c), ?_, ?_⟩
  · intro x y z
    rw [tensor_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Qc_zero]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    have hw : (∀ c ∈ Finset.univ, gv m a z c = gv m a x c + gv m a y c) ↔
        gv m a z = gv m a x + gv m a y := by
      simp only [Finset.mem_univ, true_implies, funext_iff, Pi.add_apply]
    simp only [hw]
    split_ifs
    · simp only [mul_one]
      rw [polar_eq m a hm, map_sum]
      simp only [Fin.sum_univ_two, fst2, snd2, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        map_add, map_mul]
      rfl
    · simp
  · let iX : FractionRing (Polynomial F) :=
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X
    have hX : iX ≠ 0 := by
      simp only [iX, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F)
        (FractionRing (Polynomial F)))]
      exact Polynomial.X_ne_zero
    have hXp : iX⁻¹ ^ (2 * m) * iX ^ (2 * m) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hX, one_pow]
    refine hasDecomposition_of_finsetSum
      (Finset.univ : Finset (Fin m × Fin 2 × (Fin (2 * m) → Fin 2)))
      (fun t x => algebraMap (Polynomial F) (FractionRing (Polynomial F))
        (Polynomial.C (φ (fst2 m t.2.1 t.1 (gv m a x))) * ∏ c, al F (t.2.2 c) (gv m a x c)))
      (fun t y => algebraMap (Polynomial F) (FractionRing (Polynomial F))
        (Polynomial.C (φ (snd2 m t.2.1 t.1 (gv m a y))) * ∏ c, al F (t.2.2 c) (gv m a y c)))
      (fun t z => iX⁻¹ ^ (2 * m) * algebraMap (Polynomial F) (FractionRing (Polynomial F))
        (∏ c, ga F (t.2.2 c) (gv m a z c))) ?_
    funext x y z
    simp only [Finset.sum_apply, Tensor.pure]
    rw [Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have key : ∑ σ : Fin (2 * m) → Fin 2, (∏ c, al F (σ c) (gv m a x c)) *
        (∏ c, al F (σ c) (gv m a y c)) * (∏ c, ga F (σ c) (gv m a z c)) =
        Polynomial.X ^ (2 * m) * ∏ c, Qc F (gv m a x c) (gv m a y c) (gv m a z c) := by
      have hpow : (Polynomial.X : Polynomial F) ^ (2 * m) = ∏ _c : Fin (2 * m), Polynomial.X := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow, ← Finset.prod_mul_distrib]
      simp only [← two_terms]
      rw [Fintype.prod_sum (fun c s => al F s (gv m a x c) * al F s (gv m a y c) *
        ga F s (gv m a z c))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have e1 : ∑ σ : Fin (2 * m) → Fin 2,
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.C (φ (fst2 m h l (gv m a x))) * ∏ c, al F (σ c) (gv m a x c)) *
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.C (φ (snd2 m h l (gv m a y))) * ∏ c, al F (σ c) (gv m a y c)) *
        (iX⁻¹ ^ (2 * m) * algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (∏ c, ga F (σ c) (gv m a z c))) =
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.C (φ (fst2 m h l (gv m a x)))) *
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (Polynomial.C (φ (snd2 m h l (gv m a y)))) * iX⁻¹ ^ (2 * m) *
        algebraMap (Polynomial F) (FractionRing (Polynomial F))
          (∑ σ : Fin (2 * m) → Fin 2, (∏ c, al F (σ c) (gv m a x c)) *
            (∏ c, al F (σ c) (gv m a y c)) * (∏ c, ga F (σ c) (gv m a z c))) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [map_mul]
      ring
    have hXp' : iX⁻¹ ^ (2 * m) *
        (algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X) ^ (2 * m) = 1 := hXp
    rw [e1, key]
    simp only [map_mul, map_pow]
    linear_combination (-(algebraMap (Polynomial F) (FractionRing (Polynomial F))
      (Polynomial.C (φ (fst2 m h l (gv m a x)))) *
      algebraMap (Polynomial F) (FractionRing (Polynomial F))
      (Polynomial.C (φ (snd2 m h l (gv m a y)))) *
      algebraMap (Polynomial F) (FractionRing (Polynomial F))
      (∏ c, Qc F (gv m a x c) (gv m a y c) (gv m a z c)))) * hXp'

theorem main (m a : ℕ) (F : Type) [Field F] [CharP F 2] (h_m : 2 ≤ m) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.kaplanskyTypeFourLieBracket m a F) : ℕ) : ℚ) ≤ (min ((((2 : ℚ) ^ ((2 * m) - 1)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1)))) + (((((2 : ℚ) ^ ((2 * m) - 1)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1)))) * (((2 : ℚ) ^ ((2 * m) - 2)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1))))) / (2 : ℚ))) (((2 : ℚ) * (m : ℚ)) * ((4 : ℚ) ^ m))) := by
  have hb : bilinearBorderRank (kaplanskyTypeFourLieBracket m a F) = borderRank (tensor m a F) := by
    rw [bilinearBorderRank_eq (KaplanskyTypeFourLieAlgebras.basis m a F)
      (KaplanskyTypeFourLieAlgebras.basis m a F) (KaplanskyTypeFourLieAlgebras.basis m a F)]
    exact congrArg borderRank (StructAlg.structureTensor_basis (T := tensor m a F))
  rw [hb]
  have hD : (((gamma m a).length : ℕ) : ℚ) =
      (((Finset.univ.filter fun u : Fin (2 * m) → ZMod 2 => quadForm m a u = 1).card : ℕ) : ℚ) := by
    exact_mod_cast length_gamma m a
  rw [card_quad m a (by omega)] at hD
  apply le_min
  · have h1 := (borderRank_le_tensorRank (tensor m a F)).trans (tensorRank_le_pairs m a F h_m)
    have h1' : ((borderRank (tensor m a F) : ℕ) : ℚ) ≤
        (((gamma m a).length : ℕ) : ℚ) + (((Pairs m a).card : ℕ) : ℚ) := by exact_mod_cast h1
    rw [card_pairs m a h_m, hD] at h1'
    linarith
  · have h2 := borderRank_le_group m a F (by omega)
    have h2' : ((borderRank (tensor m a F) : ℕ) : ℚ) ≤ ((m * (2 * 2 ^ (2 * m)) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at h2'
    rw [show (4 : ℚ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    linarith

end KaplanskyTypeFourLieAlgebras.R004473