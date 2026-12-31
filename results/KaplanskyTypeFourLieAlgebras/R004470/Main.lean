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

/-! The basis of `Kap_{4,a}(2m)` is indexed by `Γ = {u ∈ 𝔽_2^{2m} : Q(u) = 1}`, of size
`D = 2^{2m-1} - (-1)^a 2^{m-1}` by a sign sum over the hyperbolic pairs. Every `e_w` is a bracket
`[e_u, e_{u+w}]`, so a third flattening contains an identity matrix of size `D`. For odd `a`, the
vectors `e_1`, `e_{m+1}`, `e_1 + e_{m+1}` lie in `Γ` and span a subalgebra; the degree-one Koszul
flattening restricted to them splits along the cosets of `{0, e_1, e_{m+1}, e_1 + e_{m+1}}`, and
each of the `2^{2m-3} + 2^{m-2}` cosets with three elements in `Γ` carries an invertible `8 × 8`
block, so twice the border rank, and so twice the tensor rank, is at least
`8 (2^{2m-3} + 2^{m-2}) = 8 r`. -/


namespace KaplanskyTypeFourLieAlgebras.R004470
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


theorem bb_eq (m a : ℕ) (F : Type) [Field F] [CharP F 2] :
    bilinearBorderRank (kaplanskyTypeFourLieBracket m a F) = borderRank (tensor m a F) := by
  rw [bilinearBorderRank_eq (KaplanskyTypeFourLieAlgebras.basis m a F)
    (KaplanskyTypeFourLieAlgebras.basis m a F) (KaplanskyTypeFourLieAlgebras.basis m a F)]
  exact congrArg borderRank (StructAlg.structureTensor_basis (T := tensor m a F))

/-- The border rank is at least `max(D, 4 r)`. -/
theorem max_le_bb (m a : ℕ) (F : Type) [Field F] [CharP F 2] (h_m : 2 ≤ m) :
    (max (((2 : ℚ) ^ ((2 * m) - 1)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1))))
      ((4 : ℚ) * (((2 : ℚ) ^ ((2 * m) - 3)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 2)))))) ≤
      ((borderRank (tensor m a F) : ℕ) : ℚ) := by
  have hD : (((gamma m a).length : ℕ) : ℚ) =
      (((Finset.univ.filter fun u : Fin (2 * m) → ZMod 2 => quadForm m a u = 1).card : ℕ) : ℚ) := by
    exact_mod_cast length_gamma m a
  rw [card_quad m a (by omega)] at hD
  have h1 : (((gamma m a).length : ℕ) : ℚ) ≤ ((borderRank (tensor m a F) : ℕ) : ℚ) := by
    exact_mod_cast length_le_borderRank m a F h_m
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have e1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have e2 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  have e3 : k + 2 - 1 = k + 1 := by omega
  have e4 : k + 2 - 2 = k := by omega
  rw [e1, e3] at hD
  rw [e1, e2, e3, e4]
  apply max_le
  · linarith
  · rcases Nat.even_or_odd a with ha | ha
    · rw [ha.neg_one_pow] at hD ⊢
      have : (2 : ℚ) ^ (k + 1) ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (4 : ℚ) * (2 ^ (2 * k + 1) - 1 * 2 ^ k) = 2 ^ (2 * k + 3) - 2 ^ (k + 2) := by ring
      linarith
    · rw [ha.neg_one_pow]
      have ha2 : (a : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr ha
      have hk := koszul_bound (k + 2) a F (by omega) ha2
      have hc := card_S3 (k + 2) a (by omega)
      rw [e2, e4] at hc
      have hk' : ((8 * Fintype.card (S3 (k + 2) a (by omega)) : ℕ) : ℚ) ≤
          ((2 * borderRank (tensor (k + 2) a F) : ℕ) : ℚ) := by exact_mod_cast hk
      push_cast at hk'
      rw [hc] at hk'
      linarith

theorem main (m a : ℕ) (F : Type) [Field F] [CharP F 2] (h_m : 2 ≤ m) :
    (max (((2 : ℚ) ^ ((2 * m) - 1)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1)))) ((4 : ℚ) * (((2 : ℚ) ^ ((2 * m) - 3)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 2)))))) ≤ ((OpenTanuki.bilinearRank (Catalogue.kaplanskyTypeFourLieBracket m a F) : ℕ) : ℚ) := by
  have h := max_le_bb m a F h_m
  have hr := bilinearBorderRank_le_bilinearRank (kaplanskyTypeFourLieBracket m a F)
  rw [bb_eq] at hr
  have hr' : ((borderRank (tensor m a F) : ℕ) : ℚ) ≤
      ((bilinearRank (kaplanskyTypeFourLieBracket m a F) : ℕ) : ℚ) := by exact_mod_cast hr
  exact h.trans hr'

end KaplanskyTypeFourLieAlgebras.R004470