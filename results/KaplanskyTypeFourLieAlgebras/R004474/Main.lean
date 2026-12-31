import Catalogue.KaplanskyTypeFourLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.Families.ModularLieAlgebras
import OpenTanuki.Catalogue.IntTables
import Mathlib.Algebra.BigOperators.Field

/-! The basis of `Kap_{4,a}(2m)` is indexed by `Γ = {u ∈ 𝔽_2^{2m} : Q(u) = 1}`. Summing the signs
`(-1)^Q(u)` pair by pair gives `(-1)^a 2^m`, so `|Γ| = 2^{2m-1} - (-1)^a 2^{m-1}`. For every
`w ∈ Γ` some `u ∈ Γ` has `B(u, w) = 1`, so `u + w ∈ Γ` and the output `e_w` contains the monomial
`x_u y_{u+w}` with coefficient `1`, which no other output contains; each output then needs an
operation of its own. -/


namespace KaplanskyTypeFourLieAlgebras.R004474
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

/-- Each output `e_w` of the bracket has its own monomial `x_u y_{u+w}` with coefficient `1`, so a
program needs at least one operation per basis element. -/
theorem le_total (m a : ℕ) (F : Type) [Field F] [CharP F 2] (hm : 2 ≤ m) :
    (gamma m a).length ≤ StraightLine.totalComplexity (coordinatePolynomialsIn
      (KaplanskyTypeFourLieAlgebras.basis m a F) (KaplanskyTypeFourLieAlgebras.basis m a F)
      (KaplanskyTypeFourLieAlgebras.basis m a F) (kaplanskyTypeFourLieBracket m a F)) := by
  have hm0 : 0 < m := by omega
  have e : coordinatePolynomialsIn (KaplanskyTypeFourLieAlgebras.basis m a F)
      (KaplanskyTypeFourLieAlgebras.basis m a F) (KaplanskyTypeFourLieAlgebras.basis m a F)
      (kaplanskyTypeFourLieBracket m a F) = (tensor m a F).bilinearPolynomial := by
    rw [← StructAlg.structureTensor_basis (T := tensor m a F)]
    rfl
  rw [e]
  let L := (gamma m a).length
  let g : ℕ → ℕ := fun i => (gamma m a).getD i 0
  have hgmem : ∀ k, k < L → g k ∈ gamma m a := fun k hk => by
    simp only [g]
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hginj : ∀ k k', k < L → k' < L → vec m (g k) = vec m (g k') → k = k' := by
    intro k k' hk hk' h
    have h1 := cast_digitsVec_injective (b := 2) (2 * m) (lt_of_mem_gamma (hgmem k hk))
      (lt_of_mem_gamma (hgmem k' hk')) (fun i => congrFun h i)
    simp only [g] at h1
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h1
    exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp h1
  have hidx : ∀ u : Fin (2 * m) → ZMod 2, quadForm m a u = 1 → ∃ k, k < L ∧ vec m (g k) = u := by
    intro u hu
    obtain ⟨t, ht, htu⟩ := exists_cast_digitsVec_eq (b := 2) (2 * m) u
    have hv : vec m t = u := funext htu
    have hmem : t ∈ gamma m a := by
      simp only [gamma, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨ht, hv ▸ hu⟩
    refine ⟨(gamma m a).idxOf t, List.idxOf_lt_length_of_mem hmem, ?_⟩
    simp only [g]
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
    exact hv
  choose! K hK using hidx
  have hw : ∀ c : Fin L, quadForm m a (vec m (g c)) = 1 := fun c => quad_of_mem_gamma (hgmem c c.2)
  choose U hU using fun c : Fin L => exists_witness m a hm (vec m (g c)) (hw c)
  have hV : ∀ c : Fin L, quadForm m a (U c + vec m (g c)) = 1 := by
    intro c
    rw [quadForm_add, (hU c).2, (hU c).1, hw c]
    decide
  have h2 : ∀ x : Fin (2 * m) → ZMod 2, x + x = 0 := fun x => by
    funext k
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (x k)
  let Tz : Tensor L L L ℤ := fun i j k =>
    if vec m (g k) = vec m (g i) + vec m (g j) then
      ((polar m a (vec m (g i)) (vec m (g j))).val : ℤ) else 0
  have hT : ∀ i j k, tensor m a F i j k = ((Tz i j k : ℤ) : F) := by
    intro i j k
    simp only [tensor, Tz, g]
    split_ifs
    · rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
    · simp
  have hsum : ∀ c : Fin L, vec m (g (K (U c))) + vec m (g (K (U c + vec m (g c)))) =
      vec m (g c) := by
    intro c
    rw [(hK _ (hU c).1).2, (hK _ (hV c)).2, ← add_assoc, h2, zero_add]
  refine Tensor.le_totalComplexity_of_intWitnesses F Tz (tensor m a F) hT (d := L)
    (fun c => c) (fun c => K (U c)) (fun c => K (U c + vec m (g c))) ?_ ?_
  · intro c d hcd
    unfold Tensor.entryNat
    split_ifs with h
    · simp only [Tz]
      rw [ite_eq_right]
      intro he
      rw [hsum c] at he
      exact hcd (Fin.ext (hginj c d c.2 d.2 he.symm))
    · rfl
  · intro c
    left
    unfold Tensor.entryNat
    rw [dite_eq_left ⟨(hK _ (hU c).1).1, (hK _ (hV c)).1, c.2⟩]
    simp only [Tz]
    rw [ite_eq_left (hsum c).symm, (hK _ (hU c).1).2, (hK _ (hV c)).2, polar_self_add m a hm0,
      (hU c).2]
    rfl

theorem main (m a : ℕ) (F : Type) [Field F] [CharP F 2] (h_m : 2 ≤ m) :
    (((2 : ℚ) ^ ((2 * m) - 1)) - (((-(1 : ℚ)) ^ a) * ((2 : ℚ) ^ (m - 1)))) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.kaplanskyTypeFourLieBracket m a F)) : ℕ) : ℚ) := by
  have h := le_total m a F h_m
  have h' : (((gamma m a).length : ℕ) : ℚ) ≤
      ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.KaplanskyTypeFourLieAlgebras.basis m a F) (Catalogue.kaplanskyTypeFourLieBracket m a F)) : ℕ) : ℚ) := by
    exact_mod_cast h
  have e : (((gamma m a).length : ℕ) : ℚ) =
      (((Finset.univ.filter fun u : Fin (2 * m) → ZMod 2 => quadForm m a u = 1).card : ℕ) : ℚ) := by
    exact_mod_cast length_gamma m a
  rw [e, card_quad m a (by omega)] at h'
  linarith

end KaplanskyTypeFourLieAlgebras.R004474