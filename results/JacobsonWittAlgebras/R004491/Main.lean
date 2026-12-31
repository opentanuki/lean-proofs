import Catalogue.JacobsonWittAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import Catalogue.Properties.Families.ModularLieAlgebras

/-! The degree-one Koszul flattening of the bracket of `W(n; 1)` with the first factor restricted to
`∂_1, x_1 ∂_1, x_1^2 ∂_1`. Left multiplication by `x_1^k ∂_1` sends `x_1^b x'^β ∂_1` to
`(b - k) x_1^{b+k-1} x'^β ∂_1` and `x_1^b x'^β ∂_j`, `j ≥ 2`, to `b x_1^{b+k-1} x'^β ∂_j`, so the
flattening splits into blocks, one for each `j` and each monomial `x'^β`. The `p^{n-1}` blocks with
`j = 1` are invertible: graded by `b - u` they consist of `3 × 3` blocks of determinant `4`, and the
boundary blocks are inverted by the same cofactors. Each of the `(n - 1) p^{n-1}` blocks with
`j ≥ 2` has a triangular `2p × 2p` minor with nonzero diagonal. Together they give a minor of size
`(2n + 1) p^n`, so twice the border rank, and so twice the tensor rank, is at least `2 n p^n + p^n`. -/


namespace JacobsonWittAlgebras.R004491
open OpenTanuki Catalogue

/-- The weights `-1, 0, 1`. -/
def wt (K : Type*) [Field K] : Fin 3 → K := ![-1, 0, 1]

/-- The pairs `(0, 1)`, `(0, 2)`, `(1, 2)` of indices of the Koszul flattening. -/
def pr : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The block of weight `w` of the Koszul flattening. -/
def Mk {K : Type*} [Field K] (w : K) (u P : Fin 3) : K :=
  (if u = (pr P).1 then w + wt K u - wt K (pr P).2 else 0) -
    (if u = (pr P).2 then w + wt K u - wt K (pr P).1 else 0)

/-- The cofactors of that block. -/
def cof {K : Type*} [Field K] (w : K) : Fin 3 → Fin 3 → K :=
  ![![(w - 1) * (w + 2), -(w + 1) ^ 2, (w + 1) * (w + 2)],
    ![(w - 2) * (w + 1), -((w - 1) * (w + 1)), (w - 1) * (w + 2)],
    ![(w - 2) * (w - 1), -(w - 1) ^ 2, (w - 2) * (w + 1)]]

/-- The block has determinant `4`. -/
theorem Mk_cof {K : Type*} [Field K] (w : K) (u u' : Fin 3) :
    ∑ P, Mk w u P * cof w u' P = if u = u' then 4 else 0 := by
  fin_cases u <;> fin_cases u' <;> simp [Fin.sum_univ_three, Mk, cof, pr, wt] <;> ring

section Local

variable {F : Type*} [Field F] (p : ℕ)

/-- Left multiplication by `x_1^k ∂_1` on `x_1^b x'^β ∂_1`: `(b - k) x_1^{b+k-1} x'^β ∂_1`. -/
def cW (k b z : ℕ) : F := if z + 1 = b + k then (b : F) - k else 0

/-- Left multiplication by `x_1^k ∂_1` on `x_1^b x'^β ∂_j`, `j ≥ 2`: `b x_1^{b+k-1} x'^β ∂_j`. -/
def cO (k b z : ℕ) : F := if z + 1 = b + k then (b : F) else 0

/-- The Koszul block of one module, rows `(u, b)` and columns `(P, z)`. -/
def KL (c : ℕ → ℕ → ℕ → F) : Matrix (Fin 3 × Fin p) (Fin 3 × Fin p) F := fun r q =>
  (if r.1 = (pr q.1).1 then c (pr q.1).2 r.2 q.2 else 0) -
    (if r.1 = (pr q.1).2 then c (pr q.1).1 r.2 q.2 else 0)

theorem KW_apply (u : Fin 3) (b : Fin p) (P : Fin 3) (z : Fin p) :
    KL p (cW (F := F)) (u, b) (P, z) =
      if (z : ℕ) + 1 + u = b + ((pr P).1 + (pr P).2) then Mk ((b : F) - u) u P else 0 := by
  fin_cases u <;> fin_cases P <;> simp [KL, cW, Mk, pr, wt] <;> split_ifs <;>
    first | rfl | ring

theorem sum_two_ite (u b s u' b' : ℕ) (A B : F) :
    ∑ z : Fin p, (if (z : ℕ) + 1 + u = b + s then A else 0) *
      (if (z : ℕ) + 1 + u' = b' + s then B else 0) =
      if u + 1 ≤ b + s ∧ b + s ≤ u + p ∧ b + u' = b' + u then A * B else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨b + s - u - 1, by omega⟩ : Fin p)]
    · rw [ite_eq_left (by simp only; omega), ite_eq_left (by simp only; omega)]
    · intro z hz
      rw [ite_eq_right (fun h' => hz (Fin.ext (by simp only; omega))), zero_mul]
  · refine Finset.sum_eq_zero fun z _ => ?_
    have hz := z.2
    by_cases h1 : (z : ℕ) + 1 + u = b + s
    · have h2 : ¬ ((z : ℕ) + 1 + u' = b' + s) := fun h2 => h ⟨by omega, by omega, by omega⟩
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

theorem term_eq [CharP F p] (hp : 5 ≤ p) (u u' P : Fin 3) (b b' : ℕ) (hb : b < p) (hb' : b' < p)
    (hw : b + u' = b' + u) :
    (if (u : ℕ) + 1 ≤ b + ((pr P).1 + (pr P).2) ∧ b + ((pr P).1 + (pr P).2) ≤ u + p then
      Mk ((b : F) - u) u P * (cof ((b : F) - u) u' P * 4⁻¹) else 0) =
      Mk ((b : F) - u) u P * (cof ((b : F) - u) u' P * 4⁻¹) := by
  split_ifs with h
  · rfl
  · symm
    have hp1 : ((p - 1 : ℕ) : F) = -1 := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, zero_sub, Nat.cast_one]
    fin_cases u <;> fin_cases P <;> fin_cases u' <;> simp [pr, Mk, cof, wt] at h hw ⊢ <;> (try omega)
    all_goals rcases (by omega : b = 0 ∨ b = p - 1) with rfl | rfl <;>
      first | (exfalso; omega) | (simp [hp1]; done) | (simp [hp1]; norm_num)

/-- The inverse of the Koszul block of a module spanned by `x_1^b x'^β ∂_1`. -/
noncomputable def BW : Matrix (Fin 3 × Fin p) (Fin 3 × Fin p) F := fun q r =>
  if (q.2 : ℕ) + 1 + r.1 = r.2 + ((pr q.1).1 + (pr q.1).2) then
    cof ((r.2 : F) - r.1) r.1 q.1 * 4⁻¹ else 0

theorem KW_mul_BW [CharP F p] (hp : 5 ≤ p) (h4 : (4 : F) ≠ 0) :
    KL p (cW (F := F)) * BW p = 1 := by
  ext ⟨u, b⟩ ⟨u', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [KW_apply, BW, sum_two_ite]
  rw [Matrix.one_apply]
  by_cases hw : (b : ℕ) + u' = b' + u
  · have hcast : ((b' : ℕ) : F) - ((u' : ℕ) : F) = ((b : ℕ) : F) - ((u : ℕ) : F) := by
      have := congrArg (Nat.cast : ℕ → F) hw
      push_cast at this
      linear_combination -this
    simp only [hw, and_true, hcast]
    rw [Finset.sum_congr rfl (fun P _ => term_eq p hp u u' P b b' b.2 b'.2 hw)]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, Mk_cof]
    by_cases hu : u = u'
    · subst hu
      have hbb : b = b' := Fin.ext (by omega)
      subst hbb
      simp [h4]
    · simp [hu]
  · rw [Finset.sum_eq_zero (fun P _ => ite_eq_right (fun h => hw h.2.2))]
    rw [ite_eq_right]
    intro e
    apply hw
    rw [Prod.mk.injEq] at e
    rw [e.1, e.2]

theorem natCast_ne_zero [CharP F p] {k : ℕ} (h0 : 0 < k) (hk : k < p) : (k : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

/-- The selected rows of the Koszul block of a module spanned by `x_1^b x'^β ∂_j`, `j ≥ 2`. -/
def sR (q : Fin 2 × Fin p) : Fin 3 × Fin p :=
  if (q.1 : ℕ) = 0 then
    (if (q.2 : ℕ) = 0 then (0, ⟨p - 2, by have := q.2.2; omega⟩) else (1, q.2))
  else (if (q.2 : ℕ) = 0 then (0, ⟨p - 1, by have := q.2.2; omega⟩) else (2, q.2))

/-- The selected columns, paired with the rows. -/
def sC (q : Fin 2 × Fin p) : Fin 3 × Fin p :=
  if (q.1 : ℕ) = 0 then
    (if (q.2 : ℕ) = 0 then (1, ⟨p - 1, by have := q.2.2; omega⟩)
      else (0, ⟨q.2 - 1, by have := q.2.2; omega⟩))
  else (if (q.2 : ℕ) = 0 then (0, ⟨p - 1, by have := q.2.2; omega⟩) else (2, q.2))

/-- The selected `2p × 2p` block. -/
def MO : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) F := (KL p (cO (F := F))).submatrix (sR p) (sC p)

theorem MO_zero (s s' : Fin 2) (b b' : Fin p) (h : (b' : ℕ) + p * s' < b + p * s) :
    MO p (F := F) (s, b) (s', b') = 0 := by
  have hb2 := b.2
  have hb2' := b'.2
  fin_cases s <;> fin_cases s' <;> by_cases hb : (b : ℕ) = 0 <;> by_cases hb' : (b' : ℕ) = 0 <;>
    simp [MO, sR, sC, KL, cO, pr, hb, hb'] at h ⊢
  all_goals first
    | (intro hc; exfalso; simp only [Fin.lt_def] at h; omega)
    | (intro hc; exfalso; omega)

theorem MO_diag [CharP F p] (hp : 5 ≤ p) (s : Fin 2) (b : Fin p) :
    MO p (F := F) (s, b) (s, b) ≠ 0 := by
  have hb2 := b.2
  fin_cases s <;> by_cases hb : (b : ℕ) = 0 <;> simp [MO, sR, sC, KL, cO, pr, hb]
  · exact ⟨by omega, natCast_ne_zero p (by omega) (by omega)⟩
  · exact ⟨by omega, natCast_ne_zero p (by omega) hb2⟩
  · exact natCast_ne_zero p (by omega) (by omega)
  · exact natCast_ne_zero p (by omega) hb2

theorem MO_det [CharP F p] (hp : 5 ≤ p) : (MO p (F := F)).det ≠ 0 := by
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm, Matrix.det_of_isUpperTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact MO_diag p hp _ _
  · intro i j hij
    obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have h := Fin.lt_def.mp hij
    simp only [id, finProdFinEquiv_apply_val] at h
    exact MO_zero p x.1 y.1 x.2 y.2 h

end Local

section Encoding

variable (n' p : ℕ)

/-- The index `(b, r) ↦ r + p^{n'} b` of `x_1^b x'^r` among the monomials. -/
def eP : Fin p × Fin (p ^ n') ≃ Fin (p ^ (n' + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' p n').symm)

/-- The index of `x_1^b x'^r ∂_{j+1}` in the basis of `W(n' + 1; 1)`. -/
def E (j : Fin (n' + 1)) (b : Fin p) (r : Fin (p ^ n')) : Fin ((n' + 1) * p ^ (n' + 1)) :=
  finProdFinEquiv (j, eP n' p (b, r))

theorem E_val (j : Fin (n' + 1)) (b : Fin p) (r : Fin (p ^ n')) :
    (E n' p j b r : ℕ) = (r + p ^ n' * b) + p ^ (n' + 1) * j := by
  simp [E, eP, finProdFinEquiv_apply_val]

theorem lt_pow (b : Fin p) (r : Fin (p ^ n')) : (r : ℕ) + p ^ n' * b < p ^ (n' + 1) := by
  have h1 := r.2
  have h2 := b.2
  calc (r : ℕ) + p ^ n' * b < p ^ n' + p ^ n' * b := by omega
    _ = p ^ n' * (b + 1) := by ring
    _ ≤ p ^ n' * p := Nat.mul_le_mul_left _ h2
    _ = p ^ (n' + 1) := by ring

theorem der_E (j : Fin (n' + 1)) (b : Fin p) (r : Fin (p ^ n')) :
    JacobsonWittAlgebras.der (n' + 1) p (E n' p j b r) = j := by
  have h := lt_pow n' p b r
  have hp : 0 < p ^ (n' + 1) := by omega
  rw [JacobsonWittAlgebras.der, E_val, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add]

theorem expo_E (j : Fin (n' + 1)) (b : Fin p) (r : Fin (p ^ n')) :
    JacobsonWittAlgebras.expo (n' + 1) p (E n' p j b r) = Fin.cons (b : ℕ) (digitsVec p n' r) := by
  have h := lt_pow n' p b r
  have hr := r.2
  have hp : 0 < p ^ (n' + 1) := by omega
  have hmod : (E n' p j b r : ℕ) % p ^ (n' + 1) = r + p ^ n' * b := by
    rw [E_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  funext s
  rw [JacobsonWittAlgebras.expo, hmod]
  refine Fin.cases ?_ (fun k => ?_) s
  · rw [digitsVec_succ_zero h, Fin.cons_zero]
    have hp' : 0 < p ^ n' := by omega
    rw [Nat.add_mul_div_left _ _ hp', Nat.div_eq_of_lt hr, zero_add]
  · rw [digitsVec_succ_succ, Fin.cons_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

end Encoding

section Tensor

variable (n' p : ℕ) {F : Type*} [Field F]

/-- The index of `x_1^u ∂_1`. -/
def aU (hp : 3 ≤ p) (u : Fin 3) : Fin ((n' + 1) * p ^ (n' + 1)) :=
  E n' p 0 ⟨u, by omega⟩ ⟨0, pow_pos (by omega) _⟩

theorem exists_val_eq {m : ℕ} (i : Fin m) (P : Fin m → Prop) :
    (∃ t : Fin m, (t : ℕ) = i ∧ P t) ↔ P i :=
  ⟨fun ⟨_t, h, ht⟩ => (Fin.ext h) ▸ ht, fun h => ⟨i, rfl, h⟩⟩

theorem digitsVec_zero (k : Fin n') : digitsVec p n' 0 k = 0 := by
  simp [digitsVec]

theorem digits_eq_iff (r r' : Fin (p ^ n')) :
    (∀ k : Fin n', digitsVec p n' r' k = digitsVec p n' r k) ↔ r' = r := by
  constructor
  · intro h
    exact Fin.ext (digitsVec_injective n' r'.2 r.2 (funext h))
  · rintro rfl k
    rfl

theorem T_apply (hp : 3 ≤ p) (u : Fin 3) (j j' : Fin (n' + 1)) (b b' : Fin p)
    (r r' : Fin (p ^ n')) :
    JacobsonWittAlgebras.tensor (n' + 1) p F (aU n' p hp u) (E n' p j b r) (E n' p j' b' r') =
      if j' = j ∧ r' = r then (if (j : ℕ) = 0 then cW (F := F) u b b' else cO u b b') else 0 := by
  simp only [JacobsonWittAlgebras.tensor, JacobsonWittAlgebras.part, aU, der_E, expo_E,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, digitsVec_zero, Fin.val_zero, Fin.val_inj, Fin.val_eq_zero_iff, exists_eq_left,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    add_zero, zero_add]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp only [Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte, add_zero]
    simp only [digits_eq_iff]
    by_cases h : j' = 0 ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := h
      simp only [true_and, and_true, ↓reduceIte, cW]
      rcases Nat.eq_zero_or_pos (u : ℕ) with hu0 | hu0 <;>
        rcases Nat.eq_zero_or_pos (b : ℕ) with hb0 | hb0 <;>
        split_ifs <;> first | ring1 | (exfalso; omega) | simp [hu0, hb0]
    · split_ifs <;> simp_all
  · simp only [Fin.cons_succ, digitsVec_zero, Fin.succ_ne_zero, ↓reduceIte, add_zero,
      one_ne_zero, and_false, Nat.le_zero, false_and,
      sub_zero, cO]
    simp only [digits_eq_iff]
    by_cases h : j' = k.succ ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := h
      simp only [true_and, and_true, ↓reduceIte]
      rcases Nat.eq_zero_or_pos (b : ℕ) with hb0 | hb0 <;>
        split_ifs <;> first | rfl | (exfalso; omega) | simp [hb0]
    · split_ifs <;> simp_all

end Tensor

section Koszul

variable (n' p : ℕ) (F : Type) [Field F]

/-- The restriction of the first factor to `∂_1, x_1 ∂_1, x_1^2 ∂_1`. -/
noncomputable def T3 (hp : 3 ≤ p) : Tensor 3 ((n' + 1) * p ^ (n' + 1)) ((n' + 1) * p ^ (n' + 1)) F :=
  Tensor.mapFirst (fun u x => if x = aU n' p hp u then 1 else 0)
    (JacobsonWittAlgebras.tensor (n' + 1) p F)

theorem T3_apply (hp : 3 ≤ p) (u : Fin 3) (y z : Fin ((n' + 1) * p ^ (n' + 1))) :
    T3 n' p F hp u y z = JacobsonWittAlgebras.tensor (n' + 1) p F (aU n' p hp u) y z := by
  simp only [T3, Tensor.mapFirst, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem K_apply (hp : 3 ≤ p) (u P : Fin 3) (j j' : Fin (n' + 1)) (b z : Fin p)
    (r r' : Fin (p ^ n')) :
    (T3 n' p F hp).koszulFirst (u, E n' p j b r) (pr P, E n' p j' z r') =
      if j' = j ∧ r' = r then
        (if (j : ℕ) = 0 then KL p (cW (F := F)) (u, b) (P, z) else KL p (cO (F := F)) (u, b) (P, z))
      else 0 := by
  have hlt : (pr P).1 < (pr P).2 := by fin_cases P <;> decide
  simp only [Tensor.koszulFirst, ite_eq_left hlt, T3_apply, T_apply, KL]
  split_ifs <;> simp

/-- The selected rows and columns: all of every module along `∂_1` and the `2p` chosen ones of
every module along `∂_j`, `j ≥ 2`. -/
abbrev Q := ((Fin 3 × Fin p) × Fin (p ^ n')) ⊕ ((Fin 2 × Fin p) × (Fin n' × Fin (p ^ n')))

def rowsQ : Q n' p → Fin 3 × Fin ((n' + 1) * p ^ (n' + 1))
  | Sum.inl ((u, b), r) => (u, E n' p 0 b r)
  | Sum.inr (q, (j, r)) => ((sR p q).1, E n' p j.succ (sR p q).2 r)

def colsQ : Q n' p → (Fin 3 × Fin 3) × Fin ((n' + 1) * p ^ (n' + 1))
  | Sum.inl ((P, z), r) => (pr P, E n' p 0 z r)
  | Sum.inr (q, (j, r)) => (pr (sC p q).1, E n' p j.succ (sC p q).2 r)

theorem submatrix_eq (hp : 3 ≤ p) :
    (T3 n' p F hp).koszulFirst.submatrix (rowsQ n' p) (colsQ n' p) =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ => KL p (cW (F := F))) 0 0
        (Matrix.blockDiagonal fun _ => MO p (F := F)) := by
  ext x y
  rcases x with ⟨⟨u, b⟩, r⟩ | ⟨q, ⟨j, r⟩⟩ <;> rcases y with ⟨⟨P, z⟩, r'⟩ | ⟨q', ⟨j', r'⟩⟩
  · simp only [Matrix.submatrix_apply, rowsQ, colsQ, K_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.blockDiagonal_apply', true_and, Fin.val_zero, ↓reduceIte]
    by_cases h : r = r'
    · subst h; simp
    · rw [ite_eq_right (fun e => h e.symm), ite_eq_right h]
  · simp only [Matrix.submatrix_apply, rowsQ, colsQ, K_apply, Matrix.fromBlocks_apply₁₂,
      Fin.succ_ne_zero, false_and, ↓reduceIte, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, rowsQ, colsQ, K_apply, Matrix.fromBlocks_apply₂₁,
      (Fin.succ_ne_zero j).symm, false_and, ↓reduceIte, Matrix.zero_apply]
  · simp only [Matrix.submatrix_apply, rowsQ, colsQ, K_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.blockDiagonal_apply', Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Fin.succ_inj,
      MO, Prod.mk.injEq]
    by_cases h : j = j' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right (fun e => h ⟨e.1.symm, e.2.symm⟩), ite_eq_right h]

theorem bound (hp : 5 ≤ p) [CharP F p] :
    (3 * p) * p ^ n' + (2 * p) * (n' * p ^ n') ≤
      2 * borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) := by
  have hp3 : 3 ≤ p := by omega
  have h4 : (4 : F) ≠ 0 := by
    have := natCast_ne_zero p (F := F) (k := 4) (by norm_num) (by omega)
    exact_mod_cast this
  have hdet : ((T3 n' p F hp3).koszulFirst.submatrix
      (rowsQ n' p ∘ (Fintype.equivFin (Q n' p)).symm)
      (colsQ n' p ∘ (Fintype.equivFin (Q n' p)).symm)).det ≠ 0 := by
    rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self, submatrix_eq,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal, Matrix.det_blockDiagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => MO_det p hp)
    exact Matrix.det_ne_zero_of_right_inverse (KW_mul_BW p hp h4)
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_det_ne_zero (T3 n' p F hp3) _ _ hdet
  have h2 : borderRank (T3 n' p F hp3) ≤ borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)
  have hc : Fintype.card (Q n' p) = (3 * p) * p ^ n' + (2 * p) * (n' * p ^ n') := by
    simp [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this, hc] at h
  omega

end Koszul

theorem main (n p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_n : 2 ≤ n) (h_p : 5 ≤ p) :
    (((n : ℚ) * ((p : ℚ) ^ n)) + ((⌈(((p : ℚ) ^ n) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearRank (Catalogue.jacobsonWittBracket n p F) : ℕ) : ℚ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := bound n' p F h_p
  have hb : bilinearBorderRank (jacobsonWittBracket (n' + 1) p F) =
      borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) := by
    rw [bilinearBorderRank_eq (JacobsonWittAlgebras.basis (n' + 1) p F)
      (JacobsonWittAlgebras.basis (n' + 1) p F) (JacobsonWittAlgebras.basis (n' + 1) p F)]
    exact congrArg borderRank
      (StructAlg.structureTensor_basis (T := JacobsonWittAlgebras.tensor (n' + 1) p F))
  have hr := bilinearBorderRank_le_bilinearRank (jacobsonWittBracket (n' + 1) p F)
  rw [hb] at hr
  have hr' : ((borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) : ℕ) : ℚ) ≤
      ((bilinearRank (jacobsonWittBracket (n' + 1) p F) : ℕ) : ℚ) := by exact_mod_cast hr
  have h' : ((3 * p * p ^ n' + 2 * p * (n' * p ^ n') : ℕ) : ℚ) ≤
      ((2 * borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  have hceil : ⌈((p : ℚ) ^ (n' + 1)) / 2⌉ ≤
      ((borderRank (JacobsonWittAlgebras.tensor (n' + 1) p F) : ℕ) : ℤ) -
        (((n' + 1) * p ^ (n' + 1) : ℕ) : ℤ) := by
    rw [Int.ceil_le]
    push_cast
    rw [pow_succ']
    linarith
  have hc := (Int.cast_le (R := ℚ)).mpr hceil
  push_cast at hc ⊢
  linarith

end JacobsonWittAlgebras.R004491