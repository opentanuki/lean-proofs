import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Border.Degeneration

/-! Over every field, the one-layer boundary `S_λ` of `⟨a+1, b+1, c+1⟩` has border rank at most
`ab + bc + ca + max(a+b, b+c, c+a) + 1`. Write `S_λ` as a sum of its terms `x_ij y_jk z_ik`, one
for each triple `(i, j, k)` outside the core, so `(a+1)(b+1)(c+1) - abc` terms in all. Let
`m := min(a, b, c)`. For each `t < m`, the six terms with `i, j, k ∈ {t, last}` that are neither
`(t, t, t)` nor the corner form a copy of the one-layer boundary of `⟨2, 2, 2⟩` with `λ = 0`.
That tensor is a weighted degeneration of a tensor of rank 5: give the indices `x_10`, `y_10` and
`z_01` the weights `0`, `0` and `2` and all other indices the weight `1`. Copies for different
`t` share no term, so the border rank is at most `5m + ((a+1)(b+1)(c+1) - abc - 6m)`, which is
the bound since `a + b + c - m = max(a+b, b+c, c+a)`. -/

namespace MatrixAlgebras.R000130
open OpenTanuki Catalogue Polynomial Finset

section Weighted

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- A weighted degeneration. Let `M := ∑ t, A t ⊗ B t ⊗ C t` have rank at most `r`, and let
`w₁, w₂, w₃` be weights on the three index sets such that `M` vanishes where `w₁ i + w₂ j < w₃ o` and
equals `T` where `w₁ i + w₂ j = w₃ o`. If `T` vanishes off that face, then `T` has a polynomial
degeneration of length `r`. -/
theorem hasDeg_of_weighted {m n k r : ℕ} (F : Type*) [Field F] (T : Tensor m n k F)
    (A : Fin r → Fin m → F) (B : Fin r → Fin n → F) (C : Fin r → Fin k → F)
    (w₁ : Fin m → ℕ) (w₂ : Fin n → ℕ) (w₃ : Fin k → ℕ)
    (hlow : ∀ i j o, w₁ i + w₂ j < w₃ o → ∑ t, A t i * B t j * C t o = 0)
    (heq : ∀ i j o, w₁ i + w₂ j = w₃ o → ∑ t, A t i * B t j * C t o = T i j o)
    (hT : ∀ i j o, w₁ i + w₂ j ≠ w₃ o → T i j o = 0) :
    HasPolynomialDegeneration T r := by
  classical
  have hτ := tF_ne_zero F
  let M : Tensor m n k F := fun i j o => ∑ t, A t i * B t j * C t o
  let Q : Tensor m n k F[X] := fun i j o =>
    if w₃ o ≤ w₁ i + w₂ j then Polynomial.C (M i j o) * X ^ (w₁ i + w₂ j - w₃ o) else 0
  refine ⟨Q, fun i j o => ?_, ⟨?_⟩⟩
  · simp only [Q]
    split_ifs with h
    · rw [eval_mul, eval_C, eval_pow, eval_X]
      rcases Nat.lt_or_eq_of_le h with h' | h'
      · rw [zero_pow (by omega), mul_zero, hT i j o (by omega)]
      · rw [h', Nat.sub_self, pow_zero, mul_one]
        exact heq i j o h'.symm
    · rw [eval_zero, hT i j o (by omega)]
  · exact
    { a := fun t i => algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i
      b := fun t j => algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j
      c := fun t o => algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹
      coefficients := fun i j o => by
        have hsum : ∑ t, algebraMap F (FractionRing F[X]) (A t i) * tF F ^ w₁ i *
            (algebraMap F (FractionRing F[X]) (B t j) * tF F ^ w₂ j) *
            (algebraMap F (FractionRing F[X]) (C t o) * (tF F ^ w₃ o)⁻¹) =
            algebraMap F (FractionRing F[X]) (M i j o) *
              (tF F ^ (w₁ i + w₂ j) * (tF F ^ w₃ o)⁻¹) := by
          simp only [M, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add]
          ring
        rw [hsum]
        simp only [Q]
        split_ifs with h
        · rw [map_mul, map_pow, algebraMap_C_eq, ← pow_sub₀ _ hτ h]
          rfl
        · rw [show M i j o = 0 from hlow i j o (by omega), map_zero]
          simp }

end Weighted

section Closure

variable {L : Type*} [Field L] {m n k m' n' k' : ℕ}

theorem hpd_zero : HasPolynomialDegeneration (0 : Tensor m n k L) 0 :=
  HasPolynomialDegeneration.of_decomposition Decomposition.zero

/-- Degenerations add. -/
theorem hpd_add {T T' : Tensor m n k L} {r s : ℕ} (h : HasPolynomialDegeneration T r)
    (h' : HasPolynomialDegeneration T' s) : HasPolynomialDegeneration (T + T') (r + s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q + Q', fun i j o => ?_, ⟨?_⟩⟩
  · simp [hQ, hQ']
  · have e : (fun i j o => algebraMap L[X] (FractionRing L[X]) ((Q + Q') i j o)) =
        (fun i j o => algebraMap L[X] (FractionRing L[X]) (Q i j o)) +
          (fun i j o => algebraMap L[X] (FractionRing L[X]) (Q' i j o)) := by
      funext i j o
      simp
    rw [e]
    exact d.append d'

/-- Degenerations survive linear maps on the three modes. -/
theorem hpd_transform {T : Tensor m n k L} {r : ℕ} (h : HasPolynomialDegeneration T r)
    (P : Matrix (Fin m') (Fin m) L) (Q : Matrix (Fin n') (Fin n) L)
    (S : Matrix (Fin k') (Fin k) L) : HasPolynomialDegeneration (T.transform P Q S) r := by
  obtain ⟨U, hU, ⟨d⟩⟩ := h
  refine ⟨U.transform (P.map Polynomial.C) (Q.map Polynomial.C) (S.map Polynomial.C),
    fun i j o => ?_, ⟨?_⟩⟩
  · simp [Tensor.transform_apply, Polynomial.eval_finsetSum, hU]
  · have e : (fun i j o => algebraMap L[X] (FractionRing L[X])
        (U.transform (P.map Polynomial.C) (Q.map Polynomial.C) (S.map Polynomial.C) i j o)) =
        Tensor.transform (fun i j o => algebraMap L[X] (FractionRing L[X]) (U i j o))
          (P.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x))
          (Q.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x))
          (S.map fun x => algebraMap L[X] (FractionRing L[X]) (Polynomial.C x)) := by
      funext i j o
      simp [Tensor.transform_apply, map_sum, map_mul]
    rw [e]
    exact d.transform _ _ _

/-- Degenerations add over finite sums. -/
theorem hpd_sum {ι : Type*} (s : Finset ι) (U : ι → Tensor m n k L) (r : ι → ℕ)
    (h : ∀ x ∈ s, HasPolynomialDegeneration (U x) (r x)) :
    HasPolynomialDegeneration (∑ x ∈ s, U x) (∑ x ∈ s, r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hpd_zero : HasPolynomialDegeneration (0 : Tensor m n k L) 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hpd_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- A scaled pure tensor is a decomposition of length one. -/
theorem hpd_smul_pure (v : L) (x : Fin m → L) (y : Fin n → L) (z : Fin k → L) :
    HasPolynomialDegeneration (v • Tensor.pure x y z) 1 :=
  HasPolynomialDegeneration.of_decomposition
    { a := fun _ => v • x
      b := fun _ => y
      c := fun _ => z
      coefficients := fun i j o => by
        simp [Tensor.pure, mul_assoc] }

end Closure

section OneLayer

variable {F : Type*} [Field F]

/-- The coefficient of `x_ij y_jk` in the output `z_ik` of the one-layer boundary. -/
def cf (a b c : ℕ) (lam : F) (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)) : F :=
  if (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then 0
  else if (i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c then lam else 1

theorem olb_entry (a b c : ℕ) (lam : F) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
    (k k' : Fin (c + 1)) :
    Tensor.oneLayerBoundary F a b c lam (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
        (finProdFinEquiv (i', k')) =
      if i = i' ∧ j = j' ∧ k = k' then cf a b c lam i j k else 0 := by
  simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply, cf]

theorem pair_eq_iff {p q : ℕ} (i i' : Fin p) (j j' : Fin q) :
    finProdFinEquiv (i, j) = finProdFinEquiv (i', j') ↔ i = i' ∧ j = j' := by
  rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- The term `x_ij y_jk z_ik` of the index triple `s = (i, j, k)`. -/
noncomputable def E (a b c : ℕ) (s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) :
    Tensor ((a + 1) * (b + 1)) ((b + 1) * (c + 1)) ((a + 1) * (c + 1)) F :=
  Tensor.pure (Pi.single (finProdFinEquiv (s.1, s.2.1)) 1)
    (Pi.single (finProdFinEquiv (s.2.1, s.2.2)) 1) (Pi.single (finProdFinEquiv (s.1, s.2.2)) 1)

theorem E_apply (a b c : ℕ) (s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) (i i' : Fin (a + 1))
    (j j' : Fin (b + 1)) (k k' : Fin (c + 1)) :
    (E a b c s : Tensor _ _ _ F) (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
        (finProdFinEquiv (i', k')) =
      if s = (i, j, k) ∧ i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  obtain ⟨s1, s2, s3⟩ := s
  simp only [E, Tensor.pure, Pi.single_apply, pair_eq_iff, Prod.mk.injEq]
  by_cases h1 : i = s1 <;> by_cases h2 : j = s2 <;> by_cases h3 : k = s3 <;>
    by_cases h4 : j' = s2 <;> by_cases h5 : i' = s1 <;> by_cases h6 : k' = s3 <;>
    simp_all [eq_comm]

/-- The one-layer boundary is the sum of its terms. -/
theorem expand (a b c : ℕ) (lam : F) :
    Tensor.oneLayerBoundary F a b c lam =
      ∑ s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1), cf a b c lam s.1 s.2.1 s.2.2 • E a b c s := by
  funext x y z
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [olb_entry]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E_apply]
  rw [Fintype.sum_eq_single (i, j, k)]
  · by_cases h : i = i' ∧ j = j' ∧ k = k' <;> simp [h]
  · intro s hs
    simp [hs]

end OneLayer

section Cell

variable (F : Type*) [Field F]

/-- The factors of a rank-5 tensor whose weighted degeneration is the one-layer boundary of
`⟨2, 2, 2⟩` with `λ = 0`; the basis vectors are ordered `x_00, x_01, x_10, x_11` in each mode. -/
def cA : Fin 5 → Fin 4 → ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 1, 1], ![0, -1, 1, 0], ![0, 0, -1, 0]]

def cB : Fin 5 → Fin 4 → ℤ :=
  ![![0, -1, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 0], ![0, -1, 1, 0], ![0, 0, 1, 0]]

def cC : Fin 5 → Fin 4 → ℤ :=
  ![![1, 1, -1, 0], ![0, 1, -1, 1], ![0, 0, 1, 0], ![0, 1, -1, 0], ![0, 1, 0, 0]]

def w₁ : Fin 4 → ℕ := ![1, 1, 0, 1]
def w₃ : Fin 4 → ℕ := ![1, 2, 1, 1]

theorem cell_low : ∀ i j o : Fin 4, w₁ i + w₁ j < w₃ o →
    ∑ t : Fin 5, cA t i * cB t j * cC t o = 0 := by
  decide

theorem cell_eq : ∀ i j o : Fin 4, w₁ i + w₁ j = w₃ o →
    ∑ t : Fin 5, cA t i * cB t j * cC t o = Tensor.oneLayerBoundary ℤ 1 1 1 0 i j o := by
  decide

theorem cell_off : ∀ i j o : Fin 4, w₁ i + w₁ j ≠ w₃ o →
    Tensor.oneLayerBoundary ℤ 1 1 1 0 i j o = 0 := by
  decide

theorem cell_cast (i j o : Fin 4) :
    ∑ t : Fin 5, (cA t i : F) * (cB t j : F) * (cC t o : F) =
      ((∑ t : Fin 5, cA t i * cB t j * cC t o : ℤ) : F) := by
  push_cast
  rfl

/-- The one-layer boundary of `⟨2, 2, 2⟩` with `λ = 0` has border rank at most 5. -/
theorem cell_hpd : HasPolynomialDegeneration (Tensor.oneLayerBoundary F 1 1 1 0) 5 := by
  have hT : ∀ i j o, Tensor.oneLayerBoundary F 1 1 1 0 i j o =
      (Tensor.oneLayerBoundary ℤ 1 1 1 0 i j o : F) := fun i j o =>
    Tensor.oneLayerBoundary_eq_cast F 1 1 1 (lamZ := 0) (by simp) i j o
  refine hasDeg_of_weighted F _ (fun t i => (cA t i : F)) (fun t j => (cB t j : F))
    (fun t o => (cC t o : F)) w₁ w₁ w₃ ?_ ?_ ?_
  · intro i j o h
    rw [cell_cast, cell_low i j o h, Int.cast_zero]
  · intro i j o h
    rw [cell_cast, cell_eq i j o h, hT]
  · intro i j o h
    rw [hT, cell_off i j o h, Int.cast_zero]

end Cell

section Embed

variable {F : Type*} [Field F]

/-- The six index triples of the cell: not all `0` and not all `1`. -/
def cellSet : Finset (Fin 2 × Fin 2 × Fin 2) :=
  univ.filter fun u => u ≠ (0, 0, 0) ∧ u ≠ (1, 1, 1)

theorem card_cellSet : cellSet.card = 6 := by
  decide

/-- The one-layer boundary of `⟨2, 2, 2⟩` with `λ = 0` is the sum of the six terms of the cell. -/
theorem cell_expand :
    Tensor.oneLayerBoundary F 1 1 1 0 = ∑ u ∈ cellSet, (E 1 1 1 u : Tensor _ _ _ F) := by
  rw [expand, cellSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨p, q, r⟩ := u
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [cf]

/-- The index `t` for `0` and the last index for `1`. -/
def sel (n m : ℕ) (h : m ≤ n) (t : Fin m) (p : Fin 2) : Fin (n + 1) :=
  if p = 0 then ⟨t, by omega⟩ else Fin.last n

theorem sel_eq_iff {n m : ℕ} (h : m ≤ n) (t t' : Fin m) (p p' : Fin 2) :
    sel n m h t p = sel n m h t' p' ↔ p = p' ∧ (p = 0 → t = t') := by
  have ht := t.isLt
  have ht' := t'.isLt
  unfold sel
  fin_cases p <;> fin_cases p' <;> simp [Fin.ext_iff] <;> omega

/-- The index triple of the cell triple `u` in the copy of the cell at `t`. -/
def phi (a b c m : ℕ) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (t : Fin m)
    (u : Fin 2 × Fin 2 × Fin 2) : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) :=
  (sel a m ha t u.1, sel b m hb t u.2.1, sel c m hc t u.2.2)

theorem cf_phi {a b c m : ℕ} (lam : F) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (t : Fin m)
    {u : Fin 2 × Fin 2 × Fin 2} (hu : u ∈ cellSet) :
    cf a b c lam (phi a b c m ha hb hc t u).1 (phi a b c m ha hb hc t u).2.1
      (phi a b c m ha hb hc t u).2.2 = 1 := by
  have ht := t.isLt
  obtain ⟨p, q, r⟩ := u
  simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [phi, sel, cf] at hu ⊢ <;> omega

theorem not_core_phi {a b c m : ℕ} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (t : Fin m)
    {u : Fin 2 × Fin 2 × Fin 2} (hu : u ∈ cellSet) :
    ¬(((phi a b c m ha hb hc t u).1 : ℕ) < a ∧ ((phi a b c m ha hb hc t u).2.1 : ℕ) < b ∧
      ((phi a b c m ha hb hc t u).2.2 : ℕ) < c) := by
  obtain ⟨p, q, r⟩ := u
  simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [phi, sel] at hu ⊢

theorem phi_injOn {a b c m : ℕ} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) :
    Set.InjOn (fun x : Fin m × (Fin 2 × Fin 2 × Fin 2) => phi a b c m ha hb hc x.1 x.2)
      (↑(univ ×ˢ cellSet : Finset (Fin m × (Fin 2 × Fin 2 × Fin 2))) :
        Set (Fin m × (Fin 2 × Fin 2 × Fin 2))) := by
  rintro ⟨t, p, q, r⟩ hx ⟨t', p', q', r'⟩ hx' h
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
    Finset.mem_coe, cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
  simp only [phi, Prod.mk.injEq, sel_eq_iff] at h
  obtain ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, h3⟩⟩ := h
  have htt : t = t' := by
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all
  rw [htt]

/-- The embedding matrix of the first mode of the cell at `t`. -/
def embP (a b m : ℕ) (ha : m ≤ a) (hb : m ≤ b) (t : Fin m) :
    Matrix (Fin ((a + 1) * (b + 1))) (Fin ((1 + 1) * (1 + 1))) F := fun x x₀ =>
  if x = finProdFinEquiv (sel a m ha t (finProdFinEquiv.symm x₀).1,
    sel b m hb t (finProdFinEquiv.symm x₀).2) then 1 else 0

theorem embP_mulVec {a b m : ℕ} (ha : m ≤ a) (hb : m ≤ b) (t : Fin m) (p q : Fin (1 + 1)) :
    Matrix.mulVec (embP a b m ha hb t : Matrix _ _ F) (Pi.single (finProdFinEquiv (p, q)) 1) =
      Pi.single (finProdFinEquiv (sel a m ha t p, sel b m hb t q)) 1 := by
  funext x
  rw [Matrix.mulVec_single_one]
  simp [embP, Pi.single_apply]

/-- The copy of the cell at `t` is an image of the one-layer boundary of `⟨2, 2, 2⟩`. -/
theorem cell_copy {a b c m : ℕ} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (t : Fin m) :
    (Tensor.oneLayerBoundary F 1 1 1 0).transform (embP a b m ha hb t) (embP b c m hb hc t)
        (embP a c m ha hc t) =
      ∑ u ∈ cellSet, (E a b c (phi a b c m ha hb hc t u) : Tensor _ _ _ F) := by
  rw [cell_expand, Tensor.transform_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [E, Tensor.transform_pure, embP_mulVec, phi]

theorem hpd_copy {a b c m : ℕ} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (t : Fin m) :
    HasPolynomialDegeneration
      (∑ u ∈ cellSet, (E a b c (phi a b c m ha hb hc t u) : Tensor _ _ _ F)) 5 := by
  rw [← cell_copy]
  exact hpd_transform (cell_hpd F) _ _ _

end Embed

section Count

variable {F : Type*} [Field F]

/-- The core triples, whose terms the one-layer boundary omits. -/
abbrev core (a b c : ℕ) (s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) : Prop :=
  (s.1 : ℕ) < a ∧ (s.2.1 : ℕ) < b ∧ (s.2.2 : ℕ) < c

theorem card_core (a b c : ℕ) :
    (univ.filter fun s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => core a b c s).card =
      a * b * c := by
  have e : (univ.filter fun s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => core a b c s) =
      (univ : Finset (Fin a × Fin b × Fin c)).image
        (fun x => (x.1.castSucc, x.2.1.castSucc, x.2.2.castSucc)) := by
    ext ⟨i, j, k⟩
    simp only [core, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨hi, hj, hk⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩
    · rintro ⟨i', j', k', rfl, rfl, rfl⟩
      exact ⟨i'.isLt, j'.isLt, k'.isLt⟩
  rw [e, card_image_of_injective]
  · simp [card_univ, Fintype.card_prod, mul_assoc]
  · rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

theorem card_not_core (a b c : ℕ) :
    (univ.filter fun s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => ¬core a b c s).card =
      (a + 1) * (b + 1) * (c + 1) - a * b * c := by
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)))) (fun s => core a b c s)
  rw [card_core, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at h
  omega

theorem olb_le (a b c : ℕ) (lam : F) :
    borderRank (Tensor.oneLayerBoundary F a b c lam) ≤
      a * b + b * c + c * a + max (a + b) (max (b + c) (c + a)) + 1 := by
  set m := min a (min b c) with hm
  have ha : m ≤ a := min_le_left _ _
  have hb : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hc : m ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  set K := (univ ×ˢ cellSet : Finset (Fin m × (Fin 2 × Fin 2 × Fin 2))).image
    (fun x => phi a b c m ha hb hc x.1 x.2) with hK
  set U := univ.filter fun s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => ¬core a b c s with hU
  set Rs := (univ \ K).filter fun s : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) => ¬core a b c s
    with hRs
  have hKU : K ⊆ U := by
    intro s hs
    simp only [K, mem_image, mem_product, mem_univ, true_and] at hs
    obtain ⟨⟨t, u⟩, hu, rfl⟩ := hs
    simp only [U, mem_filter, mem_univ, true_and]
    exact not_core_phi ha hb hc t hu
  have hcardK : K.card = 6 * m := by
    rw [hK, card_image_of_injOn (phi_injOn ha hb hc), card_product, card_univ, Fintype.card_fin,
      card_cellSet, mul_comm]
  have hcardR : Rs.card = U.card - K.card := by
    have e : Rs = U \ K := by
      ext s
      simp only [Rs, U, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    rw [e, card_sdiff_of_subset hKU]
  have hle : K.card ≤ U.card := card_le_card hKU
  have hsplit : Tensor.oneLayerBoundary F a b c lam =
      (∑ s ∈ Rs, cf a b c lam s.1 s.2.1 s.2.2 • E a b c s) +
      ∑ t : Fin m, ∑ u ∈ cellSet, (E a b c (phi a b c m ha hb hc t u) : Tensor _ _ _ F) := by
    rw [expand, ← Finset.sum_sdiff (subset_univ K)]
    congr 1
    · symm
      apply Finset.sum_filter_of_ne
      intro s _ hne hcore
      apply hne
      obtain ⟨h1, h2, h3⟩ := hcore
      simp [cf, h1, h2, h3]
    · rw [hK, sum_image (phi_injOn ha hb hc), Finset.sum_product]
      refine sum_congr rfl fun t _ => sum_congr rfl fun u hu => ?_
      rw [cf_phi lam ha hb hc t hu, one_smul]
  have h1 := hpd_sum (univ : Finset (Fin m)) _ (fun _ => 5) (fun t _ => hpd_copy (F := F) ha hb hc t)
  have h2 := hpd_sum Rs (fun s => cf a b c lam s.1 s.2.1 s.2.2 • (E a b c s : Tensor _ _ _ F))
    (fun _ => 1) (fun s _ => by unfold E; exact hpd_smul_pure _ _ _ _)
  have h3 := (hpd_add h2 h1).borderRank_le
  rw [← hsplit] at h3
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  refine h3.trans ?_
  rw [hcardR, hcardK]
  rw [hcardK] at hle
  have hUc : U.card = (a + 1) * (b + 1) * (c + 1) - a * b * c := card_not_core a b c
  have hN : (a + 1) * (b + 1) * (c + 1) = a * b * c + (a * b + b * c + c * a) + a + b + c + 1 := by
    ring
  rw [hUc] at hle ⊢
  rw [hN] at hle ⊢
  omega

end Count

theorem main (R : Type) [Field R] (a b c : ℕ) (lam : R) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R a b c lam) ≤ (a * b + b * c + c * a + (max (a + b) ((max (b + c) (c + a)))) + 1) := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  exact olb_le a b c lam

end MatrixAlgebras.R000130