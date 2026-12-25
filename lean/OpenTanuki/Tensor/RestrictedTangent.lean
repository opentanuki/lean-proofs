import OpenTanuki.Tensor.FrozenDerivative
import OpenTanuki.Tensor.GenericJacobianRank

/-! The restricted tangent test for modified sums.

Let `K ⊆ F` be fields with `K` of characteristic zero. Let `x_{ih}` and `y_{ih}` be vectors in
`F^{n_i}`, for modes `i < 3` and terms `h < q`, whose coordinates are together algebraically
independent over `K`, and suppose that `F` is algebraic over the field they generate. Let `L_i` be
`n_i × n_i` matrices over `F` of ranks `p_i`, with images `E_i`, and let `Z` be the modified sum
`∑ h, (x_{0h} ⊗ x_{1h} ⊗ x_{2h} + L_0 y_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ L_1 y_{1h} ⊗ x_{2h} +
x_{0h} ⊗ x_{1h} ⊗ L_2 y_{2h})`.

The tangent map of the sum `∑ h, x_{0h} ⊗ x_{1h} ⊗ x_{2h}` sends an increment `δ = (δ_{ih})` of
the factors to `∑ h, (δ_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ δ_{1h} ⊗ x_{2h} + x_{0h} ⊗ x_{1h} ⊗
δ_{2h})`. Its matrix is the Jacobian matrix of the generic entries at the factors, so its rank is
at least every certified Jacobian rank `J` of the generic sum of `q` pure tensors in format
`n_0 × n_1 × n_2`. The frozen derivative of `Z` in the directions of the `y_{ih}` has as columns
the tangent images of the increments with a single nonzero slot `(i, h)`, whose value is a column
of `L_i`. So its rank is at least the dimension of the tangent image of the restricted
increments, those with `δ_{ih} ∈ E_i` for every slot.

Counting bounds this dimension from below. The restricted increments form a space of dimension
`q ∑ p_i`, and the kernel of the tangent map has dimension at most `q ∑ n_i - J`. The kernel
contains the termwise scalings: for a term `h` and modes `j ≠ j'`, the increment with `x_{jh}` in
slot `(j, h)` and `-x_{j'h}` in slot `(j', h)`. Fix a mode `i₀`. For every term `h` and mode
`j ≠ i₀` with `x_{jh} ∉ E_j`, the scaling between `j` and `i₀` is independent of the restricted
increments and of the other such scalings, since it is the only one with a component outside
`E_j` in slot `(j, h)`. If `p_j < n_j`, at most `p_j` of the vectors `x_{jh}` lie in `E_j`,
because any `n_j` of them are linearly independent. Put `m_j = q` if `p_j = n_j` and `m_j = p_j`
otherwise. Then there are at least `2q - ∑_{j ≠ i₀} m_j` such scalings, and the frozen rank is at
least `J - q ∑ f_i + 2q - ∑_{j ≠ i₀} m_j`, where `f_i = n_i - p_i`. For a mode `i₀` where `m` is
largest, this is the restricted tangent bound `J - q ∑ f_i + 2q - ∑ m_i + max_i m_i`.

The test follows from the frozen-derivative test. If the restricted tangent bound exceeds
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i)`, then `Z` has rank greater than `r` over `F`. -/

namespace OpenTanuki

open Cardinal Matrix Finset MvPolynomial

universe u v

/-! ## Generic vectors -/

section Generic

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]

/-- Generic vectors are linearly independent. Let `v_h`, for `h < q`, be vectors in `F^N` whose
coordinates are together algebraically independent over a field `K`. Then any `r ≤ N` distinct
vectors among them are linearly independent over `F`: the square matrix of their first `r`
coordinates has as determinant the value of the generic determinant, a nonzero polynomial. -/
theorem linearIndependent_of_algebraicIndependent {N q : ℕ} (v : Fin q → Vec N F)
    (hv : AlgebraicIndependent K fun hd : Fin q × Fin N => v hd.1 hd.2) {r : ℕ} (e : Fin r → Fin q)
    (he : Function.Injective e) (hr : r ≤ N) : LinearIndependent F fun t => v (e t) := by
  classical
  let g : Fin r × Fin r → F := fun ts => v (e ts.1) (Fin.castLE hr ts.2)
  have hg : AlgebraicIndependent K g := by
    refine hv.comp (fun ts : Fin r × Fin r => (e ts.1, Fin.castLE hr ts.2)) ?_
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (Fin.castLE_injective hr h.2)
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun t s => g (t, s)
  have hM : M.det ≠ 0 := by
    have h1 : aeval g (det (mvPolynomialX (Fin r) (Fin r) K)) = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext t s
      simp [mvPolynomialX, M]
    rw [← h1]
    intro h0
    exact det_mvPolynomialX_ne_zero (Fin r) K (hg (h0.trans (map_zero _).symm))
  have hrows := linearIndependent_rows_of_det_ne_zero hM
  refine LinearIndependent.of_comp (LinearMap.funLeft F F (Fin.castLE hr)) ?_
  convert hrows using 1
  funext t
  rfl

open Classical in
/-- Few generic vectors lie in a small subspace. Let `v_h`, for `h < q`, be vectors in `F^N`
whose coordinates are together algebraically independent over a field `K`, and let `E` be a
subspace of `F^N` of dimension `d < N`. Then at most `d` of the vectors `v_h` lie in `E`. -/
theorem card_filter_mem_le {N q : ℕ} (v : Fin q → Vec N F)
    (hv : AlgebraicIndependent K fun hd : Fin q × Fin N => v hd.1 hd.2)
    (E : Submodule F (Vec N F)) {d : ℕ} (hE : Module.finrank F E = d) (hd : d < N) :
    (Finset.univ.filter fun h => v h ∈ E).card ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun h => v h ∈ E)
    (n := d + 1) hlt
  let e := T.orderEmbOfFin hT
  have hli := linearIndependent_of_algebraicIndependent v hv e e.injective hd
  have hmem : ∀ t, v (e t) ∈ E := fun t => by
    have := hTS (T.orderEmbOfFin_mem hT t)
    simpa using this
  let w : Fin (d + 1) → E := fun t => ⟨v (e t), hmem t⟩
  have hw : LinearIndependent F w := LinearIndependent.of_comp E.subtype hli
  have := hw.fintype_card_le_finrank
  rw [Fintype.card_fin, hE] at this
  omega

end Generic

/-! ## Independence of the pivot scalings -/

section Pivot

variable {F : Type v} [Field F]

/-- Pivot scalings are independent of restricted increments. Let `M_i`, for `i` in a finite set of
modes, be vector spaces over `F`, let `b_i` be a linearly independent family in `M_i` with span
`E_i`, let `x_i ∈ M_i` and fix a mode `i₀`. In `∏ i, M_i` consider the vectors `b_{i t}` placed in
mode `i`, together with the vectors `x_j` in mode `j` minus `x_{i₀}` in mode `i₀`, for the modes
`j ≠ i₀` with `x_j ∉ E_j`. Then all these vectors are linearly independent. -/
theorem linearIndependent_pivotFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] {p : ι → ℕ} (b : (i : ι) → Fin (p i) → M i)
    (hb : ∀ i, LinearIndependent F (b i)) (x : (i : ι) → M i) (i₀ : ι) :
    LinearIndependent F (Sum.elim
      (fun it : Σ i, Fin (p i) => (Pi.single it.1 (b it.1 it.2) : (i : ι) → M i))
      (fun j : {j : ι // j ≠ i₀ ∧ x j ∉ Submodule.span F (Set.range (b j))} =>
        Pi.single j.1 (x j.1) - Pi.single i₀ (x i₀))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hJ : ∀ j, g (Sum.inr j) = 0 := by
    intro j
    have hj := congrFun hg j.1
    rw [Fintype.sum_sum_type] at hj
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.sub_apply, Pi.zero_apply, smul_sub, Pi.single_eq_of_ne j.2.1, smul_zero, sub_zero] at hj
    have hA : ∑ it : Σ i, Fin (p i), g (Sum.inl it) • (Pi.single it.1 (b it.1 it.2) :
        (i : ι) → M i) j.1 ∈ Submodule.span F (Set.range (b j.1)) := by
      refine Submodule.sum_mem _ fun it _ => ?_
      obtain ⟨i, t⟩ := it
      rcases eq_or_ne i j.1 with rfl | hij
      · rw [Pi.single_eq_same]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · rw [Pi.single_eq_of_ne' hij, smul_zero]
        exact Submodule.zero_mem _
    have hB : ∑ j' : {j : ι // j ≠ i₀ ∧ x j ∉ Submodule.span F (Set.range (b j))},
        g (Sum.inr j') • (Pi.single j'.1 (x j'.1) : (i : ι) → M i) j.1 = g (Sum.inr j) • x j.1 := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro j' _ hne
        rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)), smul_zero]
      · simp
    rw [hB] at hj
    by_contra hne
    apply j.2.2
    have h1 := eq_neg_of_add_eq_zero_right hj
    have h2 : x j.1 = (g (Sum.inr j))⁻¹ • -∑ it : Σ i, Fin (p i), g (Sum.inl it) •
        (Pi.single it.1 (b it.1 it.2) : (i : ι) → M i) j.1 := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hA)
  have hA : ∑ it : Σ i, Fin (p i), g (Sum.inl it) • (Pi.single it.1 (b it.1 it.2) :
      (i : ι) → M i) = 0 := by
    rw [Fintype.sum_sum_type] at hg
    simpa [hJ] using hg
  have hind := Pi.linearIndependent_single (R := F) b hb
  rw [Fintype.linearIndependent_iff] at hind
  rintro (it | j)
  · exact hind (fun it => g (Sum.inl it)) hA it
  · exact hJ j

end Pivot

/-! ## The tangent map -/

section Tangent

variable {F : Type v} [Field F] {n : Fin 3 → ℕ} {q : ℕ}

/-- The matrix of the tangent map of a sum of pure tensors. For factors `x_{ih}`, its rows are the
positions `(a, b, c)` and its columns are the factor coordinates. The column of the coordinate `d`
of `x_{0h}` has the entry `(x_{1h})_b (x_{2h})_c` at the positions with `a = d` and zero elsewhere,
and similarly for the two other modes. -/
def tangentMatrix (x : (i : Fin 3) → Fin q → Vec (n i) F) :
    Matrix (Fin (n 0) × Fin (n 1) × Fin (n 2)) (FactorCoord (n 0) (n 1) (n 2) q) F :=
  Matrix.of fun p k => match k with
    | (h, Sum.inl d) => if d = p.1 then x 1 h p.2.1 * x 2 h p.2.2 else 0
    | (h, Sum.inr (Sum.inl d)) => if d = p.2.1 then x 0 h p.1 * x 2 h p.2.2 else 0
    | (h, Sum.inr (Sum.inr d)) => if d = p.2.2 then x 0 h p.1 * x 1 h p.2.1 else 0

/-- The tangent matrix is the Jacobian matrix of the generic entries evaluated at the factors. -/
theorem jacobianMatrix_map_aeval_genericEntries {K : Type*} [CommRing K] [Algebra K F]
    (x : (i : Fin 3) → Fin q → Vec (n i) F) :
    (jacobianMatrix (genericEntries K (n 0) (n 1) (n 2) q)).map
      (aeval (factorCoords (x 0) (x 1) (x 2))) = tangentMatrix x := by
  ext p ⟨h, d | d | d⟩
  · rw [Matrix.map_apply, jacobianMatrix_apply, pderiv_genericEntries_inl]
    simp only [tangentMatrix, Matrix.of_apply]
    split_ifs <;> simp [factorCoords]
  · rw [Matrix.map_apply, jacobianMatrix_apply, pderiv_genericEntries_inr_inl]
    simp only [tangentMatrix, Matrix.of_apply]
    split_ifs <;> simp [factorCoords]
  · rw [Matrix.map_apply, jacobianMatrix_apply, pderiv_genericEntries_inr_inr]
    simp only [tangentMatrix, Matrix.of_apply]
    split_ifs <;> simp [factorCoords]

/-- An increment of the factors, `δ_{ih} ∈ F^{n_i}` for terms `h` and modes `i`, written as a family
indexed by the factor coordinates. -/
def incrCoords (v : Fin q → (i : Fin 3) → Vec (n i) F) : FactorCoord (n 0) (n 1) (n 2) q → F :=
  factorCoords (fun h => v h 0) (fun h => v h 1) (fun h => v h 2)

/-- The coordinates of increments, as a linear map. -/
def incrCoordsₗ :
    (Fin q → (i : Fin 3) → Vec (n i) F) →ₗ[F] (FactorCoord (n 0) (n 1) (n 2) q → F) where
  toFun := incrCoords
  map_add' v w := by funext k; rcases k with ⟨h, d | d | d⟩ <;> rfl
  map_smul' c v := by funext k; rcases k with ⟨h, d | d | d⟩ <;> rfl

omit [Field F] in
/-- Increments are determined by their coordinates. -/
theorem incrCoords_injective : Function.Injective (incrCoords (F := F) (n := n) (q := q)) := by
  intro v w hvw
  funext h i d
  fin_cases i
  · exact congrFun hvw (h, Sum.inl d)
  · exact congrFun hvw (h, Sum.inr (Sum.inl d))
  · exact congrFun hvw (h, Sum.inr (Sum.inr d))

/-- The tangent map. The tangent matrix maps an increment `δ` to the tensor
`∑ h, (δ_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ δ_{1h} ⊗ x_{2h} + x_{0h} ⊗ x_{1h} ⊗ δ_{2h})`. -/
theorem tangentMatrix_mulVec (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (v : Fin q → (i : Fin 3) → Vec (n i) F) (p : Fin (n 0) × Fin (n 1) × Fin (n 2)) :
    (tangentMatrix x *ᵥ incrCoords v) p = ∑ h, (v h 0 p.1 * x 1 h p.2.1 * x 2 h p.2.2 +
      x 0 h p.1 * v h 1 p.2.1 * x 2 h p.2.2 + x 0 h p.1 * x 1 h p.2.1 * v h 2 p.2.2) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    tangentMatrix, Matrix.of_apply, incrCoords, factorCoords, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The factor coordinate of the coordinate `d` of mode `i` in term `h`. -/
def coordOf (h : Fin q) : (i : Fin 3) → Fin (n i) → FactorCoord (n 0) (n 1) (n 2) q
  | 0, d => (h, Sum.inl d)
  | 1, d => (h, Sum.inr (Sum.inl d))
  | 2, d => (h, Sum.inr (Sum.inr d))

/-- The tangent image of a column of `L_i` placed in the slot of mode `i` and term `h` is the column
of the frozen derivative `frozenOpp` at the corresponding coordinate of the opposite factors. -/
theorem tangentMatrix_mulVec_single_col (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (i : Fin 3) (d : Fin (n i)) :
    tangentMatrix x *ᵥ incrCoords (Pi.single h (Pi.single i ((L i).col d))) =
      (frozenOpp x L).col (coordOf h i d) := by
  funext p
  rw [tangentMatrix_mulVec]
  fin_cases i <;> simp [Pi.single_apply, frozenOpp, coordOf, Matrix.col, ite_apply]

/-- Scaling directions. The tangent image of the factor `x_{ih}` placed in its own slot is the pure
tensor `x_{0h} ⊗ x_{1h} ⊗ x_{2h}`, for each of the three modes `i`. So the differences of two such
increments of one term lie in the kernel of the tangent map. -/
theorem tangentMatrix_mulVec_single_self (x : (i : Fin 3) → Fin q → Vec (n i) F) (h : Fin q)
    (i : Fin 3) :
    tangentMatrix x *ᵥ incrCoords (Pi.single h (Pi.single i (x i h))) =
      fun p => x 0 h p.1 * x 1 h p.2.1 * x 2 h p.2.2 := by
  funext p
  rw [tangentMatrix_mulVec]
  fin_cases i <;> simp [Pi.single_apply, ite_apply]

end Tangent

/-! ## The restricted tangent bound -/

section Bound

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] {n : Fin 3 → ℕ} {q : ℕ}

/-- The coordinates of the factors of one mode are algebraically independent whenever all factor
coordinates are. -/
theorem algebraicIndependent_mode {x : (i : Fin 3) → Fin q → Vec (n i) F}
    (hx : AlgebraicIndependent K (factorCoords (x 0) (x 1) (x 2))) :
    ∀ j : Fin 3, AlgebraicIndependent K fun hd : Fin q × Fin (n j) => x j hd.1 hd.2
  | 0 => by
    have := hx.comp (fun hd : Fin q × Fin (n 0) =>
      ((hd.1, Sum.inl hd.2) : FactorCoord (n 0) (n 1) (n 2) q)) fun a b h => by
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2
    exact this
  | 1 => by
    have := hx.comp (fun hd : Fin q × Fin (n 1) =>
      ((hd.1, Sum.inr (Sum.inl hd.2)) : FactorCoord (n 0) (n 1) (n 2) q)) fun a b h => by
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2
    exact this
  | 2 => by
    have := hx.comp (fun hd : Fin q × Fin (n 2) =>
      ((hd.1, Sum.inr (Sum.inr hd.2)) : FactorCoord (n 0) (n 1) (n 2) q)) fun a b h => by
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2
    exact this

/-- The restricted tangent bound for the frozen derivative. Let the coordinates of the factors
`x_{ih}` be algebraically independent over a field `K`, let the maps `L_i` have ranks `p_i`, and
put `m_i = q` if `p_i = n_i` and `m_i = p_i` otherwise. Then for every mode `i₀`, the frozen
derivative `frozenOpp` of the modified sum in the directions of the opposite factors satisfies
`rank (tangent) + q ∑ p_i + 2 q ≤ rank (frozenOpp) + q ∑ n_i + ∑_{i ≠ i₀} m_i`. -/
theorem le_rank_frozenOpp (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : AlgebraicIndependent K (factorCoords (x 0) (x 1) (x 2)))
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin 3 → ℕ)
    (hp : ∀ i, (L i).rank = p i) (m : Fin 3 → ℕ) (hm : ∀ i, m i = if p i = n i then q else p i)
    (i₀ : Fin 3) :
    (tangentMatrix x).rank + q * ∑ i, p i + 2 * q ≤
      (frozenOpp x L).rank + q * ∑ i, n i + ∑ i ∈ Finset.univ.erase i₀, m i := by
  classical
  have hsel : ∀ i, ∃ sel : Fin (p i) → Fin (n i), LinearIndependent F ((L i).col ∘ sel) :=
    fun i => exists_linearIndependent_comp_of_le_finrank (L i).col
      (by rw [← rank_eq_finrank_span_cols, hp i])
  choose sel hsel using hsel
  let b : (i : Fin 3) → Fin (p i) → Vec (n i) F := fun i t => (L i).col (sel i t)
  have hb : ∀ i, LinearIndependent F (b i) := hsel
  let E : (i : Fin 3) → Submodule F (Vec (n i) F) := fun i => Submodule.span F (Set.range (b i))
  have hE : ∀ i, Module.finrank F (E i) = p i := fun i => by
    rw [finrank_span_eq_card (hb i), Fintype.card_fin]
  -- The family of increments.
  let κ : Fin q → Type _ := fun h =>
    (Σ i : Fin 3, Fin (p i)) ⊕ {j : Fin 3 // j ≠ i₀ ∧ x j h ∉ E j}
  let wf : (h : Fin q) → κ h → ((i : Fin 3) → Vec (n i) F) := fun h =>
    Sum.elim (fun it => Pi.single it.1 (b it.1 it.2))
      (fun j => Pi.single j.1 (x j.1 h) - Pi.single i₀ (x i₀ h))
  have hwf : ∀ h, LinearIndependent F (wf h) := fun h =>
    linearIndependent_pivotFamily b hb (fun i => x i h) i₀
  let W : (Σ h, κ h) → (Fin q → (i : Fin 3) → Vec (n i) F) := fun c => Pi.single c.1 (wf c.1 c.2)
  have hW : LinearIndependent F W := Pi.linearIndependent_single wf hwf
  let B : Matrix (FactorCoord (n 0) (n 1) (n 2) q) (Σ h, κ h) F :=
    Matrix.of fun k c => incrCoords (W c) k
  have hB : B.rank = Fintype.card (Σ h, κ h) := by
    rw [← rank_transpose]
    apply LinearIndependent.rank_matrix
    exact hW.map' incrCoordsₗ (LinearMap.ker_eq_bot.mpr incrCoords_injective)
  have hTB : (tangentMatrix x * B).rank ≤ (frozenOpp x L).rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have hcol : (tangentMatrix x * B).col c = tangentMatrix x *ᵥ incrCoords (W c) := by
      funext e
      simp [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, B]
    rw [hcol]
    obtain ⟨h, it | j⟩ := c
    · change tangentMatrix x *ᵥ incrCoords (Pi.single h (Pi.single it.1
        ((L it.1).col (sel it.1 it.2)))) ∈ _
      rw [tangentMatrix_mulVec_single_col]
      exact Submodule.subset_span ⟨_, rfl⟩
    · change tangentMatrix x *ᵥ incrCoordsₗ (Pi.single h (Pi.single j.1 (x j.1 h) -
        Pi.single i₀ (x i₀ h))) ∈ _
      rw [Pi.single_sub, map_sub, Matrix.mulVec_sub]
      change tangentMatrix x *ᵥ incrCoords (Pi.single h (Pi.single j.1 (x j.1 h))) -
        tangentMatrix x *ᵥ incrCoords (Pi.single h (Pi.single i₀ (x i₀ h))) ∈ _
      rw [tangentMatrix_mulVec_single_self, tangentMatrix_mulVec_single_self, sub_self]
      exact Submodule.zero_mem _
  have hsyl := rank_mul_ge (tangentMatrix x) B
  have hcardFC : Fintype.card (FactorCoord (n 0) (n 1) (n 2) q) = q * ∑ i, n i := by
    simp [Fin.sum_univ_three, add_assoc]
  have hcardκ : Fintype.card (Σ h, κ h) =
      q * ∑ i, p i + ∑ h, Fintype.card {j : Fin 3 // j ≠ i₀ ∧ x j h ∉ E j} := by
    simp only [κ, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Counting the scaling directions.
  have hc : ∀ j, (Finset.univ.filter fun h => x j h ∈ E j).card ≤ m j := by
    intro j
    rw [hm j]
    split_ifs with hpj
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · have hpn : p j < n j := lt_of_le_of_ne (hp j ▸ (L j).rank_le_height) hpj
      exact card_filter_mem_le (K := K) (x j) (algebraicIndependent_mode hx j) (E j) (hE j) hpn
  have hac : ∀ j, (Finset.univ.filter fun h => x j h ∈ E j).card +
      (Finset.univ.filter fun h => x j h ∉ E j).card = q := fun j => by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsumJ : ∑ h, Fintype.card {j : Fin 3 // j ≠ i₀ ∧ x j h ∉ E j} =
      ∑ j, if j ≠ i₀ then (Finset.univ.filter fun h => x j h ∉ E j).card else 0 := by
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj <;> simp [hj]
  have hcount : 2 * q ≤ ∑ h, Fintype.card {j : Fin 3 // j ≠ i₀ ∧ x j h ∉ E j} +
      ∑ i ∈ Finset.univ.erase i₀, m i := by
    rw [hsumJ, ← Finset.sum_filter, Finset.filter_ne', ← Finset.sum_add_distrib]
    calc 2 * q = ∑ _j ∈ Finset.univ.erase i₀, q := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          have := hac j
          have := hc j
          omega
  rw [hcardFC, hB, hcardκ] at hsyl
  omega

/-- Certified Jacobian ranks bound the rank of the tangent matrix. Let the coordinates of the
factors `x_{ih}` be algebraically independent over a field `K` of characteristic zero. If the
Jacobian matrix of the generic sum of `q` pure tensors in format `n_0 × n_1 × n_2`, evaluated at
some point over some field `S`, has rank at least `J`, then the tangent matrix at the `x_{ih}` has
rank at least `J`. -/
theorem le_rank_tangentMatrix [CharZero K] (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : AlgebraicIndependent K (factorCoords (x 0) (x 1) (x 2))) {S : Type*} [Field S]
    (w : FactorCoord (n 0) (n 1) (n 2) q → S) {J : ℕ}
    (hJ : J ≤ ((jacobianMatrix (genericEntries S (n 0) (n 1) (n 2) q)).map (eval w)).rank) :
    J ≤ (tangentMatrix x).rank := by
  have hmapS : (fun e => map (Int.castRingHom S) (genericEntries ℤ (n 0) (n 1) (n 2) q e)) =
      genericEntries S (n 0) (n 1) (n 2) q := funext fun e => map_genericEntries _ e
  have hmapK : (fun e => map (Int.castRingHom K) (genericEntries ℤ (n 0) (n 1) (n 2) q e)) =
      genericEntries K (n 0) (n 1) (n 2) q := funext fun e => map_genericEntries _ e
  rw [← hmapS, jacobianMatrix_map, Matrix.map_map] at hJ
  have := le_rank_jacobian_map_of_le_rank (genericEntries ℤ (n 0) (n 1) (n 2) q)
    ((eval w).comp (map (Int.castRingHom S))) (ρ := J) hJ (Int.castRingHom K) Int.cast_injective
    (aeval (factorCoords (x 0) (x 1) (x 2))).toRingHom hx
  have h2 : J ≤ ((jacobianMatrix (genericEntries K (n 0) (n 1) (n 2) q)).map
      (aeval (factorCoords (x 0) (x 1) (x 2)))).rank := by
    rw [← hmapK]
    exact this
  rwa [jacobianMatrix_map_aeval_genericEntries] at h2

/-- The generic Jacobian rank bounds the rank of the tangent matrix. Let the coordinates of the
factors `x_{ih}` be algebraically independent over a field `K` of characteristic zero. Then the
tangent matrix at the `x_{ih}` has rank at least `J(n_0, n_1, n_2; q)`. -/
theorem genericJacobianRank_le_rank_tangentMatrix [CharZero K]
    (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : AlgebraicIndependent K (factorCoords (x 0) (x 1) (x 2))) :
    genericJacobianRank (n 0) (n 1) (n 2) q ≤ (tangentMatrix x).rank := by
  rw [← jacobianMatrix_map_aeval_genericEntries (K := K)]
  exact genericJacobianRank_le_rank_jacobian hx

end Bound

/-! ## The test -/

section Test

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [CharZero K]
  {n : Fin 3 → ℕ} {q : ℕ}

/-- The restricted tangent test with a bound for the tangent rank. Let `K` have characteristic
zero, let the coordinates of the `x_{ih}` and the `y_{ih}` together be algebraically independent
over `K`, and let `F` be algebraic over the field they generate. Let the maps `L_i` have ranks
`p_i`, put `m_i = q` if `p_i = n_i` and `m_i = p_i` otherwise, and fix a mode `i₀`. Suppose the
tangent matrix at the `x_{ih}` has rank at least `J`. If
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i) + q ∑ i, (n_i - p_i) + ∑_{i ≠ i₀} m_i < J + 2 q`,
then the modified sum of the `x_{ih}`, the `y_{ih}` and the `L_i` has rank greater than `r` over
`F`. -/
theorem lt_tensorRank_modifiedSum_of_restricted_bound (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hind : AlgebraicIndependent K
      (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))
    (halg : ∀ v : F, IsAlgebraic (IntermediateField.adjoin K
      (Set.range (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))) v)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin 3 → ℕ)
    (hp : ∀ i, (L i).rank = p i) (m : Fin 3 → ℕ) (hm : ∀ i, m i = if p i = n i then q else p i)
    (i₀ : Fin 3) {J : ℕ} (hJ : J ≤ (tangentMatrix x).rank)
    {r : ℕ} (htest : r * (n 0 + n 1 + n 2 - 2) + ∑ i, p i * (n i + n i - p i) +
      q * ∑ i, (n i - p i) + ∑ i ∈ Finset.univ.erase i₀, m i < J + 2 * q) :
    r < tensorRank (modifiedSum x y L) := by
  have hx : AlgebraicIndependent K (factorCoords (x 0) (x 1) (x 2)) :=
    hind.comp Sum.inl Sum.inl_injective
  have hrank := le_rank_frozenOpp x hx L p hp m hm i₀
  have hpn : ∀ i, p i ≤ n i := fun i => hp i ▸ (L i).rank_le_height
  have hsplit : q * ∑ i, (n i - p i) + q * ∑ i, p i = q * ∑ i, n i := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hpn i)
  refine lt_tensorRank_modifiedSum_of_frozenOpp x y hind halg L p (fun i => (hp i).le) hpn ?_
  omega

/-- The restricted tangent test. Let `K` have characteristic zero, let the coordinates of the
`x_{ih}` and the `y_{ih}` together be algebraically independent over `K`, and let `F` be algebraic
over the field they generate. Let the maps `L_i` have ranks `p_i`, put `m_i = q` if `p_i = n_i`
and `m_i = p_i` otherwise, and fix a mode `i₀`. Suppose the Jacobian matrix of the generic sum of
`q` pure tensors in format `n_0 × n_1 × n_2`, evaluated at some point over some field, has rank at
least `J`. If
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i) + q ∑ i, (n_i - p_i) + ∑_{i ≠ i₀} m_i < J + 2 q`,
then the modified sum of the `x_{ih}`, the `y_{ih}` and the `L_i` has rank greater than `r` over
`F`. -/
theorem lt_tensorRank_modifiedSum_of_restricted_test (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hind : AlgebraicIndependent K
      (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))
    (halg : ∀ v : F, IsAlgebraic (IntermediateField.adjoin K
      (Set.range (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))) v)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin 3 → ℕ)
    (hp : ∀ i, (L i).rank = p i) (m : Fin 3 → ℕ) (hm : ∀ i, m i = if p i = n i then q else p i)
    (i₀ : Fin 3) {S : Type*} [Field S] (w : FactorCoord (n 0) (n 1) (n 2) q → S) {J : ℕ}
    (hJ : J ≤ ((jacobianMatrix (genericEntries S (n 0) (n 1) (n 2) q)).map (eval w)).rank)
    {r : ℕ} (htest : r * (n 0 + n 1 + n 2 - 2) + ∑ i, p i * (n i + n i - p i) +
      q * ∑ i, (n i - p i) + ∑ i ∈ Finset.univ.erase i₀, m i < J + 2 * q) :
    r < tensorRank (modifiedSum x y L) :=
  lt_tensorRank_modifiedSum_of_restricted_bound x y hind halg L p hp m hm i₀
    (le_rank_tangentMatrix x (hind.comp Sum.inl Sum.inl_injective) w hJ) htest

end Test

end OpenTanuki
