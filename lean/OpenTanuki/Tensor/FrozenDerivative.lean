import OpenTanuki.Algebra.CoordinateDerivations
import OpenTanuki.Tensor.ProjectionTest

/-! Frozen derivatives and a rank test for modified sums.

Let `K ⊆ L` be fields with `K` of characteristic zero. Let `z_j`, for `j` in a finite set, be
elements of `L` algebraically independent over `K`, and suppose that `L` is algebraic over the
subfield `K(z)` they generate. Then `L` carries the coordinate derivations `∂_j`, and for every
finite family `u` in `L` the rank of the matrix `(∂_j u_e)` is the transcendence degree of `K(u)`
over `K`.

Suppose the members of `u` are built from the variables and from finitely many further elements
`c_a` of `L`, the constants, such as the entries of auxiliary matrices. The frozen derivative of
`u` is its derivative with the constants held fixed. Precisely, let `G` be a matrix whose rows are
indexed by the members of `u` and whose columns are labelled by variables `z_{j_t}`. We call `G` a
frozen derivative of `u` if `∂_{j_t} u_e = G_{e t} + ∑ a, A_{e a} ∂_{j_t} c_a` for a matrix `A`
that does not depend on the column `t`. Then `G` arises from the matrix of derivatives of the
joined family `(u, c)` by row operations and a choice of columns. Its rank is therefore at most
`trdeg K(u) + trdeg K(c)`. If `u` lists the entries of a tensor of format `b_0 × b_1 × b_2` and
rank at most `r`, then `trdeg K(u) ≤ r (b_0 + b_1 + b_2 - 2)`. Hence a frozen derivative of rank
greater than `r (b_0 + b_1 + b_2 - 2) + trdeg K(c)` proves that the tensor has rank greater than
`r`.

The second part applies the test to modified sums. Let `x_{ih}` and `y_{ih}` be vectors in
`L^{n_i}`, for modes `i < 3` and terms `h < q`, and let `L_i` be `n_i × n_i` matrices over `L`.
The modified sum is
`Z = ∑ h, (x_{0h} ⊗ x_{1h} ⊗ x_{2h} + L_0 y_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ L_1 y_{1h} ⊗ x_{2h} +
x_{0h} ⊗ x_{1h} ⊗ L_2 y_{2h})`. Suppose the coordinates of the `x_{ih}` and the `y_{ih}` together
are the variables, and take the entries of the `L_i` as the constants. Differentiating `Z` by the
coordinate `d` of `y_{ih}` gives the frozen column `L_i e_d ⊗_i (x_{jh} ⊗ x_{kh})`, the pure
tensor with the column `d` of `L_i` in mode `i` and the factors `x_{jh}`, `x_{kh}` of term `h` in
the two other modes. If `L_i` has rank at most `p_i ≤ n_i`, its entries have transcendence degree
at most `p_i (2 n_i - p_i)` by the pivot-chart bound. So `Z` has rank greater than `r` as soon as
these frozen columns have rank greater than `r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i)`. -/

namespace OpenTanuki

open Cardinal Matrix Finset

universe u v

/-! ## The frozen-derivative bound -/

section Frozen

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [CharZero K]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {z : σ → L}

/-- The rank of a frozen derivative. Let `K` have characteristic zero, let `z_j`, for `j` in a
finite set, be elements of `L` algebraically independent over `K` such that `L` is algebraic over
`K(z)`, and let `∂_j` be the coordinate derivations of `L`. Let `u` and `c` be finite families in
`L`, and let `G` be a matrix whose columns `t` are labelled by variables `j_t`. Suppose that
`∂_{j_t} u_e = G_{e t} + ∑ a, A_{e a} ∂_{j_t} c_a` for some matrix `A`. Then the rank of `G` is
at most `trdeg K(u) + trdeg K(c)`. -/
theorem rank_le_trdeg_add_trdeg_of_frozen {κ μ ι : Type*} [Fintype κ] [Fintype μ] [Fintype ι]
    (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y)
    (u : κ → L) (c : μ → L) (col : ι → σ) (G : Matrix κ ι L) (A : Matrix κ μ L)
    (hG : ∀ e t, algebraicDerivation hz halg (col t) (u e) =
      G e t + ∑ a, A e a * algebraicDerivation hz halg (col t) (c a)) :
    (G.rank : Cardinal.{v}) ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) +
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range c)) := by
  classical
  set D := algebraicDerivation hz halg
  let w : κ ⊕ μ → L := Sum.elim u c
  let M : Matrix (κ ⊕ μ) σ L := Matrix.of fun k j => D j (w k)
  let P : Matrix κ (κ ⊕ μ) L := Matrix.of fun e k =>
    Sum.elim (fun e' => if e = e' then 1 else 0) (fun a => -A e a) k
  let C : Matrix σ ι L := Matrix.of fun j t => if col t = j then 1 else 0
  have hGeq : G = P * M * C := by
    ext e t
    simp only [Matrix.mul_apply, P, M, C, w, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.mem_univ, ite_true, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, neg_mul, Finset.sum_neg_distrib]
    rw [hG]
    ring
  have h1 : G.rank ≤ M.rank := by
    rw [hGeq]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h2 : (M.rank : Cardinal.{v}) =
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) :=
    rank_algebraicDerivation_eq_trdeg hz halg w
  have h3 : Set.range w = Set.range u ∪ Set.range c := Set.Sum.elim_range u c
  calc (G.rank : Cardinal.{v}) ≤ M.rank := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ _ := by rw [h3]; exact trdeg_adjoin_union_le _ _

/-- The frozen-derivative test for tensors. Under the hypotheses of
`rank_le_trdeg_add_trdeg_of_frozen`, let `T` be a tensor over `L` of format `b_0 × b_1 × b_2`,
and suppose that `G` is a frozen derivative of the entries of `T` with constants `c`, so that
`∂_{j_t} T_e = G_{e t} + ∑ a, A_{e a} ∂_{j_t} c_a` at every position `e`. Suppose that
`trdeg K(c) ≤ D`. If the rank of `G` exceeds `r (b_0 + b_1 + b_2 - 2) + D`, then `T` has rank
greater than `r`. -/
theorem lt_tensorRank_of_frozen {μ ι : Type*} [Fintype μ] [Fintype ι] {b₀ b₁ b₂ : ℕ}
    (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y)
    (T : Tensor b₀ b₁ b₂ L) (c : μ → L) (col : ι → σ) (G : Matrix (Fin b₀ × Fin b₁ × Fin b₂) ι L)
    (A : Matrix (Fin b₀ × Fin b₁ × Fin b₂) μ L)
    (hG : ∀ e t, algebraicDerivation hz halg (col t) (T e.1 e.2.1 e.2.2) =
      G e t + ∑ a, A e a * algebraicDerivation hz halg (col t) (c a))
    {D r : ℕ} (hc : Algebra.trdeg K (IntermediateField.adjoin K (Set.range c)) ≤ D)
    (htest : r * (b₀ + b₁ + b₂ - 2) + D < G.rank) : r < tensorRank T := by
  by_contra hr
  push Not at hr
  have h1 := rank_le_trdeg_add_trdeg_of_frozen hz halg _ c col G A hG
  have h2 : Algebra.trdeg K (IntermediateField.adjoin K T.entrySet) ≤
      ((r * (b₀ + b₁ + b₂ - 2) : ℕ) : Cardinal.{v}) := trdeg_adjoin_entrySet_le hr
  have h3 : (G.rank : Cardinal.{v}) ≤ ((r * (b₀ + b₁ + b₂ - 2) + D : ℕ) : Cardinal.{v}) := by
    rw [Nat.cast_add]
    exact h1.trans (add_le_add h2 hc)
  exact absurd (by exact_mod_cast h3) (not_le.mpr htest)

end Frozen

/-! ## Modified sums -/

section ModifiedSum

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] {n : Fin 3 → ℕ} {q : ℕ}

/-- The entries of a modified sum: at the position `(a, b, c)`, the modified sum of the `x_{ih}`,
the `y_{ih}` and the `L_i` has the entry
`∑ h, (x_{0h,a} x_{1h,b} x_{2h,c} + (L_0 y_{0h})_a x_{1h,b} x_{2h,c} +
x_{0h,a} (L_1 y_{1h})_b x_{2h,c} + x_{0h,a} x_{1h,b} (L_2 y_{2h})_c)`. -/
theorem modifiedSum_apply (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (a : Fin (n 0)) (b : Fin (n 1))
    (c : Fin (n 2)) :
    modifiedSum x y L a b c = ∑ h, (x 0 h a * x 1 h b * x 2 h c +
      (L 0 *ᵥ y 0 h) a * x 1 h b * x 2 h c + x 0 h a * (L 1 *ᵥ y 1 h) b * x 2 h c +
      x 0 h a * x 1 h b * (L 2 *ᵥ y 2 h) c) := by
  simp [modifiedSum, shiftedSum, Finset.sum_apply, Tensor.pure]

/-- Leibniz's rule for a matrix times a vector. For a derivation `D`, the derivative of the entry
`(M v)_a` is `(M (D v))_a + ((D M) v)_a`, where `D v` and `D M` apply `D` to every entry. -/
theorem derivation_mulVec_apply {m : ℕ} (D : Derivation K F F) (M : Matrix (Fin m) (Fin m) F)
    (v : Vec m F) (a : Fin m) :
    D ((M *ᵥ v) a) = (M *ᵥ fun d => D (v d)) a + (M.map D *ᵥ v) a := by
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The derivative of a modified sum along a derivation that kills the factors `x_{ih}`. Let `D`
be a derivation with `D (x_{ih})_c = 0` for all coordinates. Then the derivative of every entry of
the modified sum splits into a part that differentiates the opposite factors `y_{ih}` and a part
that differentiates the maps `L_i`. -/
theorem derivation_modifiedSum_apply (D : Derivation K F F)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F) (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (hx : ∀ i h c, D (x i h c) = 0) (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    D (modifiedSum x y L a b c) =
      ∑ h, ((L 0 *ᵥ fun d => D (y 0 h d)) a * x 1 h b * x 2 h c +
        x 0 h a * (L 1 *ᵥ fun d => D (y 1 h d)) b * x 2 h c +
        x 0 h a * x 1 h b * (L 2 *ᵥ fun d => D (y 2 h d)) c) +
      ∑ h, (((L 0).map D *ᵥ y 0 h) a * x 1 h b * x 2 h c +
        x 0 h a * ((L 1).map D *ᵥ y 1 h) b * x 2 h c +
        x 0 h a * x 1 h b * ((L 2).map D *ᵥ y 2 h) c) := by
  rw [modifiedSum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hx, derivation_mulVec_apply]
  ring

/-- The frozen derivative of a modified sum in the directions of the opposite factors. Its rows
are the positions `(a, b, c)` and its columns are the factor coordinates. The column of the
coordinate `d` of mode `i` in term `h` is the pure tensor with the column `d` of `L_i` in mode `i`
and the factors `x_{jh}`, `x_{kh}` in the two other modes. -/
def frozenOpp (x : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    Matrix (Fin (n 0) × Fin (n 1) × Fin (n 2)) (FactorCoord (n 0) (n 1) (n 2) q) F :=
  Matrix.of fun p k => match k with
    | (h, Sum.inl d) => L 0 p.1 d * x 1 h p.2.1 * x 2 h p.2.2
    | (h, Sum.inr (Sum.inl d)) => x 0 h p.1 * L 1 p.2.1 d * x 2 h p.2.2
    | (h, Sum.inr (Sum.inr d)) => x 0 h p.1 * x 1 h p.2.1 * L 2 p.2.2 d

/-- The coefficients of the derivatives of the entries of the maps in the derivative of a modified
sum. The coefficient of the entry `(a', d)` of `L_0` at the position `(a, b, c)` is
`∑ h, (y_{0h})_d (x_{1h})_b (x_{2h})_c` if `a' = a` and zero otherwise, and similarly for the two
other modes. -/
def frozenCoeff (x y : (i : Fin 3) → Fin q → Vec (n i) F) :
    Matrix (Fin (n 0) × Fin (n 1) × Fin (n 2)) ((i : Fin 3) × Fin (n i) × Fin (n i)) F :=
  Matrix.of fun p a => match a with
    | ⟨0, a', d⟩ => if a' = p.1 then ∑ h, y 0 h d * x 1 h p.2.1 * x 2 h p.2.2 else 0
    | ⟨1, b', d⟩ => if b' = p.2.1 then ∑ h, x 0 h p.1 * y 1 h d * x 2 h p.2.2 else 0
    | ⟨2, c', d⟩ => if c' = p.2.2 then ∑ h, x 0 h p.1 * x 1 h p.2.1 * y 2 h d else 0

/-- The entries of the maps `L_0`, `L_1`, `L_2` as one family, indexed by a mode `i` and a
position `(a, d)` of `L_i`. -/
def mapEntries (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    ((i : Fin 3) × Fin (n i) × Fin (n i)) → F :=
  fun a => L a.1 a.2.1 a.2.2

/-- The part of the derivative of a modified sum that differentiates the maps is a combination of
the derivatives of the entries of the maps, with the coefficients `frozenCoeff`. -/
theorem frozenCoeff_sum (D : Derivation K F F) (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin (n 0) × Fin (n 1) × Fin (n 2)) :
    ∑ a, frozenCoeff x y p a * D (mapEntries L a) =
      ∑ h, (((L 0).map D *ᵥ y 0 h) p.1 * x 1 h p.2.1 * x 2 h p.2.2 +
        x 0 h p.1 * ((L 1).map D *ᵥ y 1 h) p.2.1 * x 2 h p.2.2 +
        x 0 h p.1 * x 1 h p.2.1 * ((L 2).map D *ᵥ y 2 h) p.2.2) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  have e0 : ∀ g : Fin (n 0) × Fin (n 0) → F, ∑ ad : Fin (n 0) × Fin (n 0),
      (if ad.1 = p.1 then g ad else 0) = ∑ d, g (p.1, d) := fun g => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e1 : ∀ g : Fin (n 1) × Fin (n 1) → F, ∑ ad : Fin (n 1) × Fin (n 1),
      (if ad.1 = p.2.1 then g ad else 0) = ∑ d, g (p.2.1, d) := fun g => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : ∀ g : Fin (n 2) × Fin (n 2) → F, ∑ ad : Fin (n 2) × Fin (n 2),
      (if ad.1 = p.2.2 then g ad else 0) = ∑ d, g (p.2.2, d) := fun g => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2.2 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [frozenCoeff, mapEntries, Matrix.of_apply, ite_mul, zero_mul]
  rw [e0, e1, e2]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (n 0))),
    Finset.sum_comm (s := Finset.univ (α := Fin (n 1))),
    Finset.sum_comm (s := Finset.univ (α := Fin (n 2)))]
  congr 1; congr 1
  all_goals refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => by ring

/-- The cost of maps of bounded ranks. Let `L_i` be `n_i × n_i` matrices over `F` of ranks at most
`p_i ≤ n_i`. Then their entries together generate a field of transcendence degree at most
`∑ i, p_i (2 n_i - p_i)` over `K`. -/
theorem trdeg_adjoin_mapEntries_le (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (p : Fin 3 → ℕ) (hp : ∀ i, (L i).rank ≤ p i) (hpn : ∀ i, p i ≤ n i) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (mapEntries L))) ≤
      ((∑ i, p i * (n i + n i - p i) : ℕ) : Cardinal.{v}) := by
  rw [Set.range_sigma_eq_iUnion_range, Nat.cast_sum]
  exact (trdeg_adjoin_iUnion_le_sum _).trans (Finset.sum_le_sum fun i _ =>
    trdeg_adjoin_matrix_entries_le (L i) (hp i) (hpn i) (hpn i))

section Generic

variable [CharZero K] (x y : (i : Fin 3) → Fin q → Vec (n i) F)
  (hind : AlgebraicIndependent K
    (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))
  (halg : ∀ v : F, IsAlgebraic (IntermediateField.adjoin K
    (Set.range (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))) v)

include hind halg in
/-- The derivative along a coordinate of an opposite factor kills the factors `x_{ih}`. Suppose
the coordinates of the `x_{ih}` and the `y_{ih}` together are algebraically independent over `K`
and `F` is algebraic over the field they generate. Then the coordinate derivation of `F` along a
coordinate of some `y_{i'h'}` vanishes at every coordinate of every `x_{ih}`. -/
theorem algebraicDerivation_inr_x (k : FactorCoord (n 0) (n 1) (n 2) q) (i : Fin 3) (h : Fin q)
    (c : Fin (n i)) : algebraicDerivation hind halg (Sum.inr k) (x i h c) = 0 := by
  classical
  fin_cases i
  · exact (algebraicDerivation_apply hind halg (Sum.inr k) (Sum.inl (h, Sum.inl c))).trans
      (by simp)
  · exact (algebraicDerivation_apply hind halg (Sum.inr k)
      (Sum.inl (h, Sum.inr (Sum.inl c)))).trans (by simp)
  · exact (algebraicDerivation_apply hind halg (Sum.inr k)
      (Sum.inl (h, Sum.inr (Sum.inr c)))).trans (by simp)

/-- `frozenOpp` is a frozen derivative of the entries of a modified sum. Suppose the coordinates
of the `x_{ih}` and the `y_{ih}` together are algebraically independent over `K` and `F` is
algebraic over the field they generate. Then the coordinate derivation of `F` along a coordinate
`k` of the opposite factors maps the entry of the modified sum at a position `p` to the entry of
`frozenOpp` at `(p, k)` plus a combination of the derivatives of the entries of the maps `L_i`,
with coefficients that do not depend on `k`. -/
theorem frozenOpp_spec (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (p : Fin (n 0) × Fin (n 1) × Fin (n 2)) (k : FactorCoord (n 0) (n 1) (n 2) q) :
    algebraicDerivation hind halg (Sum.inr k) (modifiedSum x y L p.1 p.2.1 p.2.2) =
      frozenOpp x L p k +
        ∑ a, frozenCoeff x y p a * algebraicDerivation hind halg (Sum.inr k) (mapEntries L a) := by
  classical
  rw [derivation_modifiedSum_apply _ x y L (algebraicDerivation_inr_x x y hind halg k),
    frozenCoeff_sum]
  congr 1
  have hy : ∀ k' : FactorCoord (n 0) (n 1) (n 2) q,
      algebraicDerivation hind halg (Sum.inr k)
        (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))
          (Sum.inr k')) = if k = k' then 1 else 0 := fun k' =>
    (algebraicDerivation_apply hind halg (Sum.inr k) (Sum.inr k')).trans (by simp)
  have hy0 : ∀ h d, algebraicDerivation hind halg (Sum.inr k) (y 0 h d) =
      if k = (h, Sum.inl d) then 1 else 0 := fun h d => hy (h, Sum.inl d)
  have hy1 : ∀ h d, algebraicDerivation hind halg (Sum.inr k) (y 1 h d) =
      if k = (h, Sum.inr (Sum.inl d)) then 1 else 0 := fun h d => hy (h, Sum.inr (Sum.inl d))
  have hy2 : ∀ h d, algebraicDerivation hind halg (Sum.inr k) (y 2 h d) =
      if k = (h, Sum.inr (Sum.inr d)) then 1 else 0 := fun h d => hy (h, Sum.inr (Sum.inr d))
  simp only [hy0, hy1, hy2]
  rcases k with ⟨h₀, d₀ | d₀ | d₀⟩ <;>
    simp [frozenOpp, Matrix.mulVec, dotProduct, Prod.ext_iff, ite_and]

include hind halg in
/-- The frozen-derivative test for modified sums. Suppose the coordinates of the `x_{ih}` and the
`y_{ih}` together are algebraically independent over a field `K` of characteristic zero, and `F`
is algebraic over the field they generate. Let the maps `L_i` have ranks at most `p_i ≤ n_i`. If
the frozen derivative `frozenOpp` in the directions of the opposite factors has rank greater than
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i)`, then the modified sum of the `x_{ih}`, the
`y_{ih}` and the `L_i` has rank greater than `r` over `F`. -/
theorem lt_tensorRank_modifiedSum_of_frozenOpp
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin 3 → ℕ)
    (hp : ∀ i, (L i).rank ≤ p i) (hpn : ∀ i, p i ≤ n i) {r : ℕ}
    (htest : r * (n 0 + n 1 + n 2 - 2) + ∑ i, p i * (n i + n i - p i) < (frozenOpp x L).rank) :
    r < tensorRank (modifiedSum x y L) :=
  lt_tensorRank_of_frozen hind halg (modifiedSum x y L) (mapEntries L) Sum.inr (frozenOpp x L)
    (frozenCoeff x y) (frozenOpp_spec x y hind halg L)
    (trdeg_adjoin_mapEntries_le (K := K) L p hp hpn) htest

end Generic

end ModifiedSum

end OpenTanuki
