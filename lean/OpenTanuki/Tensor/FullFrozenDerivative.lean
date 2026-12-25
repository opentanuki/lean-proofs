import OpenTanuki.Tensor.FrozenDerivative

/-! The frozen derivative of a modified sum in the directions of all factors.

Let `x_{ih}` and `y_{ih}` be vectors in `F^{n_i}`, for modes `i < 3` and terms `h < q`, and let
`L_i` be `n_i × n_i` matrices over `F`. The modified sum is
`Z = ∑ h, (x_{0h} ⊗ x_{1h} ⊗ x_{2h} + L_0 y_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ L_1 y_{1h} ⊗ x_{2h} +
x_{0h} ⊗ x_{1h} ⊗ L_2 y_{2h})`. Suppose the coordinates of the `x_{ih}` and the `y_{ih}` together
are algebraically independent over a field `K` of characteristic zero, and `F` is algebraic over
the field they generate. Take these coordinates as the variables and the entries of the `L_i` as
the constants of a frozen derivative (see `Tensor/FrozenDerivative.lean`).

The module `Tensor/FrozenDerivative.lean` uses the columns of the coordinates of the `y_{ih}`
only. This module adds the columns of the coordinates of the `x_{ih}`. Differentiating `Z` by the
coordinate `d` of `x_{0h}`, with the maps held constant, gives the column
`e_d ⊗ (x_{1h} ⊗ x_{2h} + L_1 y_{1h} ⊗ x_{2h} + x_{1h} ⊗ L_2 y_{2h})`, and similarly in the two
other modes (`frozenOwn`). Together with the columns `L_i e_d ⊗_i (x_{jh} ⊗ x_{kh})` of the
opposite factors they form the frozen derivative `frozenFull`. Its rank is the dimension of the
span of its columns, viewed as tensors (`frozenColumn`, `rank_frozenFull_eq`).

If the `L_i` have ranks at most `p_i ≤ n_i` and the rank of `frozenFull` exceeds
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i)`, then `Z` has rank greater than `r`
(`lt_tensorRank_modifiedSum_of_frozenFull`).
-/

namespace OpenTanuki

open Matrix Finset Module

universe u v

section FullFrozen

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] {n : Fin 3 → ℕ} {q : ℕ}

/-- The derivative of a modified sum along a derivation that kills the opposite factors. Let `D`
be a derivation with `D (y_{ih})_c = 0` for all coordinates. Then the derivative of every entry of
the modified sum splits into a part that differentiates the factors `x_{ih}` and a part that
differentiates the maps `L_i`. -/
theorem derivation_modifiedSum_apply_of_opp (D : Derivation K F F)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F) (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (hy : ∀ i h c, D (y i h c) = 0) (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    D (modifiedSum x y L a b c) =
      ∑ h, (D (x 0 h a) * (x 1 h b * x 2 h c + (L 1 *ᵥ y 1 h) b * x 2 h c +
          x 1 h b * (L 2 *ᵥ y 2 h) c) +
        D (x 1 h b) * (x 0 h a * x 2 h c + (L 0 *ᵥ y 0 h) a * x 2 h c +
          x 0 h a * (L 2 *ᵥ y 2 h) c) +
        D (x 2 h c) * (x 0 h a * x 1 h b + (L 0 *ᵥ y 0 h) a * x 1 h b +
          x 0 h a * (L 1 *ᵥ y 1 h) b)) +
      ∑ h, (((L 0).map D *ᵥ y 0 h) a * x 1 h b * x 2 h c +
        x 0 h a * ((L 1).map D *ᵥ y 1 h) b * x 2 h c +
        x 0 h a * x 1 h b * ((L 2).map D *ᵥ y 2 h) c) := by
  have hzero : ∀ i h, (fun d => D (y i h d)) = 0 := fun i h => funext fun d => hy i h d
  rw [modifiedSum_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivation_mulVec_apply, hzero,
    Matrix.mulVec_zero, Pi.zero_apply]
  ring

/-- The frozen derivative of a modified sum in the directions of its own factors. Its rows are
the positions `(a, b, c)` and its columns are the factor coordinates. The column of the
coordinate `d` of mode `0` in term `h` is
`e_d ⊗ (x_{1h} ⊗ x_{2h} + L_1 y_{1h} ⊗ x_{2h} + x_{1h} ⊗ L_2 y_{2h})`, and similarly in the
modes `1` and `2`. -/
def frozenOwn (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    Matrix (Fin (n 0) × Fin (n 1) × Fin (n 2)) (FactorCoord (n 0) (n 1) (n 2) q) F :=
  Matrix.of fun p k => match k with
    | (h, Sum.inl d) => if d = p.1 then x 1 h p.2.1 * x 2 h p.2.2 +
        (L 1 *ᵥ y 1 h) p.2.1 * x 2 h p.2.2 + x 1 h p.2.1 * (L 2 *ᵥ y 2 h) p.2.2 else 0
    | (h, Sum.inr (Sum.inl d)) => if d = p.2.1 then x 0 h p.1 * x 2 h p.2.2 +
        (L 0 *ᵥ y 0 h) p.1 * x 2 h p.2.2 + x 0 h p.1 * (L 2 *ᵥ y 2 h) p.2.2 else 0
    | (h, Sum.inr (Sum.inr d)) => if d = p.2.2 then x 0 h p.1 * x 1 h p.2.1 +
        (L 0 *ᵥ y 0 h) p.1 * x 1 h p.2.1 + x 0 h p.1 * (L 1 *ᵥ y 1 h) p.2.1 else 0

/-- The frozen derivative of a modified sum in the directions of all factors: the columns
`frozenOwn` of the coordinates of the factors `x_{ih}`, followed by the columns `frozenOpp` of
the coordinates of the opposite factors `y_{ih}`. -/
def frozenFull (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    Matrix (Fin (n 0) × Fin (n 1) × Fin (n 2))
      (FactorCoord (n 0) (n 1) (n 2) q ⊕ FactorCoord (n 0) (n 1) (n 2) q) F :=
  Matrix.of fun p k => Sum.elim (frozenOwn x y L p) (frozenOpp x L p) k

section Generic

variable [CharZero K] (x y : (i : Fin 3) → Fin q → Vec (n i) F)
  (hind : AlgebraicIndependent K
    (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))
  (halg : ∀ v : F, IsAlgebraic (IntermediateField.adjoin K
    (Set.range (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))) v)

include hind halg in
/-- The derivative along a coordinate of an own factor kills the opposite factors. -/
theorem algebraicDerivation_inl_y (k : FactorCoord (n 0) (n 1) (n 2) q) (i : Fin 3) (h : Fin q)
    (c : Fin (n i)) : algebraicDerivation hind halg (Sum.inl k) (y i h c) = 0 := by
  classical
  fin_cases i
  · exact (algebraicDerivation_apply hind halg (Sum.inl k) (Sum.inr (h, Sum.inl c))).trans
      (by simp)
  · exact (algebraicDerivation_apply hind halg (Sum.inl k)
      (Sum.inr (h, Sum.inr (Sum.inl c)))).trans (by simp)
  · exact (algebraicDerivation_apply hind halg (Sum.inl k)
      (Sum.inr (h, Sum.inr (Sum.inr c)))).trans (by simp)

/-- `frozenOwn` is a frozen derivative of the entries of a modified sum. The coordinate
derivation along a coordinate `k` of the own factors maps the entry of the modified sum at a
position `p` to the entry of `frozenOwn` at `(p, k)` plus a combination of the derivatives of the
entries of the maps, with coefficients that do not depend on `k`. -/
theorem frozenOwn_spec (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (p : Fin (n 0) × Fin (n 1) × Fin (n 2)) (k : FactorCoord (n 0) (n 1) (n 2) q) :
    algebraicDerivation hind halg (Sum.inl k) (modifiedSum x y L p.1 p.2.1 p.2.2) =
      frozenOwn x y L p k +
        ∑ a, frozenCoeff x y p a * algebraicDerivation hind halg (Sum.inl k) (mapEntries L a) := by
  classical
  rw [derivation_modifiedSum_apply_of_opp _ x y L (algebraicDerivation_inl_y x y hind halg k),
    frozenCoeff_sum]
  congr 1
  have hx : ∀ k' : FactorCoord (n 0) (n 1) (n 2) q,
      algebraicDerivation hind halg (Sum.inl k)
        (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))
          (Sum.inl k')) = if k = k' then 1 else 0 := fun k' =>
    (algebraicDerivation_apply hind halg (Sum.inl k) (Sum.inl k')).trans (by simp)
  have hx0 : ∀ h d, algebraicDerivation hind halg (Sum.inl k) (x 0 h d) =
      if k = (h, Sum.inl d) then 1 else 0 := fun h d => hx (h, Sum.inl d)
  have hx1 : ∀ h d, algebraicDerivation hind halg (Sum.inl k) (x 1 h d) =
      if k = (h, Sum.inr (Sum.inl d)) then 1 else 0 := fun h d => hx (h, Sum.inr (Sum.inl d))
  have hx2 : ∀ h d, algebraicDerivation hind halg (Sum.inl k) (x 2 h d) =
      if k = (h, Sum.inr (Sum.inr d)) then 1 else 0 := fun h d => hx (h, Sum.inr (Sum.inr d))
  simp only [hx0, hx1, hx2]
  rcases k with ⟨h₀, d₀ | d₀ | d₀⟩ <;>
    simp [frozenOwn, Prod.ext_iff, ite_and, eq_comm]

/-- `frozenFull` is a frozen derivative of the entries of a modified sum, with the columns of all
factor coordinates. -/
theorem frozenFull_spec (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (p : Fin (n 0) × Fin (n 1) × Fin (n 2))
    (k : FactorCoord (n 0) (n 1) (n 2) q ⊕ FactorCoord (n 0) (n 1) (n 2) q) :
    algebraicDerivation hind halg k (modifiedSum x y L p.1 p.2.1 p.2.2) =
      frozenFull x y L p k +
        ∑ a, frozenCoeff x y p a * algebraicDerivation hind halg k (mapEntries L a) := by
  rcases k with k | k
  · exact frozenOwn_spec x y hind halg L p k
  · exact frozenOpp_spec x y hind halg L p k

include hind halg in
/-- The frozen-derivative test for modified sums in the directions of all factors. Suppose the
coordinates of the `x_{ih}` and the `y_{ih}` together are algebraically independent over a field
`K` of characteristic zero, and `F` is algebraic over the field they generate. Let the maps `L_i`
have ranks at most `p_i ≤ n_i`. If `frozenFull` has rank greater than
`r (n_0 + n_1 + n_2 - 2) + ∑ i, p_i (2 n_i - p_i)`, then the modified sum of the `x_{ih}`, the
`y_{ih}` and the `L_i` has rank greater than `r` over `F`. -/
theorem lt_tensorRank_modifiedSum_of_frozenFull
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (p : Fin 3 → ℕ)
    (hp : ∀ i, (L i).rank ≤ p i) (hpn : ∀ i, p i ≤ n i) {r : ℕ}
    (htest : r * (n 0 + n 1 + n 2 - 2) + ∑ i, p i * (n i + n i - p i) < (frozenFull x y L).rank) :
    r < tensorRank (modifiedSum x y L) :=
  lt_tensorRank_of_frozen hind halg (modifiedSum x y L) (mapEntries L) id (frozenFull x y L)
    (frozenCoeff x y) (frozenFull_spec x y hind halg L)
    (trdeg_adjoin_mapEntries_le (K := K) L p hp hpn) htest

end Generic

/-! ## The columns as tensors -/

/-- The column `k` of `frozenFull`, viewed as a tensor. -/
def frozenColumn (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (k : FactorCoord (n 0) (n 1) (n 2) q ⊕ FactorCoord (n 0) (n 1) (n 2) q) :
    Tensor (n 0) (n 1) (n 2) F :=
  fun a b c => frozenFull x y L (a, b, c) k

/-- The span of the columns of `frozenFull`, viewed as tensors. -/
def frozenSpan (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    Submodule F (Tensor (n 0) (n 1) (n 2) F) :=
  Submodule.span F (Set.range (frozenColumn x y L))

/-- The rank of `frozenFull` is the dimension of the span of its columns, viewed as tensors. -/
theorem rank_frozenFull_eq (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    (frozenFull x y L).rank = finrank F (frozenSpan x y L) := by
  let flat : Tensor (n 0) (n 1) (n 2) F →ₗ[F] (Fin (n 0) × Fin (n 1) × Fin (n 2) → F) :=
    { toFun := fun T p => T p.1 p.2.1 p.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hflat : Function.Injective flat := by
    intro T T' h
    funext a b c
    exact congrFun h (a, b, c)
  have hcols : Set.range (frozenFull x y L).col = flat '' Set.range (frozenColumn x y L) := by
    rw [← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, hcols, ← Submodule.map_span]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective flat hflat _).symm

/-- The column of the coordinate `d` of the opposite factor `y_{0h}` is the pure tensor
`L_0 e_d ⊗ x_{1h} ⊗ x_{2h}`. -/
theorem frozenColumn_opp₀ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 0)) :
    frozenColumn x y L (Sum.inr (h, Sum.inl d)) =
      Tensor.pure (fun a => L 0 a d) (x 1 h) (x 2 h) := rfl

/-- The column of the coordinate `d` of the opposite factor `y_{1h}` is the pure tensor
`x_{0h} ⊗ L_1 e_d ⊗ x_{2h}`. -/
theorem frozenColumn_opp₁ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 1)) :
    frozenColumn x y L (Sum.inr (h, Sum.inr (Sum.inl d))) =
      Tensor.pure (x 0 h) (fun b => L 1 b d) (x 2 h) := rfl

/-- The column of the coordinate `d` of the opposite factor `y_{2h}` is the pure tensor
`x_{0h} ⊗ x_{1h} ⊗ L_2 e_d`. -/
theorem frozenColumn_opp₂ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 2)) :
    frozenColumn x y L (Sum.inr (h, Sum.inr (Sum.inr d))) =
      Tensor.pure (x 0 h) (x 1 h) (fun c => L 2 c d) := rfl

/-- The column of the coordinate `d` of the factor `x_{0h}` is
`e_d ⊗ (x_{1h} ⊗ x_{2h} + L_1 y_{1h} ⊗ x_{2h} + x_{1h} ⊗ L_2 y_{2h})`. -/
theorem frozenColumn_own₀ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 0)) :
    frozenColumn x y L (Sum.inl (h, Sum.inl d)) =
      Tensor.pure (Pi.single d 1) (x 1 h) (x 2 h) +
        Tensor.pure (Pi.single d 1) (L 1 *ᵥ y 1 h) (x 2 h) +
        Tensor.pure (Pi.single d 1) (x 1 h) (L 2 *ᵥ y 2 h) := by
  funext a b c
  by_cases had : a = d
  · subst had
    simp [frozenColumn, frozenFull, frozenOwn, Tensor.pure]
  · simp [frozenColumn, frozenFull, frozenOwn, Tensor.pure, had, Ne.symm had]

/-- The column of the coordinate `d` of the factor `x_{1h}` is
`x_{0h} ⊗ e_d ⊗ x_{2h} + L_0 y_{0h} ⊗ e_d ⊗ x_{2h} + x_{0h} ⊗ e_d ⊗ L_2 y_{2h}`. -/
theorem frozenColumn_own₁ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 1)) :
    frozenColumn x y L (Sum.inl (h, Sum.inr (Sum.inl d))) =
      Tensor.pure (x 0 h) (Pi.single d 1) (x 2 h) +
        Tensor.pure (L 0 *ᵥ y 0 h) (Pi.single d 1) (x 2 h) +
        Tensor.pure (x 0 h) (Pi.single d 1) (L 2 *ᵥ y 2 h) := by
  funext a b c
  by_cases hbd : b = d
  · subst hbd
    simp only [frozenColumn, frozenFull, frozenOwn, Tensor.pure, Matrix.of_apply, Sum.elim_inl,
      ite_true, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp [frozenColumn, frozenFull, frozenOwn, Tensor.pure, hbd, Ne.symm hbd]

/-- The column of the coordinate `d` of the factor `x_{2h}` is
`x_{0h} ⊗ x_{1h} ⊗ e_d + L_0 y_{0h} ⊗ x_{1h} ⊗ e_d + x_{0h} ⊗ L_1 y_{1h} ⊗ e_d`. -/
theorem frozenColumn_own₂ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (d : Fin (n 2)) :
    frozenColumn x y L (Sum.inl (h, Sum.inr (Sum.inr d))) =
      Tensor.pure (x 0 h) (x 1 h) (Pi.single d 1) +
        Tensor.pure (L 0 *ᵥ y 0 h) (x 1 h) (Pi.single d 1) +
        Tensor.pure (x 0 h) (L 1 *ᵥ y 1 h) (Pi.single d 1) := by
  funext a b c
  by_cases hcd : c = d
  · subst hcd
    simp only [frozenColumn, frozenFull, frozenOwn, Tensor.pure, Matrix.of_apply, Sum.elim_inl,
      ite_true, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp [frozenColumn, frozenFull, frozenOwn, Tensor.pure, hcd, Ne.symm hcd]

/-- The pure tensor `L_0 v ⊗ x_{1h} ⊗ x_{2h}` lies in the span of the columns of `frozenFull`. -/
theorem pure_mulVec_mem_frozenSpan₀ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (v : Fin (n 0) → F) :
    Tensor.pure (L 0 *ᵥ v) (x 1 h) (x 2 h) ∈ frozenSpan x y L := by
  have : Tensor.pure (L 0 *ᵥ v) (x 1 h) (x 2 h) =
      ∑ d, v d • frozenColumn x y L (Sum.inr (h, Sum.inl d)) := by
    funext a b c
    simp only [frozenColumn_opp₀, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The pure tensor `x_{0h} ⊗ L_1 v ⊗ x_{2h}` lies in the span of the columns of `frozenFull`. -/
theorem pure_mulVec_mem_frozenSpan₁ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (v : Fin (n 1) → F) :
    Tensor.pure (x 0 h) (L 1 *ᵥ v) (x 2 h) ∈ frozenSpan x y L := by
  have : Tensor.pure (x 0 h) (L 1 *ᵥ v) (x 2 h) =
      ∑ d, v d • frozenColumn x y L (Sum.inr (h, Sum.inr (Sum.inl d))) := by
    funext a b c
    simp only [frozenColumn_opp₁, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The pure tensor `x_{0h} ⊗ x_{1h} ⊗ L_2 v` lies in the span of the columns of `frozenFull`. -/
theorem pure_mulVec_mem_frozenSpan₂ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (v : Fin (n 2) → F) :
    Tensor.pure (x 0 h) (x 1 h) (L 2 *ᵥ v) ∈ frozenSpan x y L := by
  have : Tensor.pure (x 0 h) (x 1 h) (L 2 *ᵥ v) =
      ∑ d, v d • frozenColumn x y L (Sum.inr (h, Sum.inr (Sum.inr d))) := by
    funext a b c
    simp only [frozenColumn_opp₂, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The column of an own coordinate lies in the span of the columns of `frozenFull`. -/
theorem frozenColumn_mem_frozenSpan (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (k : FactorCoord (n 0) (n 1) (n 2) q ⊕ FactorCoord (n 0) (n 1) (n 2) q) :
    frozenColumn x y L k ∈ frozenSpan x y L :=
  Submodule.subset_span ⟨k, rfl⟩

/-- The combination `e ⊗ (x_{1h} ⊗ x_{2h} + L_1 y_{1h} ⊗ x_{2h} + x_{1h} ⊗ L_2 y_{2h})` of the
columns of the coordinates of `x_{0h}` lies in the span of the columns of `frozenFull`. -/
theorem pure_add_mem_frozenSpan₀ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (e : Fin (n 0) → F) :
    Tensor.pure e (x 1 h) (x 2 h) + Tensor.pure e (L 1 *ᵥ y 1 h) (x 2 h) +
      Tensor.pure e (x 1 h) (L 2 *ᵥ y 2 h) ∈ frozenSpan x y L := by
  have : Tensor.pure e (x 1 h) (x 2 h) + Tensor.pure e (L 1 *ᵥ y 1 h) (x 2 h) +
      Tensor.pure e (x 1 h) (L 2 *ᵥ y 2 h) =
      ∑ d, e d • frozenColumn x y L (Sum.inl (h, Sum.inl d)) := by
    funext a b c
    simp only [frozenColumn_own₀, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.single_apply, mul_add]
    simp [Finset.sum_add_distrib, ite_mul, mul_ite]
    ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The combination `x_{0h} ⊗ e ⊗ x_{2h} + L_0 y_{0h} ⊗ e ⊗ x_{2h} + x_{0h} ⊗ e ⊗ L_2 y_{2h}` of
the columns of the coordinates of `x_{1h}` lies in the span of the columns of `frozenFull`. -/
theorem pure_add_mem_frozenSpan₁ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (e : Fin (n 1) → F) :
    Tensor.pure (x 0 h) e (x 2 h) + Tensor.pure (L 0 *ᵥ y 0 h) e (x 2 h) +
      Tensor.pure (x 0 h) e (L 2 *ᵥ y 2 h) ∈ frozenSpan x y L := by
  have : Tensor.pure (x 0 h) e (x 2 h) + Tensor.pure (L 0 *ᵥ y 0 h) e (x 2 h) +
      Tensor.pure (x 0 h) e (L 2 *ᵥ y 2 h) =
      ∑ d, e d • frozenColumn x y L (Sum.inl (h, Sum.inr (Sum.inl d))) := by
    funext a b c
    simp only [frozenColumn_own₁, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.single_apply, mul_add]
    simp [Finset.sum_add_distrib, ite_mul, mul_ite]
    ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The combination `x_{0h} ⊗ x_{1h} ⊗ e + L_0 y_{0h} ⊗ x_{1h} ⊗ e + x_{0h} ⊗ L_1 y_{1h} ⊗ e` of
the columns of the coordinates of `x_{2h}` lies in the span of the columns of `frozenFull`. -/
theorem pure_add_mem_frozenSpan₂ (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) (h : Fin q) (e : Fin (n 2) → F) :
    Tensor.pure (x 0 h) (x 1 h) e + Tensor.pure (L 0 *ᵥ y 0 h) (x 1 h) e +
      Tensor.pure (x 0 h) (L 1 *ᵥ y 1 h) e ∈ frozenSpan x y L := by
  have : Tensor.pure (x 0 h) (x 1 h) e + Tensor.pure (L 0 *ᵥ y 0 h) (x 1 h) e +
      Tensor.pure (x 0 h) (L 1 *ᵥ y 1 h) e =
      ∑ d, e d • frozenColumn x y L (Sum.inl (h, Sum.inr (Sum.inr d))) := by
    funext a b c
    simp only [frozenColumn_own₂, Tensor.pure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.single_apply, mul_add]
    simp [Finset.sum_add_distrib, mul_ite]
    ring
  rw [this]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end FullFrozen

end OpenTanuki
