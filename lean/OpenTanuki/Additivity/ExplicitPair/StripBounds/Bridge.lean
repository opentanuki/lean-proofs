import OpenTanuki.Additivity.ExplicitPair.StripBounds.GenericFlag
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Tangent

/-!
# Strip bounds: the strip recurrence stays below the tangent dimension

Let `u_h ∈ L^{n₀}`, `v_h ∈ L^{n₁}` and `w_h ∈ L^{n₂}` be the factors of a sum of pure tensors,
and consider a strip system whose nodes in each mode `i` are all widths `0, 1, …, n_i`. Its value
is at most the dimension of the tangent space at `∑_h u_h ⊗ v_h ⊗ w_h`
(`value_le_finrank_cpTangent`), provided that

* for every two modes the pair rank after masking depends only on the sizes of the retained sets
  (`PairExchange`), as it does after a generic coordinate flag (`exists_generic_flags`);
* every base pair bound of the system is at most the pair rank of the corresponding two factors
  with the first `x` and `y` coordinates retained;
* every seed is at most the dimension of the tangent space projected to its box.

The proof applies `StripSystem.value_le_of` to the dimensions of the projected tangent spaces
of the boxes of initial segments. The closed tables stay below the pair ranks by
`closeTable_le_pairRank_initial`, and each step of width one is a step lemma of
`StripBounds/Tangent.lean`. The second and third hypotheses are the soundness of the base pair
bounds and of the seeds, which the theorem leaves to its caller.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

variable {L : Type*} [Field L]

/-- The exchange property of two families of vectors: the pair rank after the coordinates
outside `I` and `J` are replaced by zero equals the pair rank with the first `|I|` and `|J|`
coordinates retained. -/
def PairExchange {q a b : ℕ} (v : Fin q → Fin a → L) (w : Fin q → Fin b → L) : Prop :=
  ∀ (I : Finset (Fin a)) (J : Finset (Fin b)),
    pairRank (fun h => mask I (v h)) (fun h => mask J (w h)) =
      pairRank (fun h => mask (initial a I.card) (v h)) (fun h => mask (initial b J.card) (w h))

/-- All coordinates of `Fin n` are among the first `n`. -/
theorem initial_self (n : ℕ) : initial n n = Finset.univ := by
  ext i
  simp [initial]

/-- Adding the coordinate `c` to the first `c` coordinates gives the first `c + 1`. -/
theorem insert_initial {n c : ℕ} (hc : c < n) :
    insert (⟨c, hc⟩ : Fin n) (initial n c) = initial n (c + 1) := by
  ext i
  simp only [initial, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff]
  omega

/-- The coordinate `c` is not among the first `c` coordinates. -/
theorem notMem_initial {n c : ℕ} (hc : c < n) : (⟨c, hc⟩ : Fin n) ∉ initial n c := by
  simp [initial]

variable (S : StripSystem)

/-- A strip system with the nodes `0, 1, …, n` in mode `i` has `n + 1` nodes there. -/
theorem size_of_nodes {i n : ℕ} (h : S.nodes i = List.range (n + 1)) : S.size i = n + 1 := by
  rw [StripSystem.size, h, List.length_range]

/-- With the nodes `0, 1, …, n` in mode `i`, the node of index `x ≤ n` is `x`. -/
theorem node_of_nodes {i n : ℕ} (h : S.nodes i = List.range (n + 1)) {x : ℕ} (hx : x < n + 1) :
    S.node i x = x := by
  rw [StripSystem.node, h, List.getD_eq_getElem?_getD, List.getElem?_range hx, Option.getD_some]

/-- With the nodes `0, 1, …, n` in mode `i`, every step has length one. -/
theorem len_of_nodes {i n : ℕ} (h : S.nodes i = List.range (n + 1)) {x : ℕ} (hx : x + 1 < n + 1) :
    S.len i (x + 1) = 1 := by
  rw [StripSystem.len, node_of_nodes S h hx, Nat.add_sub_cancel, node_of_nodes S h (by omega)]
  omega

/-- The strip value is at most the tangent dimension. Let `u_h ∈ L^{n₀}`, `v_h ∈ L^{n₁}` and
`w_h ∈ L^{n₂}` be families of vectors, and let `S` be a strip system whose nodes in each mode `i`
are the widths `0, 1, …, n_i`. Suppose that each pair of the three families has the exchange
property, that each base pair bound of `S` at widths `x` and `y` is at most the pair rank of the
two families with their first `x` and `y` coordinates retained, and that each seed of `S` is at
most the dimension of the tangent space projected to its box. Then the value of `S` is at most
the dimension of the tangent space at `∑_h u_h ⊗ v_h ⊗ w_h`. -/
theorem value_le_finrank_cpTangent {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L)
    (h₀ : S.nodes 0 = List.range (n₀ + 1)) (h₁ : S.nodes 1 = List.range (n₁ + 1))
    (h₂ : S.nodes 2 = List.range (n₂ + 1))
    (hex₀ : PairExchange v w) (hex₁ : PairExchange u w) (hex₂ : PairExchange u v)
    (hp₀ : ∀ x < n₁ + 1, ∀ y < n₂ + 1, S.pair 1 2 x y ≤
      pairRank (fun h => mask (initial n₁ x) (v h)) (fun h => mask (initial n₂ y) (w h)))
    (hp₁ : ∀ x < n₀ + 1, ∀ y < n₂ + 1, S.pair 0 2 x y ≤
      pairRank (fun h => mask (initial n₀ x) (u h)) (fun h => mask (initial n₂ y) (w h)))
    (hp₂ : ∀ x < n₀ + 1, ∀ y < n₁ + 1, S.pair 0 1 x y ≤
      pairRank (fun h => mask (initial n₀ x) (u h)) (fun h => mask (initial n₁ y) (v h)))
    (hseed : ∀ c₀ < n₀ + 1, ∀ c₁ < n₁ + 1, ∀ c₂ < n₂ + 1, S.seed c₀ c₁ c₂ ≤
      finrank L (boxTangent u v w (initial n₀ c₀) (initial n₁ c₁) (initial n₂ c₂))) :
    S.value ≤ finrank L (cpTangent u v w) := by
  have hs₀ := size_of_nodes S h₀
  have hs₁ := size_of_nodes S h₁
  have hs₂ := size_of_nodes S h₂
  let U : ℕ → ℕ → ℕ → ℕ := fun c₀ c₁ c₂ =>
    finrank L (boxTangent u v w (initial n₀ c₀) (initial n₁ c₁) (initial n₂ c₂))
  -- The closed tables stay below the pair ranks.
  have ht₀ : ∀ c₁ < n₁ + 1, ∀ c₂ < n₂ + 1, S.table 0 c₁ c₂ ≤
      pairRank (fun h => mask (initial n₁ c₁) (v h)) (fun h => mask (initial n₂ c₂) (w h)) := by
    intro c₁ hc₁ c₂ hc₂
    have := closeTable_le_pairRank_initial v w hex₀ (S.base 0) (fun x hx y hy => by
      change S.pair 1 2 (S.node 1 x) (S.node 2 y) ≤ _
      rw [node_of_nodes S h₁ hx, node_of_nodes S h₂ hy]
      exact hp₀ x hx y hy) c₁ hc₁ c₂ hc₂
    simpa [StripSystem.table, otherFst, otherSnd, hs₁, hs₂] using this
  have ht₁ : ∀ c₀ < n₀ + 1, ∀ c₂ < n₂ + 1, S.table 1 c₀ c₂ ≤
      pairRank (fun h => mask (initial n₀ c₀) (u h)) (fun h => mask (initial n₂ c₂) (w h)) := by
    intro c₀ hc₀ c₂ hc₂
    have := closeTable_le_pairRank_initial u w hex₁ (S.base 1) (fun x hx y hy => by
      change S.pair 0 2 (S.node 0 x) (S.node 2 y) ≤ _
      rw [node_of_nodes S h₀ hx, node_of_nodes S h₂ hy]
      exact hp₁ x hx y hy) c₀ hc₀ c₂ hc₂
    simpa [StripSystem.table, otherFst, otherSnd, hs₀, hs₂] using this
  have ht₂ : ∀ c₀ < n₀ + 1, ∀ c₁ < n₁ + 1, S.table 2 c₀ c₁ ≤
      pairRank (fun h => mask (initial n₀ c₀) (u h)) (fun h => mask (initial n₁ c₁) (v h)) := by
    intro c₀ hc₀ c₁ hc₁
    have := closeTable_le_pairRank_initial u v hex₂ (S.base 2) (fun x hx y hy => by
      change S.pair 0 1 (S.node 0 x) (S.node 1 y) ≤ _
      rw [node_of_nodes S h₀ hx, node_of_nodes S h₁ hy]
      exact hp₂ x hx y hy) c₀ hc₀ c₁ hc₁
    simpa [StripSystem.table, otherFst, otherSnd, hs₀, hs₁] using this
  have hval := S.value_le_of U (by omega) (by omega) (by omega)
    (fun c₀ c₁ c₂ hc₀ hc₁ hc₂ => by
      rw [node_of_nodes S h₀ (by omega), node_of_nodes S h₁ (by omega),
        node_of_nodes S h₂ (by omega)]
      exact hseed c₀ (by omega) c₁ (by omega) c₂ (by omega))
    (fun c₀ c₁ c₂ hc₀ hc₁ hc₂ => by
      rw [len_of_nodes S h₀ (by omega), one_mul]
      refine (Nat.add_le_add_left (ht₀ c₁ (by omega) c₂ (by omega)) _).trans ?_
      have := finrank_boxTangent_add_le₀ u v w (initial n₁ c₁) (initial n₂ c₂)
        (notMem_initial (n := n₀) (c := c₀) (by omega))
      rwa [insert_initial] at this)
    (fun c₀ c₁ c₂ hc₀ hc₁ hc₂ => by
      rw [len_of_nodes S h₁ (by omega), one_mul]
      refine (Nat.add_le_add_left (ht₁ c₀ (by omega) c₂ (by omega)) _).trans ?_
      have := finrank_boxTangent_add_le₁ u v w (initial n₀ c₀) (initial n₂ c₂)
        (notMem_initial (n := n₁) (c := c₁) (by omega))
      rwa [insert_initial] at this)
    (fun c₀ c₁ c₂ hc₀ hc₁ hc₂ => by
      rw [len_of_nodes S h₂ (by omega), one_mul]
      refine (Nat.add_le_add_left (ht₂ c₀ (by omega) c₁ (by omega)) _).trans ?_
      have := finrank_boxTangent_add_le₂ u v w (initial n₀ c₀) (initial n₁ c₁)
        (notMem_initial (n := n₂) (c := c₂) (by omega))
      rwa [insert_initial] at this)
  rw [hs₀, hs₁, hs₂] at hval
  refine hval.trans (le_of_eq ?_)
  simp only [U, Nat.add_sub_cancel]
  rw [initial_self, initial_self, initial_self, boxTangent_univ]


/-- An invertible change of basis in each mode keeps the dimension of the tangent space. -/
theorem finrank_cpTangent_mulVec {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (P : Matrix (Fin n₀) (Fin n₀) L)
    (Q : Matrix (Fin n₁) (Fin n₁) L) (R : Matrix (Fin n₂) (Fin n₂) L) (hP : IsUnit P)
    (hQ : IsUnit Q) (hR : IsUnit R) :
    finrank L (cpTangent (fun h => P *ᵥ u h) (fun h => Q *ᵥ v h) (fun h => R *ᵥ w h)) =
      finrank L (cpTangent u v w) := by
  rw [← map_transformLin_cpTangent u v w P Q R (Matrix.mulVec_surjective_iff_isUnit.mpr hP)
    (Matrix.mulVec_surjective_iff_isUnit.mpr hQ) (Matrix.mulVec_surjective_iff_isUnit.mpr hR)]
  have hinj : Function.Injective (transformLin P Q R) := by
    intro T T' e
    have := congrArg (fun X => Tensor.transform X P⁻¹ Q⁻¹ R⁻¹) e
    simp only [transformLin_apply, Tensor.transform_transform] at this
    rwa [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR), Tensor.transform_one,
      Tensor.transform_one] at this
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-- The strip value is at most the tangent dimension after a generic flag. Let `u_h ∈ L^{n₀}`,
`v_h ∈ L^{n₁}` and `w_h ∈ L^{n₂}` be families of vectors, and let `k ⊆ L` be an infinite
subfield. Then there are invertible matrices `G₀`, `G₁` and `G₂` over `k` with the following
property. Write `u'_h`, `v'_h` and `w'_h` for the vectors after the changes of basis `G_i`. Let
`S` be a strip system whose nodes in each mode `i` are the widths `0, 1, …, n_i`, whose base pair
bounds are at most the pair ranks of the primed families with initial segments retained, and
whose seeds are at most the dimensions of the projected tangent spaces at the primed factors.
Then the value of `S` is at most the dimension of the tangent space at
`∑_h u_h ⊗ v_h ⊗ w_h`. -/
theorem exists_flags_value_le_finrank_cpTangent {k : Type*} [Field k] [Infinite k] [Algebra k L]
    {q n₀ n₁ n₂ : ℕ} (u : Fin q → Fin n₀ → L) (v : Fin q → Fin n₁ → L)
    (w : Fin q → Fin n₂ → L) :
    ∃ (G₀ : Matrix (Fin n₀) (Fin n₀) k) (G₁ : Matrix (Fin n₁) (Fin n₁) k)
      (G₂ : Matrix (Fin n₂) (Fin n₂) k), G₀.det ≠ 0 ∧ G₁.det ≠ 0 ∧ G₂.det ≠ 0 ∧
      ∀ S : StripSystem, S.nodes 0 = List.range (n₀ + 1) → S.nodes 1 = List.range (n₁ + 1) →
        S.nodes 2 = List.range (n₂ + 1) →
        (∀ x < n₁ + 1, ∀ y < n₂ + 1, S.pair 1 2 x y ≤
          pairRank (fun h => mask (initial n₁ x) (G₁.map (algebraMap k L) *ᵥ v h))
            (fun h => mask (initial n₂ y) (G₂.map (algebraMap k L) *ᵥ w h))) →
        (∀ x < n₀ + 1, ∀ y < n₂ + 1, S.pair 0 2 x y ≤
          pairRank (fun h => mask (initial n₀ x) (G₀.map (algebraMap k L) *ᵥ u h))
            (fun h => mask (initial n₂ y) (G₂.map (algebraMap k L) *ᵥ w h))) →
        (∀ x < n₀ + 1, ∀ y < n₁ + 1, S.pair 0 1 x y ≤
          pairRank (fun h => mask (initial n₀ x) (G₀.map (algebraMap k L) *ᵥ u h))
            (fun h => mask (initial n₁ y) (G₁.map (algebraMap k L) *ᵥ v h))) →
        (∀ c₀ < n₀ + 1, ∀ c₁ < n₁ + 1, ∀ c₂ < n₂ + 1, S.seed c₀ c₁ c₂ ≤
          finrank L (boxTangent (fun h => G₀.map (algebraMap k L) *ᵥ u h)
            (fun h => G₁.map (algebraMap k L) *ᵥ v h) (fun h => G₂.map (algebraMap k L) *ᵥ w h)
            (initial n₀ c₀) (initial n₁ c₁) (initial n₂ c₂))) →
        S.value ≤ finrank L (cpTangent u v w) := by
  let n : Fin 3 → ℕ := ![n₀, n₁, n₂]
  let x : (i : Fin 3) → Fin q → Fin (n i) → L :=
    Fin.cases (motive := fun i => Fin q → Fin (n i) → L) u
      (Fin.cases (motive := fun i => Fin q → Fin (n i.succ) → L) v
        (Fin.cases (motive := fun i => Fin q → Fin (n i.succ.succ) → L) w finZeroElim))
  obtain ⟨G, hdet, hex⟩ := exists_generic_flags (k := k) x
  refine ⟨G 0, G 1, G 2, hdet 0, hdet 1, hdet 2, fun S h₀ h₁ h₂ hp₀ hp₁ hp₂ hseed => ?_⟩
  have hunit : ∀ i, IsUnit ((G i).map (algebraMap k L)) := fun i => by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr (hdet i))
  rw [← finrank_cpTangent_mulVec u v w _ _ _ (hunit 0) (hunit 1) (hunit 2)]
  exact value_le_finrank_cpTangent S _ _ _ h₀ h₁ h₂
    (fun I J => hex 1 2 (by decide) I J) (fun I J => hex 0 2 (by decide) I J)
    (fun I J => hex 0 1 (by decide) I J) hp₀ hp₁ hp₂ hseed

end OpenTanuki.Additivity.ExplicitPair.StripBound
