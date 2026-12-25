import OpenTanuki.Tensor.ProjectionTest
import OpenTanuki.Tensor.KroneckerTransform
import OpenTanuki.Algebra.VariablePermutation

/-! Exchanging the first two modes of a modified sum.

Let `T` be a tensor of format `n_0 × n_1 × n_2`. Its mode swap `T.swap` has format
`n_1 × n_0 × n_2` and entries `T.swap b a c = T a b c`. A decomposition of `T` into pure tensors
`a_t ⊗ b_t ⊗ c_t` gives a decomposition of `T.swap` into the pure tensors `b_t ⊗ a_t ⊗ c_t`, so
the swap preserves rank (`tensorRank_swap`).

The modified sum of factors `x_{ih}`, opposite factors `y_{ih}` and maps `L_i`, for modes `i < 3`
and terms `h < q`, is
`∑ h, (x_{0h} ⊗ x_{1h} ⊗ x_{2h} + L_0 y_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ L_1 y_{1h} ⊗ x_{2h} +
x_{0h} ⊗ x_{1h} ⊗ L_2 y_{2h})`. Exchange the modes `0` and `1` together with their data: the
vectors `x_{0h}` and `x_{1h}` change places, so do `y_{0h}` and `y_{1h}`, and so do the maps
`L_0` and `L_1`. The exchanged data live in a format `n'` with `n'_0 = n_1`, `n'_1 = n_0` and
`n'_2 = n_2`, and are read through the identifications of the coordinate sets `Fin n'_i` that
these equalities give. For `n' = (n_1, n_0, n_2)` the identifications are identities, and when
`n_0 = n_1` one may take `n' = n`. The modified sum of the exchanged data is the mode swap of the
original modified sum, read through the same identifications, so it has the same rank.

A ring isomorphism `φ` applied to every entry preserves the rank of a tensor, and a ring
homomorphism between fields preserves the rank of a matrix. Applying `φ` to every entry of a
modified sum gives the modified sum of the images of its data.

Generic data. Let `K` be a field and let `J` be a set of labels. Consider independent variables
`z_{j,i,h,d}` for labels `j ∈ J`, modes `i < 3`, terms `h < q` and coordinates `d < n_i`. Let `F`
be the algebraic closure of the field `K(z)` of rational functions, and give the label `j` the
factors `x^j_{ih} := (z_{j,i,h,d})_d`. Suppose `n_0 = n_1`. The permutation of the variables that
exchanges the modes `0` and `1` induces an automorphism `φ` of `F` that fixes `K` and maps the
factors of every label to the same factors with the modes `0` and `1` exchanged. Hence, for labels
`j`, `j'` and maps `L_i` over `F`, the modified sum of `x^j`, `x^{j'}` and `L` has the same rank as
the modified sum of `x^j`, `x^{j'}` and the maps `(φ L_1, φ L_0, φ L_2)`. The new maps have the rank
profile `(rank L_1, rank L_0, rank L_2)`. Therefore a bound that holds for every generic modified
sum with rank profile `(p_0, p_1, p_2)` holds for every generic modified sum with rank profile
`(p_1, p_0, p_2)`.

There is a second route to the same transfer. The coordinates of the exchanged data are the
coordinates of the original data in another order. So two properties survive the exchange: the
coordinates of the `x_{ih}` and the `y_{ih}` are together algebraically independent over `K`, and
`F` is algebraic over the field they generate. A theorem that assumes only these two properties
therefore applies to the exchanged data as well.
-/

namespace OpenTanuki

open Matrix

/-! ## Ranks under ring homomorphisms -/

section RingMap

/-- A ring isomorphism `φ` applied to every entry of a tensor preserves its rank. -/
theorem tensorRank_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    {m n k : ℕ} (T : Tensor m n k R) : tensorRank (fun a b c => φ (T a b c)) = tensorRank T := by
  refine le_antisymm (tensorRank_map_le φ.toRingHom T) ?_
  have h := tensorRank_map_le φ.symm.toRingHom fun a b c => φ (T a b c)
  simpa using h

/-- A ring homomorphism `f` between fields preserves the rank of a matrix. -/
theorem rank_map_of_field {F F' G : Type*} [Field F] [Field F'] [FunLike G F F']
    [RingHomClass G F F'] (f : G) {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n F) :
    (A.map f).rank = A.rank := by
  classical
  set f' : F →+* F' := RingHomClass.toRingHom f
  change (A.map f').rank = A.rank
  apply le_antisymm
  · obtain ⟨r, e, h⟩ := exists_submatrix_det_ne_zero_of_le_rank (A.map f') le_rfl
    have h' : (A.submatrix r e).det ≠ 0 := fun h0 => h (by
      rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
    have hr := rank_of_det_ne_zero h'
    rw [Fintype.card_fin] at hr
    exact hr ▸ rank_submatrix_le A r e
  · obtain ⟨r, e, h⟩ := exists_submatrix_det_ne_zero_of_le_rank A le_rfl
    have h' : ((A.map f').submatrix r e).det ≠ 0 := by
      rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero f').2 h
    have hr := rank_of_det_ne_zero h'
    rw [Fintype.card_fin] at hr
    exact hr ▸ rank_submatrix_le (A.map f') r e

variable {R S : Type*} [CommRing R] [CommRing S] {n : Fin 3 → ℕ} {q : ℕ}

/-- A ring homomorphism `f` applied to every entry of a modified sum gives the modified sum of the
images of the factors, of the opposite factors and of the maps. -/
theorem map_modifiedSum {G : Type*} [FunLike G R S] [RingHomClass G R S] (f : G)
    (x y : (i : Fin 3) → Fin q → Vec (n i) R) (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (fun a b c => f (modifiedSum x y L a b c)) =
      modifiedSum (fun i h d => f (x i h d)) (fun i h d => f (y i h d)) fun i => (L i).map f := by
  funext a b c
  simp [modifiedSum, shiftedSum, Tensor.pure, Finset.sum_apply, Matrix.mulVec, dotProduct]

end RingMap

/-! ## Exchanging the modes `0` and `1` -/

section Swap

variable {R : Type*} {n n' : Fin 3 → ℕ} {q : ℕ}

/-- Vectors `x_{ih}` in the format `n` with the modes `0` and `1` exchanged, in a format `n'` with
`n'_0 = n_1`, `n'_1 = n_0` and `n'_2 = n_2`. The new vectors of mode `0` are the `x_{1h}`, the new
vectors of mode `1` are the `x_{0h}`, and the vectors of mode `2` are kept, each read through the
identification of the coordinate sets given by the three equalities. For `n' = (n_1, n_0, n_2)`
these identifications are identities. For `n_0 = n_1` one may take `n' = n`. -/
def swapModes (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x : (i : Fin 3) → Fin q → Vec (n i) R) : (i : Fin 3) → Fin q → Vec (n' i) R
  | 0 => fun h d => x 1 h (finCongr h₀ d)
  | 1 => fun h d => x 0 h (finCongr h₁ d)
  | 2 => fun h d => x 2 h (finCongr h₂ d)

/-- Maps `L_i` in the format `n` with the modes `0` and `1` exchanged, in a format `n'` with
`n'_0 = n_1`, `n'_1 = n_0` and `n'_2 = n_2`. The new map of mode `0` is `L_1`, the new map of mode
`1` is `L_0`, and the map of mode `2` is kept, each read through the identification of the
coordinate sets given by the three equalities. -/
def swapMaps (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (i : Fin 3) → Matrix (Fin (n' i)) (Fin (n' i)) R
  | 0 => (L 1).submatrix (finCongr h₀) (finCongr h₀)
  | 1 => (L 0).submatrix (finCongr h₁) (finCongr h₁)
  | 2 => (L 2).submatrix (finCongr h₂) (finCongr h₂)

section Ring

variable [CommRing R]

/-- The new map of mode `0` has the rank of `L_1`. -/
@[simp] theorem rank_swapMaps_zero (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (swapMaps h₀ h₁ h₂ L 0).rank = (L 1).rank :=
  rank_submatrix _ _ _

/-- The new map of mode `1` has the rank of `L_0`. -/
@[simp] theorem rank_swapMaps_one (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (swapMaps h₀ h₁ h₂ L 1).rank = (L 0).rank :=
  rank_submatrix _ _ _

/-- The map of mode `2` keeps its rank. -/
@[simp] theorem rank_swapMaps_two (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (swapMaps h₀ h₁ h₂ L 2).rank = (L 2).rank :=
  rank_submatrix _ _ _

omit [CommRing R] in
/-- In a format with `n_0 = n_1`, exchanging the modes `0` and `1` of the maps twice gives the
original maps. -/
@[simp] theorem swapMaps_swapMaps (hn : n 0 = n 1)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    swapMaps hn hn.symm rfl (swapMaps hn hn.symm rfl L) = L := by
  funext i
  match i with
  | 0 => ext a b; simp [swapMaps]
  | 1 => ext a b; simp [swapMaps]
  | 2 => ext a b; simp [swapMaps]

/-- Multiplying a vector by a matrix commutes with the identification of `Fin a` with `Fin b`. -/
theorem submatrix_finCongr_mulVec {a b : ℕ} (hab : a = b) (M : Matrix (Fin b) (Fin b) R)
    (v : Vec b R) (c : Fin a) :
    (M.submatrix (finCongr hab) (finCongr hab) *ᵥ fun d => v (finCongr hab d)) c =
      (M *ᵥ v) (finCongr hab c) := by
  subst hab
  rfl

/-- The entries of a modified sum over a commutative ring. -/
private theorem modifiedSum_apply_eq_sum (x y : (i : Fin 3) → Fin q → Vec (n i) R)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) (a : Fin (n 0)) (b : Fin (n 1))
    (c : Fin (n 2)) :
    modifiedSum x y L a b c = ∑ h, (x 0 h a * x 1 h b * x 2 h c +
      (L 0 *ᵥ y 0 h) a * x 1 h b * x 2 h c + x 0 h a * (L 1 *ᵥ y 1 h) b * x 2 h c +
      x 0 h a * x 1 h b * (L 2 *ᵥ y 2 h) c) := by
  simp [modifiedSum, shiftedSum, Finset.sum_apply, Tensor.pure]

/-- Exchanging the data of the modes `0` and `1` of a modified sum gives its mode swap. Let
`x_{ih}`, `y_{ih}` and `L_i` be the factors, the opposite factors and the maps of a modified sum
in the format `n = (n_0, n_1, n_2)`, and let `n'` be a format with `n'_0 = n_1`, `n'_1 = n_0` and
`n'_2 = n_2`. The modified sum of the exchanged data, in the format `n'`, is the mode swap of the
original modified sum, read through the identifications of the coordinate sets. -/
theorem modifiedSum_swapModes (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x y : (i : Fin 3) → Fin q → Vec (n i) R)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    modifiedSum (swapModes h₀ h₁ h₂ x) (swapModes h₀ h₁ h₂ y) (swapMaps h₀ h₁ h₂ L) =
      (modifiedSum x y L).swap.reindex (finCongr h₀) (finCongr h₁) (finCongr h₂) := by
  funext a b c
  simp only [Tensor.reindex, Tensor.swap, modifiedSum_apply_eq_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [swapModes, swapMaps]
  rw [submatrix_finCongr_mulVec, submatrix_finCongr_mulVec, submatrix_finCongr_mulVec]
  ring

/-- Exchanging the data of the modes `0` and `1` of a modified sum preserves its rank. With the
notation of `modifiedSum_swapModes`, the modified sum of the exchanged data has the rank of the
original modified sum. -/
theorem tensorRank_modifiedSum_swapModes (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x y : (i : Fin 3) → Fin q → Vec (n i) R)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) R) :
    tensorRank (modifiedSum (swapModes h₀ h₁ h₂ x) (swapModes h₀ h₁ h₂ y)
      (swapMaps h₀ h₁ h₂ L)) = tensorRank (modifiedSum x y L) := by
  rw [modifiedSum_swapModes, tensorRank_reindex_eq, tensorRank_swap]

end Ring

end Swap

/-! ## Generic data stays generic under the exchange -/

section Coordinates

variable {n n' : Fin 3 → ℕ} {q : ℕ}

/-- The bijection of factor coordinates that exchanges the coordinates of the modes `0` and `1`,
from a format `n'` with `n'_0 = n_1`, `n'_1 = n_0` and `n'_2 = n_2` to the format `n`. -/
def swapCoord (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2) :
    FactorCoord (n' 0) (n' 1) (n' 2) q → FactorCoord (n 0) (n 1) (n 2) q
  | (h, Sum.inl a) => (h, Sum.inr (Sum.inl (finCongr h₀ a)))
  | (h, Sum.inr (Sum.inl b)) => (h, Sum.inl (finCongr h₁ b))
  | (h, Sum.inr (Sum.inr c)) => (h, Sum.inr (Sum.inr (finCongr h₂ c)))

/-- The exchange of the coordinates of the modes `0` and `1` is a bijection. -/
theorem swapCoord_bijective (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2) :
    Function.Bijective (swapCoord (q := q) h₀ h₁ h₂) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun
    | (h, Sum.inl a) => (h, Sum.inr (Sum.inl (finCongr h₁.symm a)))
    | (h, Sum.inr (Sum.inl b)) => (h, Sum.inl (finCongr h₀.symm b))
    | (h, Sum.inr (Sum.inr c)) => (h, Sum.inr (Sum.inr (finCongr h₂.symm c))), ?_, ?_⟩ <;>
  rintro ⟨h, a | b | c⟩ <;> simp [swapCoord]

/-- The factor coordinates of exchanged vectors are the factor coordinates of the original vectors,
in the order given by `swapCoord`. -/
theorem factorCoords_swapModes {R : Type*} (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0)
    (h₂ : n' 2 = n 2) (x : (i : Fin 3) → Fin q → Vec (n i) R) :
    factorCoords (swapModes h₀ h₁ h₂ x 0) (swapModes h₀ h₁ h₂ x 1) (swapModes h₀ h₁ h₂ x 2) =
      factorCoords (x 0) (x 1) (x 2) ∘ swapCoord h₀ h₁ h₂ := by
  funext p
  rcases p with ⟨h, a | b | c⟩ <;> rfl

/-- The coordinates of exchanged data are the coordinates of the original data. Let `x_{ih}` and
`y_{ih}` be vectors in the format `n`. The coordinates of the exchanged vectors, together, form
the same set as the coordinates of the original vectors. -/
theorem range_swapModes {F : Type*} (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F) :
    Set.range (Sum.elim
      (factorCoords (swapModes h₀ h₁ h₂ x 0) (swapModes h₀ h₁ h₂ x 1) (swapModes h₀ h₁ h₂ x 2))
      (factorCoords (swapModes h₀ h₁ h₂ y 0) (swapModes h₀ h₁ h₂ y 1)
        (swapModes h₀ h₁ h₂ y 2))) =
    Set.range (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))) := by
  rw [factorCoords_swapModes, factorCoords_swapModes, ← Sum.elim_comp_map]
  exact Function.Surjective.range_comp
    (Sum.map_surjective.2 ⟨(swapCoord_bijective h₀ h₁ h₂).surjective,
      (swapCoord_bijective h₀ h₁ h₂).surjective⟩) _

/-- Algebraic independence survives the exchange of the modes `0` and `1`. Let `x_{ih}` and
`y_{ih}` be vectors in the format `n` whose coordinates are together algebraically independent
over `K`. Then the coordinates of the exchanged vectors are together algebraically independent
over `K`. -/
theorem algebraicIndependent_swapModes {K F : Type*} [CommRing K] [CommRing F] [Algebra K F]
    (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hind : AlgebraicIndependent K
      (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2)))) :
    AlgebraicIndependent K (Sum.elim
      (factorCoords (swapModes h₀ h₁ h₂ x 0) (swapModes h₀ h₁ h₂ x 1) (swapModes h₀ h₁ h₂ x 2))
      (factorCoords (swapModes h₀ h₁ h₂ y 0) (swapModes h₀ h₁ h₂ y 1)
        (swapModes h₀ h₁ h₂ y 2))) := by
  rw [factorCoords_swapModes, factorCoords_swapModes, ← Sum.elim_comp_map]
  exact hind.comp _ (Sum.map_injective.2 ⟨(swapCoord_bijective h₀ h₁ h₂).injective,
    (swapCoord_bijective h₀ h₁ h₂).injective⟩)

/-- Algebraicity over the coordinates survives the exchange of the modes `0` and `1`. Let `x_{ih}`
and `y_{ih}` be vectors over a field `F` in the format `n`, and suppose that `F` is algebraic over
the subfield generated over `K` by their coordinates. Then `F` is algebraic over the subfield
generated over `K` by the coordinates of the exchanged vectors. -/
theorem isAlgebraic_swapModes {K F : Type*} [Field K] [Field F] [Algebra K F]
    (h₀ : n' 0 = n 1) (h₁ : n' 1 = n 0) (h₂ : n' 2 = n 2)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (halg : ∀ v : F, IsAlgebraic (IntermediateField.adjoin K (Set.range
      (Sum.elim (factorCoords (x 0) (x 1) (x 2)) (factorCoords (y 0) (y 1) (y 2))))) v)
    (v : F) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range (Sum.elim
      (factorCoords (swapModes h₀ h₁ h₂ x 0) (swapModes h₀ h₁ h₂ x 1) (swapModes h₀ h₁ h₂ x 2))
      (factorCoords (swapModes h₀ h₁ h₂ y 0) (swapModes h₀ h₁ h₂ y 1)
        (swapModes h₀ h₁ h₂ y 2))))) v := by
  rw [range_swapModes]
  exact halg v

end Coordinates

/-! ## Transfer of rank profiles by a field automorphism -/

section Transfer

variable {F : Type*} [Field F] {n : Fin 3 → ℕ} {q : ℕ}

/-- Rank invariance under an automorphism that exchanges the modes `0` and `1`. Let `x_{ih}` and
`y_{ih}` be vectors over a field `F` in a format with `n_0 = n_1`, and let `φ` be a ring
automorphism of `F` that maps every coordinate of the `x_{ih}` and of the `y_{ih}` to the
corresponding coordinate of the exchanged vectors. Then, for all maps `L_i` over `F`, the
modified sum of `x`, `y` and `L` has the same rank as the modified sum of `x`, `y` and the maps
`(φ L_1, φ L_0, φ L_2)`. -/
theorem tensorRank_modifiedSum_swapMaps_of_ringEquiv (hn : n 0 = n 1) (φ : F ≃+* F)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : ∀ i h d, φ (x i h d) = swapModes hn hn.symm rfl x i h d)
    (hy : ∀ i h d, φ (y i h d) = swapModes hn hn.symm rfl y i h d)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    tensorRank (modifiedSum x y (swapMaps hn hn.symm rfl fun i => (L i).map φ)) =
      tensorRank (modifiedSum x y L) := by
  have ex : (fun i h d => φ (x i h d)) = swapModes hn hn.symm rfl x :=
    funext fun i => funext fun h => funext fun d => hx i h d
  have ey : (fun i h d => φ (y i h d)) = swapModes hn hn.symm rfl y :=
    funext fun i => funext fun h => funext fun d => hy i h d
  rw [← tensorRank_map_ringEquiv φ (modifiedSum x y L), map_modifiedSum φ x y L, ex, ey,
    ← tensorRank_modifiedSum_swapModes hn hn.symm rfl x y
      (swapMaps hn hn.symm rfl fun i => (L i).map φ), swapMaps_swapMaps]

/-- Exchange of rank profiles under an automorphism that exchanges the modes `0` and `1`. With
`x`, `y` and `φ` as in `tensorRank_modifiedSum_swapMaps_of_ringEquiv`, every family of maps
`L_i` over `F` has a partner family `L'_i` with the rank profile
`(rank L_1, rank L_0, rank L_2)`, whose modified sum with `x` and `y` has the same rank as that
of `L`. -/
theorem exists_modifiedSum_exchange_of_ringEquiv (hn : n 0 = n 1) (φ : F ≃+* F)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : ∀ i h d, φ (x i h d) = swapModes hn hn.symm rfl x i h d)
    (hy : ∀ i h d, φ (y i h d) = swapModes hn hn.symm rfl y i h d)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F) :
    ∃ L' : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F,
      ((L' 0).rank, (L' 1).rank, (L' 2).rank) = ((L 1).rank, (L 0).rank, (L 2).rank) ∧
      tensorRank (modifiedSum x y L') = tensorRank (modifiedSum x y L) := by
  refine ⟨swapMaps hn hn.symm rfl fun i => (L i).map φ, ?_,
    tensorRank_modifiedSum_swapMaps_of_ringEquiv hn φ x y hx hy L⟩
  rw [rank_swapMaps_zero, rank_swapMaps_one, rank_swapMaps_two, rank_map_of_field,
    rank_map_of_field, rank_map_of_field]

/-- Transfer of a bound from a rank profile to the exchanged profile. With `x`, `y` and `φ` as in
`tensorRank_modifiedSum_swapMaps_of_ringEquiv`, let `P` be a property of rank profiles and
`Q` a property of tensor ranks. Suppose that the modified sum of `x`, `y` and `L` has a rank with
property `Q` whenever the profile `(rank L_0, rank L_1, rank L_2)` has property `P`. Then the same
holds whenever the exchanged profile `(rank L_1, rank L_0, rank L_2)` has property `P`. -/
theorem modifiedSum_profile_exchange_of_ringEquiv (hn : n 0 = n 1) (φ : F ≃+* F)
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (hx : ∀ i h d, φ (x i h d) = swapModes hn hn.symm rfl x i h d)
    (hy : ∀ i h d, φ (y i h d) = swapModes hn hn.symm rfl y i h d)
    {P : ℕ × ℕ × ℕ → Prop} {Q : ℕ → Prop}
    (hPQ : ∀ L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F,
      P ((L 0).rank, (L 1).rank, (L 2).rank) → Q (tensorRank (modifiedSum x y L)))
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (hL : P ((L 1).rank, (L 0).rank, (L 2).rank)) : Q (tensorRank (modifiedSum x y L)) := by
  obtain ⟨L', hrank, heq⟩ := exists_modifiedSum_exchange_of_ringEquiv hn φ x y hx hy L
  rw [← heq]
  exact hPQ L' (hrank ▸ hL)

end Transfer

/-! ## Generic modified sums -/

/-- The variables `z_{j,i,h,d}` of generic modified sums: a label `j ∈ J`, a mode `i < 3`, a term
`h < q` and a coordinate `d < n_i`. -/
abbrev ModeVar (J : Type*) (q : ℕ) (n : Fin 3 → ℕ) : Type _ :=
  (_ : J) × (i : Fin 3) × Fin q × Fin (n i)

namespace ModeVar

variable {J : Type*} {q : ℕ} {n : Fin 3 → ℕ}

/-- The exchange of the modes `0` and `1` on the variables, for a format with `n_0 = n_1`. It maps
`z_{j,0,h,d}` to `z_{j,1,h,d}` and `z_{j,1,h,d}` to `z_{j,0,h,d}`, through the identification of
`Fin n_0` with `Fin n_1`, and fixes the variables of mode `2`. -/
def exchange (hn : n 0 = n 1) : ModeVar J q n → ModeVar J q n
  | ⟨j, 0, h, d⟩ => ⟨j, 1, h, finCongr hn d⟩
  | ⟨j, 1, h, d⟩ => ⟨j, 0, h, finCongr hn.symm d⟩
  | ⟨j, 2, h, d⟩ => ⟨j, 2, h, d⟩

/-- Exchanging the modes `0` and `1` of the variables twice gives the original variables. -/
theorem exchange_involutive (hn : n 0 = n 1) :
    Function.Involutive (exchange (J := J) (q := q) hn) := by
  rintro ⟨j, i, h, d⟩
  match i, d with
  | 0, d => simp [exchange]
  | 1, d => simp [exchange]
  | 2, d => rfl

/-- The exchange of the modes `0` and `1` as a permutation of the variables. -/
def exchangeEquiv (hn : n 0 = n 1) : ModeVar J q n ≃ ModeVar J q n :=
  (exchange_involutive hn).toPerm _

end ModeVar

section Generic

variable (K : Type*) [Field K] {J : Type*} {q : ℕ} {n : Fin 3 → ℕ}

/-- The generic factors of the label `j`: the vector `x^j_{ih}` has the coordinates
`z_{j,i,h,d}`, as elements of the algebraic closure of the field `K(z)` of rational functions. -/
noncomputable def modeVarFactors (j : J) :
    (i : Fin 3) → Fin q → Vec (n i) (RatFuncClosure K (ModeVar J q n)) :=
  fun i h d => closureVar K (ModeVar J q n) ⟨j, i, h, d⟩

/-- The automorphism of the algebraic closure of `K(z)` induced by the exchange of the modes `0`
and `1` on the variables maps the generic factors of every label to the exchanged factors. -/
theorem closureRename_modeVarFactors (hn : n 0 = n 1) (j : J) (i : Fin 3) (h : Fin q)
    (d : Fin (n i)) :
    closureRename K (ModeVar.exchangeEquiv hn) (modeVarFactors K j i h d) =
      swapModes hn hn.symm rfl (modeVarFactors K j) i h d := by
  simp only [modeVarFactors, closureRename_closureVar]
  match i, d with
  | 0, d => rfl
  | 1, d => rfl
  | 2, d => rfl

/-- Generic modified sums are symmetric under the exchange of the modes `0` and `1`. Let `K` be a
field, let `F` be the algebraic closure of `K(z)`, and let `n_0 = n_1`. Let `j` and `j'` be
labels and let `L_i` be maps over `F`. Write `φ` for the automorphism of `F` induced by the
exchange of the modes `0` and `1` on the variables. Then the modified sum of the generic factors
of `j`, those of `j'` and the maps `L` has the same rank as the modified sum of the same factors and
the maps `(φ L_1, φ L_0, φ L_2)`. -/
theorem tensorRank_modifiedSum_modeVarFactors_exchange (hn : n 0 = n 1) (j j' : J)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) (RatFuncClosure K (ModeVar J q n))) :
    tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j')
        (swapMaps hn hn.symm rfl fun i => (L i).map (closureRename K (ModeVar.exchangeEquiv hn)))) =
      tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j') L) :=
  tensorRank_modifiedSum_swapMaps_of_ringEquiv hn
    (closureRename K (ModeVar.exchangeEquiv hn)).toRingEquiv _ _
    (closureRename_modeVarFactors K hn j) (closureRename_modeVarFactors K hn j') L

/-- Exchange of rank profiles for generic modified sums. Let `F` be the algebraic closure of `K(z)`,
let `n_0 = n_1`, and let `j` and `j'` be labels. Every family of maps `L_i` over `F` has a partner
family `L'_i` with the rank profile `(rank L_1, rank L_0, rank L_2)`, whose modified sum with the
generic factors of `j` and `j'` has the same rank as that of `L`. -/
theorem exists_modifiedSum_modeVarFactors_exchange (hn : n 0 = n 1) (j j' : J)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) (RatFuncClosure K (ModeVar J q n))) :
    ∃ L' : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) (RatFuncClosure K (ModeVar J q n)),
      ((L' 0).rank, (L' 1).rank, (L' 2).rank) = ((L 1).rank, (L 0).rank, (L 2).rank) ∧
      tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j') L') =
        tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j') L) :=
  exists_modifiedSum_exchange_of_ringEquiv hn
    (closureRename K (ModeVar.exchangeEquiv hn)).toRingEquiv _ _
    (closureRename_modeVarFactors K hn j) (closureRename_modeVarFactors K hn j') L

/-- Transfer of a bound for generic modified sums from a rank profile to the exchanged profile.
Let `F` be the algebraic closure of `K(z)`, let `n_0 = n_1`, and let `j` and `j'` be labels. Let
`P` be a property of rank profiles and `Q` a property of tensor ranks. Suppose that, for all maps
`L_i` over `F` whose profile `(rank L_0, rank L_1, rank L_2)` has property `P`, the modified sum
of the generic factors of `j`, those of `j'` and `L` has a rank with property `Q`. Then the same
holds for all maps `L_i` whose exchanged profile `(rank L_1, rank L_0, rank L_2)` has property
`P`. -/
theorem modifiedSum_modeVarFactors_profile_exchange (hn : n 0 = n 1) (j j' : J)
    {P : ℕ × ℕ × ℕ → Prop} {Q : ℕ → Prop}
    (hPQ : ∀ L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) (RatFuncClosure K (ModeVar J q n)),
      P ((L 0).rank, (L 1).rank, (L 2).rank) →
        Q (tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j') L)))
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) (RatFuncClosure K (ModeVar J q n)))
    (hL : P ((L 1).rank, (L 0).rank, (L 2).rank)) :
    Q (tensorRank (modifiedSum (modeVarFactors K j) (modeVarFactors K j') L)) :=
  modifiedSum_profile_exchange_of_ringEquiv hn
    (closureRename K (ModeVar.exchangeEquiv hn)).toRingEquiv _ _
    (closureRename_modeVarFactors K hn j) (closureRename_modeVarFactors K hn j') hPQ L hL

end Generic

end OpenTanuki
