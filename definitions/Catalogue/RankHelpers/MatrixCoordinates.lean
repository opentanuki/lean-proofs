import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Support.Matrices

/-! Coordinates of structured matrices and the schoolbook bound for their products.

The catalogue lists an upper triangular, symmetric, or diagonal-plus-skew `n × n` matrix by its
entries on and above the diagonal, and a zero-diagonal skew-symmetric one by its entries above the
diagonal, each in row-major order; `upperCoord n i j h` and `strictCoord n i j h` are the indices of
the entry `(i, j)`. Every index is the index of exactly one position, which turns statements about
coordinates into statements about positions. The matrix with a single coordinate `1` is a matrix
unit, or a sum or difference of two matrix units, and the first lemmas compute its entries.

The product of an `n × m` matrix of shape `s` and an `m × p` matrix of shape `t` is a sum of the
`n m p` products of entries `X_ij Y_jk`, each a product of a linear form in the coordinates of the
first factor and one in those of the second, so its tensor rank is at most `n m p`. -/

namespace OpenTanuki.Phase1

open Module Catalogue

section Coordinates

variable {n : ℕ}

/-- Distinct positions on and above the diagonal have distinct indices. -/
theorem upperCoord_inj {i j i' j' : Fin n} {h : i ≤ j} {h' : i' ≤ j'}
    (e : upperCoord n i j h = upperCoord n i' j' h') : i = i' ∧ j = j' := by
  unfold upperCoord at e
  have e2 := (positionEquiv _).symm.injective (Fin.cast_injective _ e)
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e2
  exact e2

/-- Every index of an entry on or above the diagonal is the index of a position `(i, j)` with
`i ≤ j`. -/
theorem exists_upperCoord (a : Fin (n * (n + 1) / 2)) : ∃ i j h, upperCoord n i j h = a := by
  set x := positionEquiv (fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2)
    (Fin.cast (MatrixShape.dim_upper n).symm a) with hx
  have hle : x.1.1 ≤ x.1.2 := by
    have := x.2
    simpa [MatrixShape.IsCoordinate] using this
  refine ⟨x.1.1, x.1.2, hle, ?_⟩
  unfold upperCoord
  rw [show (⟨(x.1.1, x.1.2), _⟩ : {y : Fin n × Fin n // MatrixShape.upper.IsCoordinate y.1 y.2}) = x
    from rfl, hx, Equiv.symm_apply_apply]
  exact Fin.ext rfl

/-- Distinct positions above the diagonal have distinct indices. -/
theorem strictCoord_inj {i j i' j' : Fin n} {h : i < j} {h' : i' < j'}
    (e : strictCoord n i j h = strictCoord n i' j' h') : i = i' ∧ j = j' := by
  unfold strictCoord at e
  have e2 := (positionEquiv _).symm.injective (Fin.cast_injective _ e)
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e2
  exact e2

/-- Every index of an entry above the diagonal is the index of a position `(i, j)` with
`i < j`. -/
theorem exists_strictCoord (a : Fin (n * (n - 1) / 2)) : ∃ i j h, strictCoord n i j h = a := by
  set x := positionEquiv (fun x : Fin n × Fin n => MatrixShape.skew.IsCoordinate x.1 x.2)
    (Fin.cast (MatrixShape.dim_skew n).symm a) with hx
  have hlt : x.1.1 < x.1.2 := by
    have := x.2
    simpa [MatrixShape.IsCoordinate] using this
  refine ⟨x.1.1, x.1.2, hlt, ?_⟩
  unfold strictCoord
  rw [show (⟨(x.1.1, x.1.2), _⟩ : {y : Fin n × Fin n // MatrixShape.skew.IsCoordinate y.1 y.2}) = x
    from rfl, hx, Equiv.symm_apply_apply]
  exact Fin.ext rfl

/-- Distinct positions on and below the diagonal have distinct indices. -/
theorem lowerCoord_inj {i j i' j' : Fin n} {h : j ≤ i} {h' : j' ≤ i'}
    (e : lowerCoord n i j h = lowerCoord n i' j' h') : i = i' ∧ j = j' := by
  unfold lowerCoord at e
  have e2 := (positionEquiv _).symm.injective (Fin.cast_injective _ e)
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e2
  exact e2

/-- Every index of an entry on or below the diagonal is the index of a position `(i, j)` with
`j ≤ i`. -/
theorem exists_lowerCoord (a : Fin (n * (n + 1) / 2)) : ∃ i j h, lowerCoord n i j h = a := by
  set x := positionEquiv (fun x : Fin n × Fin n => MatrixShape.lower.IsCoordinate x.1 x.2)
    (Fin.cast (MatrixShape.dim_lower n).symm a) with hx
  have hle : x.1.2 ≤ x.1.1 := by
    have := x.2
    simpa [MatrixShape.IsCoordinate] using this
  refine ⟨x.1.1, x.1.2, hle, ?_⟩
  unfold lowerCoord
  rw [show (⟨(x.1.1, x.1.2), _⟩ : {y : Fin n × Fin n // MatrixShape.lower.IsCoordinate y.1 y.2}) = x
    from rfl, hx, Equiv.symm_apply_apply]
  exact Fin.ext rfl

/-- The index of a position on or above the diagonal depends only on the position. -/
theorem upperCoord_congr {i j i' j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≤ j)
    (h' : i' ≤ j') : upperCoord n i j h = upperCoord n i' j' h' := by
  subst hi hj
  rfl

/-- The index of a position above the diagonal depends only on the position. -/
theorem strictCoord_congr {i j i' j' : Fin n} (hi : i = i') (hj : j = j') (h : i < j)
    (h' : i' < j') : strictCoord n i j h = strictCoord n i' j' h' := by
  subst hi hj
  rfl

end Coordinates

section Units

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Two positions on or above the diagonal have the same index exactly when they are equal. -/
theorem upperCoord_eq_iff {i j a b : Fin n} (h : i ≤ j) (h' : a ≤ b) :
    upperCoord n a b h' = upperCoord n i j h ↔ a = i ∧ b = j :=
  ⟨upperCoord_inj, fun ⟨hi, hj⟩ => upperCoord_congr hi hj h' h⟩

/-- Two positions above the diagonal have the same index exactly when they are equal. -/
theorem strictCoord_eq_iff {i j a b : Fin n} (h : i < j) (h' : a < b) :
    strictCoord n a b h' = strictCoord n i j h ↔ a = i ∧ b = j := by
  refine ⟨strictCoord_inj, fun ⟨hi, hj⟩ => strictCoord_congr hi hj h' h⟩

/-- Two positions on or below the diagonal have the same index exactly when they are equal. -/
theorem lowerCoord_eq_iff {i j a b : Fin n} (h : j ≤ i) (h' : b ≤ a) :
    lowerCoord n a b h' = lowerCoord n i j h ↔ a = i ∧ b = j := by
  refine ⟨lowerCoord_inj, fun ⟨hi, hj⟩ => ?_⟩
  subst hi hj
  rfl

/-- The upper triangular matrix with the single coordinate `1` at the position `(i, j)` is the
matrix unit `E_ij`. -/
theorem upperOfCoords_single {i j : Fin n} (h : i ≤ j) :
    upperOfCoords n (Pi.single (upperCoord n i j h) (1 : R)) = Matrix.single i j 1 := by
  ext a b
  simp only [upperOfCoords, Matrix.of_apply, Matrix.single_apply]
  split_ifs with hab h1 h1
  · rw [Pi.single_apply, ite_eq_left ((upperCoord_eq_iff h hab).mpr ⟨h1.1.symm, h1.2.symm⟩)]
  · rw [Pi.single_apply, ite_eq_right fun e => h1 (by
      obtain ⟨e1, e2⟩ := (upperCoord_eq_iff h hab).mp e
      exact ⟨e1.symm, e2.symm⟩)]
  · exact absurd (h1.1 ▸ h1.2 ▸ h) hab
  · rfl

/-- The lower triangular matrix with the single coordinate `1` at the position `(i, j)` is the
matrix unit `E_ij`. -/
theorem lowerOfCoords_single {i j : Fin n} (h : j ≤ i) :
    lowerOfCoords n (Pi.single (lowerCoord n i j h) (1 : R)) = Matrix.single i j 1 := by
  ext a b
  simp only [lowerOfCoords, Matrix.of_apply, Matrix.single_apply]
  split_ifs with hab h1 h1
  · rw [Pi.single_apply, ite_eq_left ((lowerCoord_eq_iff h hab).mpr ⟨h1.1.symm, h1.2.symm⟩)]
  · rw [Pi.single_apply, ite_eq_right fun e => h1 (by
      obtain ⟨e1, e2⟩ := (lowerCoord_eq_iff h hab).mp e
      exact ⟨e1.symm, e2.symm⟩)]
  · exact absurd (h1.1 ▸ h1.2 ▸ h) hab
  · rfl

/-- The symmetric matrix with the single coordinate `1` at a diagonal position `(i, i)` is the
matrix unit `E_ii`. -/
theorem symmetricOfCoords_single_diag (i : Fin n) :
    symmetricOfCoords n (Pi.single (upperCoord n i i le_rfl) (1 : R)) = Matrix.single i i 1 := by
  ext a b
  simp only [symmetricOfCoords, Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
  split_ifs with hab h1 h2 h3 h4 <;> simp_all [upperCoord_eq_iff] <;> omega

/-- The symmetric matrix with the single coordinate `1` at a position `(i, j)`, `i < j`, is
`E_ij + E_ji`. -/
theorem symmetricOfCoords_single {i j : Fin n} (h : i < j) :
    symmetricOfCoords n (Pi.single (upperCoord n i j h.le) (1 : R)) =
      Matrix.single i j 1 + Matrix.single j i 1 := by
  ext a b
  simp only [symmetricOfCoords, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply,
    Pi.single_apply, upperCoord_eq_iff]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The diagonal-plus-skew matrix with the single coordinate `1` at a diagonal position `(i, i)` is
the matrix unit `E_ii`. -/
theorem diagSkewOfCoords_single_diag (i : Fin n) :
    diagSkewOfCoords n (Pi.single (upperCoord n i i le_rfl) (1 : R)) = Matrix.single i i 1 := by
  ext a b
  simp only [diagSkewOfCoords, Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
  split_ifs <;> simp_all [upperCoord_eq_iff] <;> omega

/-- The diagonal-plus-skew matrix with the single coordinate `1` at a position `(i, j)`, `i < j`,
is `E_ij - E_ji`. -/
theorem diagSkewOfCoords_single {i j : Fin n} (h : i < j) :
    diagSkewOfCoords n (Pi.single (upperCoord n i j h.le) (1 : R)) =
      Matrix.single i j 1 - Matrix.single j i 1 := by
  ext a b
  simp only [diagSkewOfCoords, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply,
    Pi.single_apply, upperCoord_eq_iff]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The zero-diagonal skew-symmetric matrix with the single coordinate `1` at a position `(i, j)`,
`i < j`, is `E_ij - E_ji`. -/
theorem skewOfCoords_single {i j : Fin n} (h : i < j) :
    skewOfCoords n (Pi.single (strictCoord n i j h) (1 : R)) =
      Matrix.single i j 1 - Matrix.single j i 1 := by
  ext a b
  simp only [skewOfCoords, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply,
    Pi.single_apply, strictCoord_eq_iff]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Every matrix `E_ij - E_ji` with `i ≠ j` is a zero-diagonal skew-symmetric matrix with
coordinates in the catalogue's order. -/
theorem exists_skewOfCoords_eq {i j : Fin n} (h : i ≠ j) :
    ∃ x : Fin (n * (n - 1) / 2) → R, skewOfCoords n x = Matrix.single i j 1 - Matrix.single j i 1 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨_, skewOfCoords_single hlt⟩
  · refine ⟨-Pi.single (strictCoord n j i hlt) 1, ?_⟩
    have e : skewOfCoords n (-Pi.single (strictCoord n j i hlt) (1 : R)) =
        -skewOfCoords n (Pi.single (strictCoord n j i hlt) 1) := by
      ext u v
      simp only [skewOfCoords, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
      split_ifs <;> simp
    rw [e, skewOfCoords_single hlt, neg_sub]

/-- Every matrix `E_ij - E_ji` with `i ≠ j` is a diagonal-plus-skew matrix with coordinates in the
catalogue's order. -/
theorem exists_diagSkewOfCoords_eq {i j : Fin n} (h : i ≠ j) :
    ∃ x : Fin (n * (n + 1) / 2) → R,
      diagSkewOfCoords n x = Matrix.single i j 1 - Matrix.single j i 1 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨_, diagSkewOfCoords_single hlt⟩
  · refine ⟨-Pi.single (upperCoord n j i hlt.le) 1, ?_⟩
    have e : diagSkewOfCoords n (-Pi.single (upperCoord n j i hlt.le) (1 : R)) =
        -diagSkewOfCoords n (Pi.single (upperCoord n j i hlt.le) 1) := by
      ext u v
      simp only [diagSkewOfCoords, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
      split_ifs <;> simp
    rw [e, diagSkewOfCoords_single hlt, neg_sub]

/-- Every matrix `E_ij + E_ji` with `i ≠ j` is a symmetric matrix with coordinates in the
catalogue's order. -/
theorem exists_symmetricOfCoords_eq {i j : Fin n} (h : i ≠ j) :
    ∃ x : Fin (n * (n + 1) / 2) → R,
      symmetricOfCoords n x = Matrix.single i j 1 + Matrix.single j i 1 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨_, symmetricOfCoords_single hlt⟩
  · exact ⟨_, (symmetricOfCoords_single hlt).trans (add_comm _ _)⟩

/-- The dense matrix with the single coordinate `1` at the position `(i, j)` is the matrix unit
`E_ij`. -/
theorem denseOfCoords_single {r c : ℕ} (i : Fin r) (j : Fin c) :
    denseOfCoords r c (Pi.single (finProdFinEquiv (i, j)) (1 : R)) = Matrix.single i j 1 := by
  ext a b
  simp only [denseOfCoords, Matrix.of_apply, Matrix.single_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The entries in row-major order of a matrix unit `c E_ik` form the coordinate vector
`c e_{(i,k)}`. -/
theorem vecOfMatrix_single {r c : ℕ} (i : Fin r) (k : Fin c) (x : R) :
    vecOfMatrix (Matrix.single i k x) = Pi.single (finProdFinEquiv (i, k)) x := by
  funext o
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective o
  simp only [vecOfMatrix, Equiv.symm_apply_apply, Matrix.single_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

end Units

section Values

variable {F : Type*} [Field F] {m n k p : ℕ}

/-- A lower bound for products of matrices given by coordinates. Let `f : F^m → F^n → F^(r c)` be
a bilinear map with `f x y = vecOfMatrix (A x * B y)` for functions `A` and `B` to `r × q` and
`q × c` matrices, and let `K` be a set of positions `(i, k)` such that each matrix unit `E_ik` with
`(i, k) ∈ K` is a product `A x * B y`. Then the rank of `f` is at least the size of `K`. -/
theorem card_le_bilinearRank_of_matrix_units {r q c : ℕ}
    (f : (Fin m → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin (r * c) → F))
    (A : (Fin m → F) → Matrix (Fin r) (Fin q) F) (B : (Fin n → F) → Matrix (Fin q) (Fin c) F)
    (hf : ∀ x y, f x y = vecOfMatrix (A x * B y)) (K : Finset (Fin r × Fin c))
    (hK : ∀ ik ∈ K, ∃ x y, A x * B y = Matrix.single ik.1 ik.2 1) :
    K.card ≤ bilinearRank f := by
  classical
  have h := card_le_bilinearRank_of_basis_values (Pi.basisFun F (Fin (r * c))) f
    (K.image finProdFinEquiv) fun o ho => by
      obtain ⟨ik, hik, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨x, y, hxy⟩ := hK ik hik
      exact ⟨x, y, by rw [hf, hxy, vecOfMatrix_single, Pi.basisFun_apply]⟩
  rwa [Finset.card_image_of_injective _ finProdFinEquiv.injective] at h

end Values

section Schoolbook

variable {R : Type*} [CommRing R] [StrongRankCondition R]

/-- The schoolbook bound for structured matrix products. The product of an `n × m` matrix of shape
`s` and an `m × p` matrix of shape `t`, as a bilinear map of their coordinates, has tensor rank at
most `n m p`: each entry `(XY)_ik = ∑ j, X_ij Y_jk` of the product is a sum of `m` products of an
entry of `X`, a linear form in the coordinates of the first factor, and an entry of `Y`. -/
theorem bilinearRank_shapeProduct_le (s t : MatrixShape) (n m p : ℕ) {d₁ d₂ : ℕ}
    (h₁ : s.dim n m = d₁) (h₂ : t.dim m p = d₂) :
    bilinearRank (shapeProduct R s t n m p h₁ h₂) ≤ n * m * p := by
  classical
  let A : Fin n × Fin m → (Fin d₁ → R) →ₗ[R] R := fun ij =>
    { toFun := fun x => shapeMatrix s n m (x ∘ Fin.cast h₁) ij.1 ij.2
      map_add' := fun x y => by
        simp only [shapeMatrix, Matrix.of_apply, Function.comp_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [shapeMatrix, Matrix.of_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by ring }
  let B : Fin m × Fin p → (Fin d₂ → R) →ₗ[R] R := fun jk =>
    { toFun := fun y => shapeMatrix t m p (y ∘ Fin.cast h₂) jk.1 jk.2
      map_add' := fun x y => by
        simp only [shapeMatrix, Matrix.of_apply, Function.comp_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [shapeMatrix, Matrix.of_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by ring }
  have h := bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Fin n × Fin m × Fin p))
    (f := shapeProduct R s t n m p h₁ h₂) (fun ijk => A (ijk.1, ijk.2.1))
    (fun ijk => B (ijk.2.1, ijk.2.2))
    (fun ijk => (Pi.single (finProdFinEquiv (ijk.1, ijk.2.2)) 1 : Fin (n * p) → R))
    fun x y => by
      rw [shapeProduct_apply]
      funext o
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective o
      simp only [vecOfMatrix, Equiv.symm_apply_apply, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [A, B]
        · intro k' _ hk'
          simp [Ne.symm hk']
        · simp
      · intro i' _ hi'
        simp [Ne.symm hi']
      · simp
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc] using h

end Schoolbook

end OpenTanuki.Phase1
