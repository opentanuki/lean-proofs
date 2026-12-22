import OpenTanuki.Tensor.Flattening

/-! Coordinate permutations and linear restrictions of Kronecker products. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R] {m n k m' n' k' m'' n'' k'' r : ℕ}

theorem tensorRank_reindex_eq (T : Tensor m n k R) (e : Fin m' ≃ Fin m) (f : Fin n' ≃ Fin n)
    (g : Fin k' ≃ Fin k) : tensorRank (T.reindex e f g) = tensorRank T := by
  refine le_antisymm (tensorRank_reindex_le _ _ _ _) ?_
  have h := tensorRank_reindex_le (T.reindex e f g) e.symm f.symm g.symm
  have he : (T.reindex e f g).reindex e.symm f.symm g.symm = T := by
    funext i j o
    simp [Tensor.reindex]
  rwa [he] at h

namespace Tensor

omit [CommRing R] in
@[simp] theorem reindex_id (T : Tensor m n k R) : T.reindex id id id = T := rfl

/-- The reassociation of three finite Kronecker indices. -/
def kronAssocIndex (a b c : ℕ) : Fin (a * (b * c)) ≃ Fin ((a * b) * c) :=
  finProdFinEquiv.symm.trans <|
    ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv.symm).trans <|
      (Equiv.prodAssoc (Fin a) (Fin b) (Fin c)).symm.trans <|
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin c))).trans finProdFinEquiv

/-- The shuffle from the order `(a,c,b,d)` to `(a,b,c,d)`. -/
def kronShuffleIndex (a b c d : ℕ) : Fin ((a * c) * (b * d)) ≃ Fin ((a * b) * (c * d)) :=
  finProdFinEquiv.symm.trans <| (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans <|
    (Equiv.prodProdProdComm (Fin a) (Fin c) (Fin b) (Fin d)).trans <|
      (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem kron_assoc_reindex (T : Tensor m n k R) (U : Tensor m' n' k' R) (V : Tensor m'' n'' k'' R) :
    ((T.kron U).kron V).reindex (kronAssocIndex m m' m'') (kronAssocIndex n n' n'')
      (kronAssocIndex k k' k'') = T.kron (U.kron V) := by
  funext i j o
  simp [reindex, kronAssocIndex, kron, mul_assoc]

theorem kron_shuffle_reindex {a b c d e f : ℕ} (T₁ : Tensor m n k R) (U₁ : Tensor m' n' k' R)
    (T₂ : Tensor a b c R) (U₂ : Tensor d e f R) :
    ((T₁.kron U₁).kron (T₂.kron U₂)).reindex (kronShuffleIndex m m' a d)
      (kronShuffleIndex n n' b e) (kronShuffleIndex k k' c f) = (T₁.kron T₂).kron (U₁.kron U₂) := by
  funext i j o
  simp [reindex, kronShuffleIndex, kron, mul_mul_mul_comm]

/-- Apply separate coordinate maps to the two factors of a Kronecker index. -/
def kronMapIndex {a b c d : ℕ} (f : Fin a → Fin b) (g : Fin c → Fin d) :
    Fin (a * c) → Fin (b * d) :=
  fun i => finProdFinEquiv (f (finProdFinEquiv.symm i).1, g (finProdFinEquiv.symm i).2)

@[simp] theorem kronMapIndex_id (a c : ℕ) :
    kronMapIndex (id : Fin a → Fin a) (id : Fin c → Fin c) = id := by
  funext i
  exact finProdFinEquiv.apply_symm_apply i

theorem kron_reindex {a b c d e f : ℕ} (T : Tensor m n k R) (U : Tensor m' n' k' R)
    (x : Fin a → Fin m) (y : Fin b → Fin n) (z : Fin c → Fin k)
    (x' : Fin d → Fin m') (y' : Fin e → Fin n') (z' : Fin f → Fin k') :
    (T.reindex x y z).kron (U.reindex x' y' z') =
      (T.kron U).reindex (kronMapIndex x x') (kronMapIndex y y') (kronMapIndex z z') := by
  funext i j o
  simp [kron, reindex, kronMapIndex]

@[simp] theorem kron_unit (a b : ℕ) : (unit a : Tensor a a a R).kron (unit b) = unit (a * b) := by
  funext i j o
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨o₁, o₂⟩, rfl⟩ := finProdFinEquiv.surjective o
  simp only [kron_apply, unit, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have he : (i₁ = j₁ ∧ i₂ = j₂) ∧ (j₁ = o₁ ∧ j₂ = o₂) ↔
      (i₁ = j₁ ∧ j₁ = o₁) ∧ (i₂ = j₂ ∧ j₂ = o₂) := by simp [and_assoc, and_left_comm]
  rw [if_congr he rfl rfl]
  split <;> split <;> simp_all

@[simp] theorem cycle_kron (T : Tensor m n k R) (U : Tensor m' n' k' R) :
    (T.kron U).cycle = T.cycle.kron U.cycle := rfl

@[simp] theorem cycle_unit (B : ℕ) : (unit B : Tensor B B B R).cycle = unit B := by
  funext i j o
  simp only [cycle, unit]
  by_cases hij : i = j <;> by_cases hjo : j = o <;> simp_all [eq_comm]

end Tensor

/-- Dimension padding of diagonal tensors is a coordinate selection. -/
theorem unit_reindex_castLE {a b : ℕ} (h : a ≤ b) :
    (Tensor.unit b : Tensor b b b R).reindex (Fin.castLE h) (Fin.castLE h) (Fin.castLE h) =
      Tensor.unit a := by
  funext i j o
  simp [Tensor.reindex, Tensor.unit]

private def liftMatrix {a b : ℕ} (P : Matrix (Fin a) (Fin b) R) (c : ℕ) :
    Matrix (Fin (a * c)) (Fin (b * c)) R :=
  fun i j => if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    then P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

private theorem Tensor.kron_transform_left (T : Tensor m n k R) (U : Tensor m' n' k' R)
    (P : Matrix (Fin m'') (Fin m) R) (Q : Matrix (Fin n'') (Fin n) R)
    (S : Matrix (Fin k'') (Fin k) R) :
    (T.transform P Q S).kron U = (T.kron U).transform (liftMatrix P m') (liftMatrix Q n')
      (liftMatrix S k') := by
  funext i j o
  simp only [kron, transform_apply]
  conv_rhs =>
    rw [← Equiv.sum_comp finProdFinEquiv]
    enter [2, a, 2]
    rw [← Equiv.sum_comp finProdFinEquiv]
    enter [2, b, 2]
    rw [← Equiv.sum_comp finProdFinEquiv]
  simp [Fintype.sum_prod_type, liftMatrix, ite_mul, Finset.sum_mul, mul_assoc]

/-- Restrictions on the left factor give restrictions on the whole Kronecker product. -/
theorem IsRestriction.kron_left {T : Tensor m n k R} {V : Tensor m'' n'' k'' R}
    (h : IsRestriction V T) (U : Tensor m' n' k' R) : IsRestriction (V.kron U) (T.kron U) := by
  obtain ⟨P, Q, S, rfl⟩ := h
  exact ⟨_, _, _, T.kron_transform_left U P Q S⟩

theorem Decomposition.isRestriction_unit {T : Tensor m n k R} (d : Decomposition T r) :
    IsRestriction T (Tensor.unit r) := by
  refine ⟨fun i t => d.a t i, fun j t => d.b t j, fun o t => d.c t o, ?_⟩
  funext i j o
  change T i j o = ∑ a : Fin r, d.a a i * ∑ b : Fin r, d.b b j *
    ∑ c : Fin r, d.c c o * (if a = b ∧ b = c then 1 else 0)
  simp [ite_and, mul_ite, d.coefficients, mul_assoc]

theorem tensorRank_unit {F : Type*} [Field F] (N : ℕ) :
    tensorRank (Tensor.unit N : Tensor N N N F) = N := by
  apply le_antisymm (tensorRank_unit_le N)
  refine (show N ≤ (Tensor.unit N : Tensor N N N F).flatFirst.rank from ?_).trans (rank_flatFirst_le _)
  apply le_rank_of_det_submatrix_ne_zero _ id (fun i => (i, i))
  have he : ((Tensor.unit N : Tensor N N N F).flatFirst.submatrix id fun i => (i, i)) = 1 := by
    ext i j
    simp [Tensor.flatFirst, Tensor.unit, Matrix.one_apply]
  simp [he]

end OpenTanuki
