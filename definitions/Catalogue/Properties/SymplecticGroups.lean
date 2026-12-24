import Catalogue.SymplecticGroups
import Catalogue.Properties.Support.LieGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the symplectic groups `Sp_{2n}` that the record O000863 asserts. The group
`Sp_{2n}` over a commutative ring `R` is the affine matrix group `SymplecticGroups n R` of degree
`n + n` whose points over a commutative `R`-algebra `S` are the `2n × 2n` matrices `A` over `S` with
`Aᵀ J A = J`, for the matrix `J = [[0, -1], [1, 0]]` in blocks of size `n`.

* `Sp_{2n}` is not abelian for `n ≥ 1` over a nonzero commutative ring (`not_isAbelianAlgGroup`):
  the symplectic transvections `I + E_{1, n+1}` and `I + E_{n+1, 1}`, which act by `I + E₁₂` and
  `I + E₂₁` on the first and the `(n+1)`-st coordinates, do not commute.
* `Sp_{2n}` over a field is reductive (`isReductiveAlgGroup`): over an algebraically closed field
  the symplectic transvections act irreducibly on column vectors, so by Kolchin's theorem every
  unipotent normal subgroup is trivial.

The record's claim that `Sp_{2n}` is connected over a field is not proved here. -/

namespace Catalogue.SymplecticGroups

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.GroupTheory.Coordinates Catalogue.Properties
  Matrix

universe u

variable {R : Type u} [CommRing R]

/-- The reindexing of block matrices to matrices of degree `n + n` commutes with transposition. -/
theorem transpose_reindexRingEquiv {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (reindexRingEquiv R finSumFinEquiv M)ᵀ = reindexRingEquiv R finSumFinEquiv Mᵀ :=
  rfl

/-- The invertible matrix of degree `n + n` of a block matrix `M` with inverse `N`. -/
noncomputable def blockUnit {n : ℕ} (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (h1 : M * N = 1) (h2 : N * M = 1) : GL (Fin (n + n)) R :=
  ⟨reindexRingEquiv R finSumFinEquiv M, reindexRingEquiv R finSumFinEquiv N,
    by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩

/-- Let `M` be an invertible block matrix with `Mᵀ J M = J`. Then the matrix of degree `n + n` of
`M` is a point of `Sp_{2n}` over `R`. -/
theorem blockUnit_mem {n : ℕ} (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (h1 : M * N = 1) (h2 : N * M = 1) (hM : Mᵀ * Matrix.J (Fin n) R * M = Matrix.J (Fin n) R) :
    blockUnit M N h1 h2 ∈ (SymplecticGroups.{u, u} n R).points R := by
  rw [MatrixAlgGroup.mem_points_formIsometry, MatrixAlgGroup.map_symplecticForm, symplecticForm]
  change (reindexRingEquiv R finSumFinEquiv M)ᵀ * reindexRingEquiv R finSumFinEquiv _ *
    reindexRingEquiv R finSumFinEquiv M = _
  rw [transpose_reindexRingEquiv, ← map_mul, ← map_mul, hM]

/-- Let `n ≥ 1`, and let `R` be a nonzero commutative ring. Then the symplectic group `Sp_{2n}`
over `R` is not abelian: the symplectic transvections `I + E_{1, n+1}` and `I + E_{n+1, 1}` are
points over `R` that do not commute, since the entries in row `1` and column `1` of their products
are `2` and `1`. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 1 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SymplecticGroups.{u, u} n R) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set E : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.single 0 0 1 with hE
  have hEt : Eᵀ = E := by rw [hE, Matrix.transpose_single]
  let I : Matrix (Fin (m + 1)) (Fin (m + 1)) R := 1
  have u1 : fromBlocks I E 0 I * fromBlocks I (-E) 0 I = (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) _ R) := by
    simp [I, fromBlocks_multiply, ← fromBlocks_one]
  have u2 : fromBlocks I (-E) 0 I * fromBlocks I E 0 I = (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) _ R) := by
    simp [I, fromBlocks_multiply, ← fromBlocks_one]
  have v1 : fromBlocks I 0 E I * fromBlocks I 0 (-E) I = (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) _ R) := by
    simp [I, fromBlocks_multiply, ← fromBlocks_one]
  have v2 : fromBlocks I 0 (-E) I * fromBlocks I 0 E I = (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) _ R) := by
    simp [I, fromBlocks_multiply, ← fromBlocks_one]
  refine not_isAbelianAlgGroup_of_mem (S := R) (blockUnit_mem _ _ u1 u2 ?_) (blockUnit_mem _ _ v1 v2 ?_)
    fun h => ?_
  · simp [I, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, hEt]
  · simp [I, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, hEt]
  · have h1 := congrArg (fun g : GL (Fin ((m + 1) + (m + 1))) R =>
      (g : Matrix (Fin ((m + 1) + (m + 1))) (Fin ((m + 1) + (m + 1))) R)) h
    simp only [Units.val_mul, blockUnit] at h1
    rw [← map_mul, ← map_mul] at h1
    have h2 := congrFun (congrFun ((reindexRingEquiv R finSumFinEquiv).injective h1)
      (Sum.inl 0)) (Sum.inl 0)
    simp [I, fromBlocks_multiply, hE] at h2

/-- Let `n ≥ 0` and let `F` be a field. Then the symplectic group `Sp_{2n}` over `F` is reductive:
over every algebraically closed field `K` containing `F` the symplectic transvections
`x ↦ x + (uᵀ J x) u` leave no subspace of `K²ⁿ` invariant other than `0` and `K²ⁿ`, so by Kolchin's
theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsReductiveAlgGroup (SymplecticGroups.{u, u} n F) := by
  refine isReductiveAlgGroup_of_irreducible _ fun K _ _ _ W hW => ?_
  obtain ⟨A, hA⟩ := symplecticForm_eq_sub_transpose (K := K) n
  refine eq_bot_or_eq_top_of_sympTransvections A (hA ▸ MatrixAlgGroup.isUnit_det_symplecticForm n)
    W fun u v hv => ?_
  obtain ⟨h1, h2, h3⟩ := sympTransvection_spec A u
  let T : GL (Fin (n + n)) K := ⟨sympTransvection (A - Aᵀ) u, _, h2, h3⟩
  have hT : T ∈ (SymplecticGroups.{u, u} n F).points K := by
    rw [MatrixAlgGroup.mem_points_formIsometry, MatrixAlgGroup.map_symplecticForm, hA]
    exact h1
  exact hW T hT v hv

end Catalogue.SymplecticGroups
