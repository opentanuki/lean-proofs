import Catalogue.Properties.AffineGroupsOfTheLine
import OpenTanuki.RepresentationTheory.AffineLineCharacters

/-! The complex characters of the affine groups `AGL_1(q)` of record O000715, the groups of the
matrices `[[α, β], [0, 1]]` over a finite field `K` with `q` elements. The entries `α ∈ K^×` and
`β ∈ K` are coordinates of an affine group of the line (`coords`): the product of `[[α, β], [0, 1]]`
and `[[α', β'], [0, 1]]` is `[[αα', αβ' + β], [0, 1]]`. Hence `AGL_1(q)` has `q` conjugacy classes,
`q - 1` linear characters, and one character of degree `q - 1` (`AffineLine.characterData`). -/

namespace Catalogue.AffineGroupsOfTheLine

open OpenTanuki.RepresentationTheory OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
  Catalogue.Properties.GroupFamiliesAffine
open scoped Matrix

variable {K : Type} [Field K]

/-- The entry `α` of an element `[[α, β], [0, 1]]` of the affine group of `GL_1(K)`. -/
def alpha (g : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) : K :=
  g.1.val (Fin.castSucc 0) (Fin.castSucc 0)

/-- The entry `β` of an element `[[α, β], [0, 1]]` of the affine group of `GL_1(K)`. -/
def beta (g : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) : K :=
  g.1.val (Fin.castSucc 0) (Fin.last 1)

/-- Every element of the affine group of `GL_1(K)` is the matrix `[[α, β], [0, 1]]`. -/
theorem val_eq (g : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) :
    g.1.val = affineMatrix (Matrix.scalar (Fin 1) (alpha g)) (fun _ => beta g) := by
  obtain ⟨h, -, v, hv⟩ := g.2
  rw [hv, alpha, beta, hv, affineMatrix_castSucc_castSucc, affineMatrix_castSucc_last]
  congr 1
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
  · funext i
    rw [Subsingleton.elim i 0]

/-- The entries of a product: `[[α, β], [0, 1]] [[α', β'], [0, 1]] = [[αα', αβ' + β], [0, 1]]`. -/
theorem alpha_beta_mul (g h : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) :
    alpha (g * h) = alpha g * alpha h ∧ beta (g * h) = alpha g * beta h + beta g := by
  have hgh : (g * h).1.val = g.1.val * h.1.val := rfl
  have hm : (g * h).1.val = affineMatrix (Matrix.scalar (Fin 1) (alpha g) *
      Matrix.scalar (Fin 1) (alpha h)) (Matrix.scalar (Fin 1) (alpha g) *ᵥ (fun _ => beta h) +
        fun _ => beta g) := by
    rw [hgh, val_eq g, val_eq h, affineMatrix_mul]
  constructor
  · change (g * h).1.val _ _ = _
    rw [hm, affineMatrix_castSucc_castSucc]
    simp [Matrix.scalar_apply]
  · change (g * h).1.val _ _ = _
    rw [hm, affineMatrix_castSucc_last]
    simp [Matrix.scalar_apply]

/-- The entry `α` is not zero. -/
theorem alpha_ne_zero (g : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) : alpha g ≠ 0 := by
  have h1 := (alpha_beta_mul g g⁻¹).1
  rw [mul_inv_cancel] at h1
  have h0 : alpha (1 : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) = 1 := by
    simp [alpha]
  rw [h0] at h1
  exact left_ne_zero_of_mul_eq_one h1.symm

/-- The element `[[u, b], [0, 1]]` for `u ∈ K^×` and `b ∈ K`. -/
def ofCoords (p : Kˣ × K) : affineSubgroup (⊤ : Subgroup (GL (Fin 1) K)) :=
  trans ⊤ (fun _ => p.2) * dil ⊤ (scalarGL p.1) (Subgroup.mem_top _)

theorem ofCoords_val (p : Kˣ × K) :
    (ofCoords p).1.val = affineMatrix (Matrix.scalar (Fin 1) (p.1 : K)) (fun _ => p.2) := by
  change (trans ⊤ (fun _ => p.2)).1.val * (dil ⊤ (scalarGL p.1) (Subgroup.mem_top _)).1.val = _
  rw [trans_val, dil_val, affineMatrix_mul, Matrix.one_mul, Matrix.one_mulVec, zero_add]
  rfl

/-- The coordinates `(α, β)` of the affine group of `GL_1(K)`. -/
noncomputable def coords : AffineLine.Coords (affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) K where
  equiv :=
    { toFun := fun g => (Units.mk0 (alpha g) (alpha_ne_zero g), beta g)
      invFun := ofCoords
      left_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        rw [ofCoords_val, val_eq g]
        rfl
      right_inv := fun p => by
        refine Prod.ext (Units.ext ?_) ?_
        · change (ofCoords p).1.val _ _ = _
          rw [ofCoords_val, affineMatrix_castSucc_castSucc, Matrix.scalar_apply,
            Matrix.diagonal_apply_eq]
        · change (ofCoords p).1.val _ _ = _
          rw [ofCoords_val, affineMatrix_castSucc_last] }
  map_one := by
    refine Prod.ext (Units.ext ?_) ?_
    · change alpha 1 = 1
      simp [alpha]
    · change beta 1 = 0
      simp [beta]
  map_mul g h := by
    obtain ⟨ha, hb⟩ := alpha_beta_mul g h
    refine Prod.ext (Units.ext ?_) ?_
    · exact ha
    · exact hb

/-- Let `K` be a finite field with `q` elements. Then the affine group `AGL_1(q)` of order
`q(q - 1)` has `q` conjugacy classes, and its irreducible complex characters are `q - 1` of degree
`1` and one of degree `q - 1`. -/
theorem characterData [Fintype K] [DecidableEq K] :
    CharacterData (AffineGroupsOfTheLine K) (Fintype.card K)
      (Multiset.replicate (Fintype.card K - 1) 1 + Multiset.replicate 1 (Fintype.card K - 1)) := by
  classical
  have : Fintype (affineSubgroup (⊤ : Subgroup (GL (Fin 1) K))) :=
    Fintype.ofEquiv _ (coords (K := K)).equiv.symm
  exact (AffineLine.characterData coords).congr (equivAffineSubgroup K).symm

end Catalogue.AffineGroupsOfTheLine
