import Catalogue.JordanAlgebrasFullMatrices
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the special Jordan algebras `M_n(F)^+` that the record O000229 asserts, over
every field `F` in which `2` is invertible.

The map `f(x) := ∑ a, x_a E_a` into the `n × n` matrices, for the basis of matrix units `E_ij`, is
the identification of coordinate vectors with matrices; it is injective and carries the product to
the symmetrized product, `f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2` (`embed_mul`).

* `M_n(F)^+` is a Jordan algebra (`isJordan`), since the symmetrized product of an associative
  algebra satisfies the Jordan identity, and in particular it is commutative (`isCommutative`).
* `M_n(F)^+` is unital (`isUnital`), with the identity matrix as identity.
* `M_n(F)^+` is not associative for `n ≥ 2` (`not_isAssociative`): for `a := E_11` and
  `s := E_12`, `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4`. -/

namespace Catalogue.JordanAlgebrasFullMatrices

open OpenTanuki Properties JordanAlgebras

variable (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]

/-- The coordinate with index `c`, the entry at `finProdFinEquiv.symm c`, as a linear form. -/
def coordₗ (c : Fin (n * n)) : Matrix (Fin n) (Fin n) F →ₗ[F] F where
  toFun := coord n F c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Invertible (2 : F)] in
/-- The linear form `coordₗ n F c` is the coordinate `coord n F c`. -/
theorem coordₗ_apply (c : Fin (n * n)) (M : Matrix (Fin n) (Fin n) F) :
    coordₗ n F c M = coord n F c M := rfl

/-- The map `f(x) := ∑ a, x_a E_a` into the matrices is injective and
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2`. -/
theorem embed_mul :
    Function.Injective (embed (T := tensor n F) fun a => basisMatrix n F a) ∧
      ∀ x y : JordanAlgebrasFullMatrices n F,
        embed (fun a => basisMatrix n F a) (x * y) = ⅟(2 : F) •
          (embed (fun a => basisMatrix n F a) x * embed (fun a => basisMatrix n F a) y +
            embed (fun a => basisMatrix n F a) y * embed (fun a => basisMatrix n F a) x) := by
  have hdual : ∀ a c, coordₗ n F c (basisMatrix n F a) = if a = c then 1 else 0 := fun a c => by
    show coord n F c (basisMatrix n F a) = _
    simp only [coord, basisMatrix, Matrix.single_apply]
    congr 1
    apply propext
    rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta, finProdFinEquiv.symm.injective.eq_iff]
  have hrec : ∀ M : Matrix (Fin n) (Fin n) F, ∑ c, coordₗ n F c M • basisMatrix n F c = M := by
    intro M
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [coordₗ_apply]
    simp [coord, basisMatrix, Matrix.smul_single]
  exact ⟨embed_injective _ (coordₗ n F) hdual,
    JordanAlgebras.embed_mul _ (coordₗ n F) ⅟2 (fun _ _ _ => rfl) fun a b => hrec _⟩

/-- For every `n` and every field `F` in which `2` is invertible, `M_n(F)^+` is a Jordan
algebra. -/
theorem isJordan : IsJordan (JordanAlgebrasFullMatrices n F) :=
  Nonassoc.isJordan_of_symmetrized _ _ (embed_mul n F).1 (embed_mul n F).2

/-- For every `n` and every field `F` in which `2` is invertible, `M_n(F)^+` is commutative. -/
theorem isCommutative : IsCommutative (JordanAlgebrasFullMatrices n F) :=
  isCommutative_iff.2 (isJordan n F).1

/-- For every `n` and every field `F` in which `2` is invertible, `M_n(F)^+` is unital, with the
identity matrix as identity. -/
theorem isUnital : Properties.IsUnital (JordanAlgebrasFullMatrices n F) := by
  refine isUnital_of_embed _ _ (embed_mul n F).1 (embed_mul n F).2 (mul_invOf_self 2)
    (StructAlg.equivFun.symm fun a =>
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm a).2 then 1 else 0) ?_
  unfold embed
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [StructAlg.equivFun_symm_apply, Equiv.symm_apply_apply, basisMatrix, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Matrix.sum_single_one

/-- For every `n ≥ 2` and every field `F` in which `2` is invertible, `M_n(F)^+` is not
associative: `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4` for `a := E_11` and `s := E_12`. -/
theorem not_isAssociative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬IsAssociative (JordanAlgebrasFullMatrices n F) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
  have hP : basisMatrix n F (finProdFinEquiv (i0, i0)) = Matrix.single i0 i0 1 := by
    simp [basisMatrix]
  have hS : basisMatrix n F (finProdFinEquiv (i0, i1)) = Matrix.single i0 i1 1 := by
    simp [basisMatrix]
  refine not_isAssociative_of_embed _ _ (embed_mul n F).2 (mul_invOf_self 2)
    (StructAlg.basis (finProdFinEquiv (i0, i0))) (StructAlg.basis (finProdFinEquiv (i0, i1)))
    ?_ ?_ ?_
  · rw [embed_basis, hP, Matrix.single_mul_single_same, one_mul]
  · rw [embed_basis, embed_basis, hP, hS, Matrix.single_mul_single_same, one_mul,
      Matrix.single_mul_single_of_ne 1 _ _ _ h01.symm 1, add_zero]
  · rw [embed_basis, hS]
    intro h
    have := congrFun (congrFun h i0) i1
    simp at this

end Catalogue.JordanAlgebrasFullMatrices
