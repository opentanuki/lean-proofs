import Catalogue.JordanAlgebrasSymmetricMatrices
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the Jordan algebras `Sym_n(F)^+` of symmetric matrices that the record O000228
asserts, over every field `F` in which `2` is invertible.

The map `f(x) := ∑ a, x_a E_a` into the `n × n` matrices, for the basis `E_11, …, E_nn` and
`E_ij + E_ji` (`i < j`), is injective and carries the product to the symmetrized product,
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2` (`embed_mul`), because the basis is dual to the
coordinates and every symmetric matrix is the combination of the basis with its coordinates.

* `Sym_n(F)^+` is a Jordan algebra (`isJordan`), since the symmetrized product of an associative
  algebra satisfies the Jordan identity, and in particular it is commutative (`isCommutative`).
* `Sym_n(F)^+` is unital (`isUnital`), with the identity matrix as identity.
* `Sym_n(F)^+` is not associative for `n ≥ 2` (`not_isAssociative`): for `a := E_11` and
  `s := E_12 + E_21`, `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4`. -/

namespace Catalogue.JordanAlgebrasSymmetricMatrices

open OpenTanuki Properties JordanAlgebras

variable (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]

/-- The dimension `n(n + 1)/2` is `n` plus the number of pairs `i < j`. -/
theorem dim_eq : n * (n + 1) / 2 = n + 1 * (upperPairs n).length := by
  have h := length_upperPairs n
  rcases n with _ | m
  · simp [upperPairs]
  · rw [one_mul, Nat.div_eq_iff_eq_mul_left two_pos ⟨m + 1 + (upperPairs (m + 1)).length, by
      simp only [Nat.add_sub_cancel] at h; nlinarith⟩]
    simp only [Nat.add_sub_cancel] at h
    nlinarith

/-- The map `f(x) := ∑ a, x_a E_a` into the matrices is injective and
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2`. -/
theorem embed_mul :
    Function.Injective (embed (T := tensor n F) fun a => basisMatrix n F a) ∧
      ∀ x y : JordanAlgebrasSymmetricMatrices n F,
        embed (fun a => basisMatrix n F a) (x * y) = ⅟(2 : F) •
          (embed (fun a => basisMatrix n F a) x * embed (fun a => basisMatrix n F a) y +
            embed (fun a => basisMatrix n F a) y * embed (fun a => basisMatrix n F a) x) :=
  hermitian_embed n 1 (dim_eq n) (fun _ => (1 : F)) id (fun _ r => r) ⅟2 (fun _ _ _ => rfl)
    one_pos rfl (fun s t hs ht => by simp; omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun z => by simp) (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun z w => mul_comm z w)
    (fun _ => rfl) rfl (fun z => ⟨z + z, by simp⟩)

/-- For every `n` and every field `F` in which `2` is invertible, `Sym_n(F)^+` is a Jordan
algebra. -/
theorem isJordan : IsJordan (JordanAlgebrasSymmetricMatrices n F) :=
  Nonassoc.isJordan_of_symmetrized _ _ (embed_mul n F).1 (embed_mul n F).2

/-- For every `n` and every field `F` in which `2` is invertible, `Sym_n(F)^+` is commutative. -/
theorem isCommutative : IsCommutative (JordanAlgebrasSymmetricMatrices n F) :=
  isCommutative_iff.2 (isJordan n F).1

/-- For every `n` and every field `F` in which `2` is invertible, `Sym_n(F)^+` is unital, with the
identity matrix as identity. -/
theorem isUnital : Properties.IsUnital (JordanAlgebrasSymmetricMatrices n F) :=
  isUnital_of_embed _ _ (embed_mul n F).1 (embed_mul n F).2 (mul_invOf_self 2) _
    (embed_hermitian_one n 1 (dim_eq n) (fun _ => (1 : F)) id rfl)

/-- For every `n ≥ 2` and every field `F` in which `2` is invertible, `Sym_n(F)^+` is not
associative: `(a ∘ a) ∘ s = s/2` while `a ∘ (a ∘ s) = s/4` for `a := E_11` and
`s := E_12 + E_21`. -/
theorem not_isAssociative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬IsAssociative (JordanAlgebrasSymmetricMatrices n F) := by
  obtain ⟨a, s, ha, hs⟩ := hermitianBasisMatrix_witness n 1 (dim_eq n) (fun _ => (1 : F)) id rfl
    rfl hn one_pos
  obtain ⟨hP, hS, hS0⟩ := single_witness (D := F) hn
  refine not_isAssociative_of_embed _ _ (embed_mul n F).2 (mul_invOf_self 2) (StructAlg.basis a)
    (StructAlg.basis s) ?_ ?_ ?_
  · rw [embed_basis]; exact (congrArg (fun M => M * M) ha).trans (hP.trans ha.symm)
  · rw [embed_basis, embed_basis]; show basisMatrix n F a * _ + _ * basisMatrix n F a = _
    simp only [basisMatrix] at ha hs ⊢
    rw [ha, hs]; exact hS
  · rw [embed_basis]; show basisMatrix n F s ≠ 0
    simp only [basisMatrix]; rw [hs]; exact hS0

end Catalogue.JordanAlgebrasSymmetricMatrices
