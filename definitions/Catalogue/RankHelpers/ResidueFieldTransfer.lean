import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Lower bounds on the multiplication rank of a unital algebra over a commutative ring that need
not be a field, such as the integers or the integers modulo `n`.

Let `A` be an algebra over a commutative ring `R` with a finite basis `b` of size `d` and an
element `e` with `e x = x` for every `x`. A ring homomorphism `φ : R → F` to a field carries a
decomposition of the structure tensor of `A` to one of its image, so the rank over `R` is at least
the rank of the image tensor over `F`. The image tensor is the structure tensor of an algebra over
`F` of dimension `d`, and the image of the coordinates of `e` is a left unit of it, so its rank is
at least `d`. Every nonzero commutative ring has a maximal ideal, whose residue field serves as
`F`, so a unital algebra with a basis of size `d` over a nonzero commutative ring has
multiplication rank at least `d`.

All `ℤ`-module structures on an additive group agree, and `Module.Basis.toIntModule` moves a basis
over the integers to the canonical structure `AddCommGroup.toIntModule`, which is the structure
of the bilinear maps over the integers in the catalogue. -/

namespace OpenTanuki.Phase1

open Module Catalogue

section Transfer

variable {R : Type*} [CommRing R]
  {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- Let `b` be a basis of size `d` of an algebra `A` over a commutative ring and `e` an element
with `e x = x` for every `x`. Then `∑ i, e_i T i j k` is `1` when `j = k` and `0` otherwise, where
`e_i` are the coordinates of `e` and `T` is the structure tensor of `A` in the basis `b`. -/
theorem sum_repr_mul_structureTensor_of_left_unit {d : ℕ} (b : Basis (Fin d) R A) (e : A)
    (he : ∀ x, e * x = x) (j k : Fin d) :
    ∑ i, b.repr e i * structureTensor b i j k = if j = k then 1 else 0 := by
  have h : b.repr (e * b j) k = ∑ i, b.repr e i * structureTensor b i j k := by
    conv_lhs => rw [← b.sum_repr e]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, structureTensor_apply]
  rw [← h, he, b.repr_self, Finsupp.single_apply]

variable [StrongRankCondition R] [Module.Free R A] [Module.Finite R A]

/-- Let `A` be an algebra over a commutative ring `R` with a basis of size `d` and an element `e`
with `e x = x` for every `x`, and let `φ : R → F` be a ring homomorphism to a field. Then the
multiplication rank of `A` over `R` is at least `d`: the image of the structure tensor under `φ`
has rank at most that of the structure tensor, and it is the structure tensor of an algebra of
dimension `d` over `F` with a left unit. -/
theorem le_algebraRank_of_left_unit_of_ringHom {d : ℕ} (b : Basis (Fin d) R A)
    {F : Type*} [Field F] (φ : R →+* F) (e : A) (he : ∀ x, e * x = x) :
    d ≤ algebraRank R A := by
  rw [algebraRank_eq b]
  refine le_trans ?_ (tensorRank_map_le φ (structureTensor b))
  let T : Tensor d d d F := fun i j o => φ (structureTensor b i j o)
  let e' : StructAlg F T := fun i => φ (b.repr e i)
  have he' : ∀ x : StructAlg F T, e' * x = x := by
    intro x
    refine StructAlg.ext fun k => ?_
    rw [StructAlg.mul_apply, Finset.sum_comm]
    have hj : ∀ j, ∑ i, T i j k * e' i * x j = (if j = k then 1 else 0) * x j := by
      intro j
      rw [← Finset.sum_mul]
      congr 1
      rw [← map_one φ, ← map_zero φ, ← apply_ite φ,
        ← sum_repr_mul_structureTensor_of_left_unit b e he j k, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]
    simp only [hj, ite_mul, one_mul, zero_mul]
    exact Fintype.sum_ite_eq' k fun j => x j
  have h := finrank_le_algebraRank_of_left_unit (F := F) e' he'
  rw [finrank_eq_of_basis (StructAlg.basis : Basis (Fin d) F (StructAlg F T)),
    algebraRank_eq StructAlg.basis, StructAlg.structureTensor_basis] at h
  exact h

/-- Let `A` be an algebra over a nonzero commutative ring `R` with a basis of size `d` and an
element `e` with `e x = x` for every `x`. Then the multiplication rank of `A` over `R` is at least
`d`, by passing to the residue field of a maximal ideal of `R`. -/
theorem le_algebraRank_of_left_unit [Nontrivial R] {d : ℕ} (b : Basis (Fin d) R A) (e : A)
    (he : ∀ x, e * x = x) : d ≤ algebraRank R A := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  exact le_algebraRank_of_left_unit_of_ringHom b (Ideal.Quotient.mk m) e he

end Transfer

/-- A basis over the integers for some `ℤ`-module structure on an additive group `M` is also a
basis for the canonical structure `AddCommGroup.toIntModule`, since all `ℤ`-module structures on
`M` agree. -/
noncomputable def _root_.Module.Basis.toIntModule {ι M : Type*} [AddCommGroup M]
    [inst : Module ℤ M] (b : Basis ι ℤ M) : @Basis ι ℤ M _ _ (AddCommGroup.toIntModule M) :=
  (Subsingleton.elim inst (AddCommGroup.toIntModule M)) ▸ b

end OpenTanuki.Phase1
