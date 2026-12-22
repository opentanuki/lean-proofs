import OpenTanuki.Algebra.Structure
import Mathlib.LinearAlgebra.StdBasis

/-! The rank of a finite product of algebras is at most the sum of the ranks of its
factors and at least the rank of each factor. -/

namespace OpenTanuki

open Module

variable {R : Type*} [CommRing R] [StrongRankCondition R]

private theorem algebraRank_eq_zero_of_subsingleton (A : Type*) [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A]
    [Module.Finite R A] [Subsingleton A] : algebraRank R A = 0 := by
  let b := Module.finBasis R A
  rw [algebraRank_eq b, tensorRank_eq_zero_iff]
  funext i j o
  rw [structureTensor_apply, show b i * b j = 0 from Subsingleton.elim _ _]
  simp

private theorem algebraRank_pi_fin_le (n : ℕ) (A : Fin n → Type*)
    [∀ i, NonUnitalNonAssocRing (A i)] [∀ i, Module R (A i)]
    [∀ i, SMulCommClass R (A i) (A i)] [∀ i, IsScalarTower R (A i) (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] :
    algebraRank R (∀ i, A i) ≤ ∑ i, algebraRank R (A i) := by
  induction n with
  | zero =>
    rw [algebraRank_eq_zero_of_subsingleton]
    exact Nat.zero_le _
  | succ n ih =>
    let e := (Fin.consLinearEquiv R A).symm
    have he : ∀ x y, e (x * y) = e x * e y := fun _ _ => rfl
    rw [← algebraRank_congr e he, Fin.sum_univ_succ]
    exact (algebraRank_prod_le (R := R)).trans (Nat.add_le_add_left (ih (A ·.succ)) _)

/-- The rank of a finite product is at most the sum of the ranks of its factors. -/
theorem algebraRank_pi_le {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NonUnitalNonAssocRing (A i)] [∀ i, Module R (A i)]
    [∀ i, SMulCommClass R (A i) (A i)] [∀ i, IsScalarTower R (A i) (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] :
    algebraRank R (∀ i, A i) ≤ ∑ i, algebraRank R (A i) := by
  let e := Fintype.equivFin ι
  have hreindex := algebraRank_congr (LinearEquiv.piCongrLeft' R A e) (fun _ _ => rfl)
  rw [← hreindex, ← e.symm.sum_comp]
  exact algebraRank_pi_fin_le _ _

/-- Each factor of a finite product has rank at most the rank of the product. -/
theorem algebraRank_le_pi {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, NonUnitalNonAssocRing (A i)] [∀ i, Module R (A i)]
    [∀ i, SMulCommClass R (A i) (A i)] [∀ i, IsScalarTower R (A i) (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] (i : ι) :
    algebraRank R (A i) ≤ algebraRank R (∀ j, A j) := by
  classical
  refine algebraRank_le_of_factor (LinearMap.single R A i) (LinearMap.proj i) ?_
  intro x y
  simp [LinearMap.proj_apply, Pi.mul_apply]

/-- An algebra isomorphic to a finite product has rank between each factor's rank and their sum. -/
theorem algebraRank_pi_bounds_of_algEquiv {ι : Type*} [Fintype ι] {A : Type*}
    [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra R (B i)] [∀ i, Module.Free R (B i)]
    [∀ i, Module.Finite R (B i)] (e : A ≃ₐ[R] (∀ i, B i)) :
    (∀ i, algebraRank R (B i) ≤ algebraRank R A) ∧
      algebraRank R A ≤ ∑ i, algebraRank R (B i) := by
  rw [← algebraRank_congr e.toLinearEquiv (map_mul e)]
  exact ⟨algebraRank_le_pi B, algebraRank_pi_le B⟩

end OpenTanuki
