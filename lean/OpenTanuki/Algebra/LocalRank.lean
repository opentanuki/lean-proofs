import OpenTanuki.Algebra.AlderStrassen
import Mathlib.RingTheory.LocalRing.Basic

/-! The Alder–Strassen bound for algebras with one maximal two-sided ideal. A finite-dimensional
associative algebra of dimension `n` with exactly one maximal two-sided ideal has multiplication
rank at least `2 n - 1`. Local algebras are the main examples: in a local ring the nonunits form
a two-sided ideal, which contains every proper two-sided ideal, so it is the only maximal one.
The commutative case needs no further hypothesis, and in general it suffices that one-sided
inverses are two-sided, which holds in every finite-dimensional algebra. -/

namespace OpenTanuki

open Module

/-- The nonunits of a local ring in which one-sided inverses are two-sided, as a two-sided
ideal. -/
private def nonunitsTwoSidedIdeal (A : Type*) [Ring A] [IsLocalRing A]
    [IsDedekindFiniteMonoid A] : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (nonunits A) (zero_mem_nonunits.mpr zero_ne_one)
    (fun ha hb => IsLocalRing.nonunits_add ha hb)
    (fun {x} hx => by
      rw [mem_nonunits_iff] at hx ⊢
      exact fun h => hx (by simpa using h.neg))
    (fun {x y} hy => by
      rw [mem_nonunits_iff] at hy ⊢
      exact fun h => hy (isUnit_of_mul_isUnit_right h))
    (fun {x y} hx => by
      rw [mem_nonunits_iff] at hx ⊢
      exact fun h => hx (isUnit_of_mul_isUnit_left h))

/-- A local ring in which one-sided inverses are two-sided, such as a finite-dimensional local
algebra, has exactly one maximal two-sided ideal: the ideal of its nonunits. -/
theorem natCard_maximalTwoSidedIdeal_of_isLocalRing (A : Type*) [Ring A] [IsLocalRing A]
    [IsDedekindFiniteMonoid A] : Nat.card (MaximalTwoSidedIdeal A) = 1 := by
  let N := nonunitsTwoSidedIdeal A
  have hmem (x : A) : x ∈ N ↔ ¬IsUnit x := by
    show x ∈ nonunitsTwoSidedIdeal A ↔ ¬IsUnit x
    rw [nonunitsTwoSidedIdeal, TwoSidedIdeal.mem_mk', mem_nonunits_iff]
  have hle (J : TwoSidedIdeal A) (hJ : J ≠ ⊤) : J ≤ N := by
    intro x hx
    rw [hmem]
    rintro ⟨u, rfl⟩
    apply hJ
    apply J.one_mem_iff.mp
    have h := J.mul_mem_left (↑u⁻¹ : A) _ hx
    rwa [Units.inv_mul] at h
  have hN : N ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ N := by
      rw [h]
      exact TwoSidedIdeal.mem_top _
    exact (hmem 1).mp h1 isUnit_one
  have hcoatom : IsCoatom N := ⟨hN, fun K hK => by
    by_contra hK'
    exact not_le_of_gt hK (hle K hK')⟩
  let _ : Unique (MaximalTwoSidedIdeal A) :=
    ⟨⟨⟨N, hcoatom⟩⟩, fun J =>
      Subtype.ext ((J.2.le_iff.mp (hle J.1 J.2.ne_top)).resolve_left hN).symm⟩
  exact Nat.card_unique

variable (F : Type*) [Field F] (A : Type*) [Ring A] [Algebra F A] [Module.Finite F A]

/-- A finite-dimensional associative algebra of dimension `n` with exactly one maximal two-sided
ideal has multiplication rank at least `2 n - 1`. -/
theorem algebraRank_alderStrassen_of_natCard_eq_one
    (h : Nat.card (MaximalTwoSidedIdeal A) = 1) : 2 * finrank F A - 1 ≤ algebraRank F A := by
  simpa only [h] using algebraRank_alderStrassen F A

/-- A finite-dimensional local algebra of dimension `n`, commutative or not, has multiplication
rank at least `2 n - 1`. -/
theorem algebraRank_alderStrassen_local [IsLocalRing A] :
    2 * finrank F A - 1 ≤ algebraRank F A := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  exact algebraRank_alderStrassen_of_natCard_eq_one F A
    (natCard_maximalTwoSidedIdeal_of_isLocalRing A)

end OpenTanuki
