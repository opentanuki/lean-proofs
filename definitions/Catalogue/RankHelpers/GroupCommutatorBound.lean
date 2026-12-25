import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.Support.SimpleGroupAlgebras

/-! A lower bound on the tensor rank of the group commutator map `(e_g, e_h) ↦ e_{g⁻¹h⁻¹gh}` of
the group algebra `F[G]` of a finite nonabelian group `G`. The rank is at least the number of
distinct commutators `g⁻¹h⁻¹gh`, and a nonabelian group has at least two of them: the identity
`[1, 1]` and the commutator `[a, b] ≠ 1` of two elements that do not commute. -/

namespace OpenTanuki

/-- A finite nonabelian group `G` has at least two distinct commutators `g⁻¹ h⁻¹ g h`. -/
theorem two_le_card_commutators (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (h : ¬ IsMulCommutative G) :
    2 ≤ (Finset.univ.image fun p : G × G => p.1⁻¹ * p.2⁻¹ * p.1 * p.2).card := by
  obtain ⟨a, b, hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra hc
    exact h ⟨⟨fun a b => not_not.mp fun hab => hc ⟨a, b, hab⟩⟩⟩
  refine Finset.one_lt_card.mpr ⟨1, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, by simp⟩,
    a⁻¹ * b⁻¹ * a * b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, fun h1 => hab ?_⟩
  have h2 : (b * a)⁻¹ * (a * b) = 1 := by
    rw [mul_inv_rev, h1]
    group
  exact (inv_mul_eq_one.mp h2).symm

/-- Let `G` be a finite nonabelian group and `F` a field. Then the group commutator map
`(e_g, e_h) ↦ e_{g⁻¹h⁻¹gh}` of `F[G]` has tensor rank at least `2`. -/
theorem two_le_bilinearRank_groupCommutatorMap (F : Type*) [Field F] (G : Type*) [Group G]
    [Finite G] (h : ¬ IsMulCommutative G) :
    2 ≤ bilinearRank (Catalogue.SimpleGroupAlgebras.groupCommutatorMap G F) := by
  classical
  have := Fintype.ofFinite G
  exact (two_le_card_commutators G h).trans (card_image_le_bilinearRank_of_single F
    (fun g h => g⁻¹ * h⁻¹ * g * h) (Catalogue.SimpleGroupAlgebras.groupCommutatorMap G F)
    (fun g h => Catalogue.SimpleGroupAlgebras.groupCommutatorMap_single _ F g h))

end OpenTanuki
