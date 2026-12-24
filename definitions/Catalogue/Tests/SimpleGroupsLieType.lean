import Catalogue.OddDimensionalOrthogonalGroups
import Catalogue.PlusTypeOrthogonalGroups
import Catalogue.MinusTypeOrthogonalGroups
import Catalogue.ChevalleyGroupsE6
import Catalogue.ChevalleyGroupsE7
import Catalogue.ChevalleyGroupsE8
import Catalogue.ChevalleyGroupsF4
import Catalogue.ChevalleyGroupsG2
import Catalogue.SteinbergTrialityGroups
import Catalogue.SteinbergGroups2E6
import Catalogue.SuzukiGroups
import Mathlib.Algebra.Field.ZMod

/-! Tests of the constructions of the simple groups of Lie type, records O000503 to O000517, against
values computed independently: the structure constants are compared with the Chevalley bases that
GAP, the computer algebra system for computational group theory, gives for the simple Lie
algebras; the root elements, Siegel transformations, quadratic forms, and the twisting map are
compared with values computed in Python from the formulas of the records. -/

namespace Catalogue.Tests.SimpleGroupsLieType

open Catalogue.SimpleGroupsLieType

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! Structure constants: the first, a middle, and the last entry of GAP's table for each type, and
an antisymmetric and a vanishing entry. -/

example : SimpleGroupsData.B2.data.bracket 0 1 2 = 1 := by decide +kernel
example : SimpleGroupsData.B2.data.bracket 2 7 5 = -1 := by decide +kernel
example : SimpleGroupsData.B2.data.bracket 9 7 7 = -2 := by decide +kernel
example : SimpleGroupsData.B2.data.bracket 0 0 2 = 0 := by decide +kernel
example : SimpleGroupsData.G2.data.bracket 0 1 2 = -1 := by decide +kernel
example : SimpleGroupsData.G2.data.bracket 3 12 3 = -1 := by decide +kernel
example : SimpleGroupsData.G2.data.bracket 11 13 11 = 1 := by decide +kernel
example : SimpleGroupsData.F4.data.bracket 0 2 4 = -1 := by decide +kernel
example : SimpleGroupsData.F4.data.bracket 15 27 12 = 1 := by decide +kernel
example : SimpleGroupsData.F4.data.bracket 47 49 47 = 1 := by decide +kernel
example : SimpleGroupsData.D4.data.bracket 0 1 4 = -1 := by decide +kernel
example : SimpleGroupsData.D4.data.bracket 8 20 27 = 1 := by decide +kernel
example : SimpleGroupsData.E6.data.bracket 23 75 23 = -1 := by decide +kernel
example : SimpleGroupsData.E6.data.bracket 71 73 71 = 1 := by decide +kernel
example : SimpleGroupsData.E7.data.bracket 40 92 9 = -1 := by decide +kernel
example : SimpleGroupsData.E7.data.bracket 125 126 125 = 1 := by decide +kernel
example : SimpleGroupsData.E8.data.bracket 0 2 8 = -1 := by decide +kernel
example : SimpleGroupsData.E8.data.bracket 74 86 116 = 1 := by decide +kernel
example : SimpleGroupsData.E8.data.bracket 239 247 239 = 1 := by decide +kernel
example : SimpleGroupsData.E8.data.bracket 247 239 239 = -1 := by decide +kernel
example : SimpleGroupsData.E8.data.dim = 248 ∧ SimpleGroupsData.E8.data.npos = 120 := by decide +kernel

/-! Root elements `x_α(1)`: off-diagonal entries of the matrices over `𝔽_2` for `B_2` and over `𝔽_3`
for `G_2`, where the root vector of index `0` has a root string of length four through some root,
so that the term `(ad e_α)^3 / 3!` contributes. -/

example : SimpleGroupsData.B2.data.rootElement (ZMod 2) 0 1 ⟨0, by decide⟩ ⟨4, by decide⟩ = 1 := by decide +kernel
example : SimpleGroupsData.B2.data.rootElement (ZMod 2) 0 1 ⟨8, by decide⟩ ⟨4, by decide⟩ = 1 := by decide +kernel
example : SimpleGroupsData.B2.data.rootElement (ZMod 2) 0 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by decide +kernel
example : SimpleGroupsData.B2.data.rootElement (ZMod 2) 0 1 ⟨3, by decide⟩ ⟨3, by decide⟩ = 1 := by decide +kernel
example : SimpleGroupsData.G2.data.rootElement (ZMod 3) 0 1 ⟨0, by decide⟩ ⟨6, by decide⟩ = 2 := by decide +kernel
example : SimpleGroupsData.G2.data.rootElement (ZMod 3) 0 1 ⟨0, by decide⟩ ⟨13, by decide⟩ = 1 := by decide +kernel
example : SimpleGroupsData.G2.data.rootElement (ZMod 3) 0 1 ⟨12, by decide⟩ ⟨6, by decide⟩ = 1 := by decide +kernel
example : SimpleGroupsData.G2.data.rootElement (ZMod 3) 1 1 ⟨1, by decide⟩ ⟨7, by decide⟩ = 2 := by decide +kernel
example : SimpleGroupsData.G2.data.rootElement (ZMod 3) 1 1 ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := by decide +kernel

/-! Quadratic forms of the orthogonal families at sample vectors over `𝔽_5`. -/

example : OddDimensionalOrthogonalGroups.form 2 (ZMod 5)
    (Sum.elim (fun _ => 2) (Sum.elim ![1, 3] ![4, 2])) = 4 := by decide +kernel
example : PlusTypeOrthogonalGroups.form 2 (ZMod 5) (Sum.elim ![1, 3] ![4, 2]) = 0 := by
  decide +kernel
example : MinusTypeOrthogonalGroups.form 3 (ZMod 5) 2
    (Sum.elim (Sum.elim ![1, 3] ![4, 2]) ![3, 1]) = 4 := by decide +kernel

/-! Siegel transformations of `Q(x) = x_0^2 + x_1 y_1 + x_2 y_2` over `𝔽_3`. For `u = e_{x_1}` and
`v = e_{x_2}` the transformation is `x ↦ x + y_1 e_{x_2} - y_2 e_{x_1}`; for `u = e_{x_1}` and
`v = e_0` it is `x ↦ x + y_1 e_0 - 2 x_0 e_{x_1} - y_1 e_{x_1}`. -/

private abbrev ι2 := Unit ⊕ (Fin 2 ⊕ Fin 2)
private def ex1 : ι2 → ZMod 3 := Pi.single (Sum.inr (Sum.inl 0)) 1
private def ex2 : ι2 → ZMod 3 := Pi.single (Sum.inr (Sum.inl 1)) 1
private def e0 : ι2 → ZMod 3 := Pi.single (Sum.inl ()) 1

example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 ex2
    (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inr 0)) = 1 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 ex2
    (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 1)) = 2 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 ex2
    (Sum.inl ()) (Sum.inl ()) = 1 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 ex2
    (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 1)) = 0 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 e0
    (Sum.inl ()) (Sum.inr (Sum.inr 0)) = 1 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 e0
    (Sum.inr (Sum.inl 0)) (Sum.inl ()) = 1 := by decide +kernel
example : siegelMatrix (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 e0
    (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) = 2 := by decide +kernel
example : OddDimensionalOrthogonalGroups.form 2 (ZMod 3) ex1 = 0 ∧
    polar (OddDimensionalOrthogonalGroups.form 2 (ZMod 3)) ex1 ex2 = 0 := by decide +kernel

/-! The twisting map `σ(A) = P A^{[q]} P⁻¹` for the signed permutation `0 ↦ 1`, `1 ↦ -2`, `2 ↦ 0`
of three basis vectors, `q = 2`, over `𝔽_5`. -/

private def φ3 : SignedPermutation 3 := ⟨![1, 2, 0], ![1, -1, 1]⟩

example : twist (K := ZMod 5) φ3 2 !![1, 2, 3; 4, 0, 1; 2, 2, 2] = !![4, 4, 1; 4, 1, 1; 4, 4, 0] := by
  decide +kernel

/-! The diagram symmetries permute the simple root vectors and fix the signs of the simple and
negative simple root vectors. -/

example : (SteinbergTrialityGroups.symmetry.perm ⟨0, by decide⟩ : ℕ) = 2 ∧ (SteinbergTrialityGroups.symmetry.perm ⟨2, by decide⟩ : ℕ) = 3 ∧
    (SteinbergTrialityGroups.symmetry.perm ⟨3, by decide⟩ : ℕ) = 0 ∧ (SteinbergTrialityGroups.symmetry.perm ⟨1, by decide⟩ : ℕ) = 1 := by
  decide +kernel
example : SteinbergTrialityGroups.symmetry.sign ⟨4, by decide⟩ = -1 ∧ SteinbergTrialityGroups.symmetry.sign ⟨12, by decide⟩ = 1 := by
  decide +kernel
example : (SteinbergGroups2E6.symmetry.perm ⟨0, by decide⟩ : ℕ) = 5 ∧ (SteinbergGroups2E6.symmetry.perm ⟨2, by decide⟩ : ℕ) = 4 ∧
    (SteinbergGroups2E6.symmetry.perm ⟨6, by decide⟩ : ℕ) = 10 := by
  decide +kernel

end Catalogue.Tests.SimpleGroupsLieType
