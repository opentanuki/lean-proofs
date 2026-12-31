import Catalogue.Properties.Support.ChevalleyCommutators
import Mathlib.Algebra.CharP.Frobenius

/-! Root elements fixed by the twisting map `σ(A) = P A^{[q]} P⁻¹` of a Steinberg group, where `P`
is the matrix of a signed permutation `b_j ↦ s_j b_{π(j)}` of the Chevalley basis.

* If `π` is injective, `n^q = n` for every integer `n` of the field, and the integer entries of
  `x_γ(z)` satisfy `B_{π(i) π(j)} = s_i s_j B_{ij}`, then `σ(x_γ(z)) = x_γ(z)` (`twist_rootElement`).
* In a field of characteristic `p`, `n^{p^f} = n` for every integer `n` (`intCast_pow_eq`).
* Such a root element of a positive or negative root is a generator of the Steinberg group
  (`stElt`), and a commutator relation between root elements gives the same relation between
  these generators (`stElt_eq_commutator`). -/

namespace Catalogue.Properties.SteinbergTwist

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Matrix
open scoped commutatorElement

/-- Let `π` be injective, let `n^q = n` for every integer `n` in `K`, and let the integer entries
`B_{ij}` of the root element `x_γ(z)`, read from its table, satisfy `B_{π(i) π(j)} = s_i s_j B_{ij}`.
Then the twisting map fixes `x_γ(z)`. -/
theorem twist_rootElement {D : ChevalleyData} {tabs : List ColTree} (h : TablesFor D tabs)
    {γ : ℕ} (hγ : γ < tabs.length) (φ : SignedPermutation D.dim)
    (hπ : Function.Injective φ.perm) (z : ℤ)
    (hsym : ∀ i j : Fin D.dim, colEntry ((tabs.getD γ .leaf).col (φ.perm j)) (φ.perm i) z =
      φ.sign i * φ.sign j * colEntry ((tabs.getD γ .leaf).col j) i z)
    (K : Type*) [Field K] (q : ℕ) (hq : ∀ n : ℤ, (n : K) ^ q = n) :
    twist φ q (D.rootElement K γ (z : K)) = D.rootElement K γ (z : K) := by
  have hsurj : Function.Surjective φ.perm := Finite.surjective_of_injective hπ
  ext i' j'
  obtain ⟨i0, rfl⟩ := hsurj i'
  obtain ⟨j0, rfl⟩ := hsurj j'
  simp only [twist, hπ.eq_iff, ite_and]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [rootElement_apply_intCast h hγ, rootElement_apply_intCast h hγ, hq, hsym]
  push_cast
  ring

/-- Let `K` be a field of characteristic `p`. Then `n^{p^f} = n` for every integer `n`. -/
theorem intCast_pow_eq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p] (f : ℕ)
    (n : ℤ) : (n : K) ^ (p ^ f) = n := by
  rw [← iterateFrobenius_def (R := K) (p := p)]
  exact map_intCast _ n

/-- A root element of the Chevalley group lies in the subgroup `U` of the positive roots or in
the subgroup `V` of the negative roots. -/
theorem rootUnit_mem_parts {D : ChevalleyData} {K : Type*} [Field K] {γ : ℕ}
    (hinv : HasInverses D K γ) (hγ : γ < 2 * D.npos) (t : K) :
    rootUnit D K γ hinv t ∈ D.positivePart K ∨ rootUnit D K γ hinv t ∈ D.negativePart K := by
  by_cases h : γ < D.npos
  · exact Or.inl (Subgroup.subset_closure ⟨γ, h, t, rfl⟩)
  · exact Or.inr (Subgroup.subset_closure ⟨γ, Nat.le_of_not_lt h, hγ, t, rfl⟩)

/-- A root element `x_γ(z)` fixed by the twisting map, as a generator of the Steinberg group. -/
def stElt (D : ChevalleyData) (K : Type*) [Field K] (φ : SignedPermutation D.dim) (q : ℕ)
    {γ : ℕ} (hinv : HasInverses D K γ) (hγ : γ < 2 * D.npos) (z : ℤ)
    (htw : twist φ q (D.rootElement K γ (z : K)) = D.rootElement K γ (z : K)) :
    ↥(steinbergGroup D K φ q) :=
  ⟨rootUnit D K γ hinv z, Subgroup.subset_closure ⟨rootUnit_mem_parts hinv hγ _, htw⟩⟩

/-- Let `x_a(x) x_b(y) x_a(-x) x_b(-y) = x_γ(z)` for fixed root elements with integer parameters.
Then the generator `x_γ(z)` of the Steinberg group is the commutator of `x_a(x)` and `x_b(y)`. -/
theorem stElt_eq_commutator {D : ChevalleyData} {K : Type*} [Field K] {φ : SignedPermutation D.dim}
    {q : ℕ} {a b γ : ℕ} (ha : HasInverses D K a) (hb : HasInverses D K b) (hg : HasInverses D K γ)
    (ha' : a < 2 * D.npos) (hb' : b < 2 * D.npos) (hg' : γ < 2 * D.npos) {x y z : ℤ}
    (hta : twist φ q (D.rootElement K a (x : K)) = D.rootElement K a (x : K))
    (htb : twist φ q (D.rootElement K b (y : K)) = D.rootElement K b (y : K))
    (htg : twist φ q (D.rootElement K γ (z : K)) = D.rootElement K γ (z : K))
    (e : D.rootElement K a (x : K) * D.rootElement K b (y : K) * D.rootElement K a (-(x : K)) *
      D.rootElement K b (-(y : K)) = D.rootElement K γ (z : K)) :
    stElt D K φ q hg hg' z htg = ⁅stElt D K φ q ha ha' x hta, stElt D K φ q hb hb' y htb⁆ := by
  apply Subtype.ext
  apply Units.ext
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, stElt, rootUnit_inv,
    Units.val_mul]
  exact e.symm

/-- Let `x_a(x) x_b(y) x_a(-x) x_b(-y) = x_γ(z)` with `x_γ(z) ≠ 1`. Then the generators `x_a(x)` and
`x_b(y)` of the Steinberg group do not commute. -/
theorem stElt_mul_ne {D : ChevalleyData} {K : Type*} [Field K] {φ : SignedPermutation D.dim}
    {q : ℕ} {a b γ : ℕ} (ha : HasInverses D K a) (hb : HasInverses D K b)
    (ha' : a < 2 * D.npos) (hb' : b < 2 * D.npos) {x y z : ℤ}
    (hta : twist φ q (D.rootElement K a (x : K)) = D.rootElement K a (x : K))
    (htb : twist φ q (D.rootElement K b (y : K)) = D.rootElement K b (y : K))
    (e : D.rootElement K a (x : K) * D.rootElement K b (y : K) * D.rootElement K a (-(x : K)) *
      D.rootElement K b (-(y : K)) = D.rootElement K γ (z : K))
    (hne : D.rootElement K γ (z : K) ≠ 1) :
    stElt D K φ q ha ha' x hta * stElt D K φ q hb hb' y htb ≠
      stElt D K φ q hb hb' y htb * stElt D K φ q ha ha' x hta := by
  intro hc
  apply hne
  have hm : D.rootElement K a (x : K) * D.rootElement K b (y : K) =
      D.rootElement K b (y : K) * D.rootElement K a (x : K) :=
    congrArg (fun g : ↥(steinbergGroup D K φ q) =>
      ((g : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) hc
  rw [← e, hm, mul_assoc (D.rootElement K b _), ha, mul_one, hb]

end Catalogue.Properties.SteinbergTwist
