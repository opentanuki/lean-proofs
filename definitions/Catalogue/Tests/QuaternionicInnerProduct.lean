import Catalogue.Maps.QuaternionicInnerProduct

/-! Checks of the quaternionic inner product against the record M000037: the value at a sample pair
of 2-tuples, computed outside Lean from `z = p̄₁q₁ + p̄₂q₂`, and the form `⟨p, p⟩ = ∑_m |p_m|^2`
of the inner product of a 1-tuple with itself. -/

namespace Catalogue.Tests.QuaternionicInnerProduct

open Catalogue OpenTanuki Quaternion

example : quaternionicInnerProduct 2 ℤ ![1, 2, 3, 4, -1, 0, 2, 1] ![2, -1, 0, 3, 1, 1, -2, 0] =
    ⟨7, -17, 3, -7⟩ := by
  ext <;>
    simp [quaternionicInnerProduct, QuaternionicInnerProduct.component, quaternionConjugation,
      Fin.sum_univ_two, finProdFinEquiv]

example (R : Type*) [CommRing R] (a b c d : R) :
    quaternionicInnerProduct 1 R ![a, b, c, d] ![a, b, c, d] = ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, 0, 0, 0⟩ := by
  ext <;>
    simp [quaternionicInnerProduct, QuaternionicInnerProduct.component, quaternionConjugation,
      finProdFinEquiv] <;> ring

end Catalogue.Tests.QuaternionicInnerProduct
