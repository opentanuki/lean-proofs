import Catalogue.Maps.PureQuaternionMultiplication
import Mathlib.LinearAlgebra.CrossProduct

/-! Checks of the product of pure quaternions against the record M000011: the record's formula
`uv = -u ⬝ v + u × v` with Mathlib's dot and cross products, and the value at a sample point
computed outside Lean. -/

namespace Catalogue.Tests.PureQuaternionMultiplication

open Catalogue Matrix Quaternion

example (R : Type*) [CommRing R] (u v : Fin 3 → R) :
    pureQuaternionMultiplication R u v =
      ⟨-(u ⬝ᵥ v), (u ⨯₃ v) 0, (u ⨯₃ v) 1, (u ⨯₃ v) 2⟩ := by
  ext <;>
    simp [pureQuaternionMultiplication, Quaternions.ofPure, cross_apply, dotProduct,
      Fin.sum_univ_three] <;> ring

example : pureQuaternionMultiplication ℤ ![1, 2, 3] ![4, 5, 6] = ⟨-32, -3, 6, -3⟩ := by
  ext <;> simp [pureQuaternionMultiplication, Quaternions.ofPure]

end Catalogue.Tests.PureQuaternionMultiplication
