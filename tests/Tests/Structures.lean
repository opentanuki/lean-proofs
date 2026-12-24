import OpenTanuki.Structures.LoopChecks
import OpenTanuki.Structures.LoopConstructions
import OpenTanuki.Structures.Parastrophy
import Mathlib.Tactic.FinCases

/-! Kernel checks of the packed table and relation checkers on the cyclic group of order four. -/

namespace OpenTanuki.Tests

open Structures

private def cyclicFour : OpTable 4 := OpTable.ofPacked 4 2471377380

private theorem cyclicFour_latin : cyclicFour.checkLatin = true := by decide +kernel
private theorem cyclicFour_identity : cyclicFour.checkIdentity 0 = true := by decide +kernel
private def identityLabel : cyclicFour.Carrier := cyclicFour.carrierEquiv.symm 0

example : ∀ i j : Fin 4, cyclicFour.get i j = i + j := by decide +kernel

example : [cyclicFour.checkAssociative, cyclicFour.checkCommutative, cyclicFour.checkInverses 0,
    cyclicFour.checkIdempotent, cyclicFour.checkIdentity 1] = [true, true, true, false, false] := by
  decide +kernel

example : cyclicFour.identity? = some 0 := by decide +kernel

example : [cyclicFour.checkMoufang cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkLeftBol cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkRightBol cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkBruck cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkIP cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkC cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkCC cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkA cyclicFour_latin identityLabel cyclicFour_identity,
    cyclicFour.checkDiassociative cyclicFour_latin identityLabel cyclicFour_identity] =
    [true, true, true, true, true, true, true, true, true] := by
  decide +kernel

private instance : Loop cyclicFour.Carrier :=
  cyclicFour.loop cyclicFour_latin identityLabel cyclicFour_identity

private def evenLabels : Finset cyclicFour.Carrier := {cyclicFour.carrierEquiv.symm 2}

private def evenSubloop : Subloop cyclicFour.Carrier := Subloop.closure (↑evenLabels : Set _)

private instance (x : cyclicFour.Carrier) : Decidable (x ∈ evenSubloop) :=
  decidable_of_iff (x ∈ Subloop.finiteClosure evenLabels) (Subloop.mem_finiteClosure evenLabels x)

private theorem evenSubloop_normal : evenSubloop.Normal :=
  (evenSubloop.checkNormal_iff cyclicFour.carrierEquiv).mp (by decide +kernel)

example : evenSubloop.quotientProjection evenSubloop_normal (cyclicFour.carrierEquiv.symm 2) = 1 :=
  (evenSubloop.quotientProjection_eq_one_iff evenSubloop_normal _).mpr (by decide +kernel)

example : evenSubloop.quotientProjection evenSubloop_normal (cyclicFour.carrierEquiv.symm 1) ≠ 1 :=
  fun h => (by decide +kernel : cyclicFour.carrierEquiv.symm 1 ∉ evenSubloop)
    ((evenSubloop.quotientProjection_eq_one_iff evenSubloop_normal _).mp h)

private def swapLabels : Equiv.Perm (Fin 4) := Equiv.swap 0 1

example : cyclicFour.checkIsomorphism (cyclicFour.relabel swapLabels) swapLabels = true := by
  decide +kernel

example : cyclicFour.canonical = (cyclicFour.relabel swapLabels).canonical :=
  (cyclicFour.canonical_eq_iff _).mpr ⟨cyclicFour.relabelEquiv swapLabels⟩

example : cyclicFour.canonical = (cyclicFour.relabel swapLabels).canonical := by decide +kernel

example : cyclicFour.checkParastrophe cyclicFour cyclicFour_latin .opposite = true := by
  decide +kernel

private def meetTable : OpTable 3 := OpTable.ofFn fun i j => if i = j then i else 0

example : ¬ Catalogue.Properties.IsUnital meetTable.Carrier := by
  rw [← meetTable.identity?_isSome]
  decide +kernel

example : Catalogue.Properties.IsUnital (MagmaAlgebra ℤ meetTable.Carrier) := by
  let b := MagmaAlgebra.basis ℤ meetTable.Carrier meetTable.carrierEquiv
  let u := b 1 + b 2 - b 0
  let product := LinearMap.mul ℤ (MagmaAlgebra ℤ meetTable.Carrier)
  have hmul (i j : Fin 3) : b i * b j = b (if i = j then i else 0) := calc
    _ = b (meetTable.get i j) := MagmaAlgebra.basis_mul_basis ℤ meetTable.carrierEquiv i j
    _ = _ := congrArg b (OpTable.get_ofFn (fun x y : Fin 3 => if x = y then x else 0) i j)
  have hl : product u = LinearMap.id := by
    apply b.ext
    intro i
    change product (b 1 + b 2 - b 0) (b i) = b i
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    change b 1 * b i + b 2 * b i - b 0 * b i = b i
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hmul 1 i) (hmul 2 i)) (hmul 0 i)).trans ?_
    fin_cases i <;> simp
  have hr : product.flip u = LinearMap.id := by
    apply b.ext
    intro i
    change product.flip (b 1 + b 2 - b 0) (b i) = b i
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    change b i * b 1 + b i * b 2 - b i * b 0 = b i
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hmul i 1) (hmul i 2)) (hmul i 0)).trans ?_
    fin_cases i <;> simp
  exact ⟨⟨u, fun x => ⟨LinearMap.congr_fun hl x, LinearMap.congr_fun hr x⟩⟩⟩

end OpenTanuki.Tests
