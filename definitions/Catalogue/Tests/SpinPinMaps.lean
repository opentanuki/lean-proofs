import Catalogue.PinGroups

/-! Checks of the covering maps of the spin and pin groups and of the inverse of the pin groups,
the map records M002833 (Spin covering map), M002836 (Pin covering map), and M002835 (Pin group
inverse), for `Cl_{2,1}(ℚ)` with the signature `(1, 1, -1)`, in the basis of blades
`e_∅, e_0, e_1, e_01, e_2, e_02, e_12, e_012`. The expected values were computed independently in
Python by building the Clifford algebra from the anticommutation relations, the grade involution,
the reversion, and the Clifford conjugation from scratch, not from the Lean formulas.

The elements are a generic even element `x_even = e_∅ + 2 e_01 - e_02 + 3 e_12`, the element
`x_spin = (2e_0 + e_1 + 2e_2)(e_0 + e_1 + e_2) = e_∅ + e_01 - e_12` of the spin group, a generic odd
element `x_odd = 2e_0 + e_1 - 3e_2 + e_012`, and the element
`x_pin = (2e_0 + e_1 + 2e_2)(e_0 + e_1 + e_2) e_0 = e_0 - e_1 - e_012` of the pin group with norm
`N(x_pin) = -1`. -/

namespace Catalogue.Tests.SpinPinMaps

open Catalogue OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.Clifford
  MvPolynomial

/-- The element `2` of `ℚ` is invertible, as the definitions of the maps require. -/
private noncomputable instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The Clifford algebra `Cl_{2,1}(ℚ)` in the form that the framework's evaluation lemmas use. -/
private abbrev Cl21 : Type :=
  StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ LieGroups.signature 2 1 ℚ))

/-- The Clifford algebra `Cl_{2,1}(ℤ)`, over which the values are computed exactly. -/
private abbrev Cl21Z : Type :=
  StructAlg ℤ (Blade.tensor (LieGroups.signature 2 1 ℤ))

/-- The coefficient map `ℤ → ℚ` sends the signature of `Cl_{2,1}(ℤ)` to that of `Cl_{2,1}(ℚ)`. -/
private theorem cast_signature (i : Fin (2 + 1)) :
    Int.castRingHom ℚ (LieGroups.signature 2 1 ℤ i) =
      (algebraMap ℚ ℚ ∘ LieGroups.signature 2 1 ℚ) i := by
  fin_cases i <;> simp [LieGroups.signature]

/-- The twisted matrix commutes with the coefficient map `ℤ → ℚ`. -/
private theorem twistedMatrix_cast (x : Cl21Z) (j i : Fin (2 + 1)) :
    twistedMatrix (mapCl (Int.castRingHom ℚ) x : Cl21) j i = ((twistedMatrix x j i : ℤ) : ℚ) := by
  have h : (mapCl (Int.castRingHom ℚ) (gradeInvolution x * gen i * conjugation x) : Cl21) =
      gradeInvolution (mapCl (Int.castRingHom ℚ) x : Cl21) * gen i *
        conjugation (mapCl (Int.castRingHom ℚ) x : Cl21) := by
    rw [mapCl_mul _ cast_signature, mapCl_mul _ cast_signature, mapCl_gradeInvolution,
      mapCl_conjugation, mapCl_basis]
  exact (congrArg (fun z : Cl21 => z (Blade.vector (2 + 1) j)) h).symm

/-- The norm commutes with the coefficient map `ℤ → ℚ`. -/
private theorem pinNorm_cast (x : Cl21Z) :
    pinNorm (mapCl (Int.castRingHom ℚ) x : Cl21) = ((pinNorm x : ℤ) : ℚ) := by
  have h : (mapCl (Int.castRingHom ℚ) (x * conjugation x) : Cl21) =
      (mapCl (Int.castRingHom ℚ) x : Cl21) * conjugation (mapCl (Int.castRingHom ℚ) x : Cl21) := by
    rw [mapCl_mul _ cast_signature, mapCl_conjugation]
  exact (congrArg (fun z : Cl21 => z ⟨0, Nat.two_pow_pos _⟩) h).symm

/-- The generator `e_i` of `Cl_{2,1}(ℤ)` as an explicit coordinate vector. -/
private def genZ (i : Fin (2 + 1)) : Cl21Z := fun k => if Blade.vector (2 + 1) i = k then 1 else 0

/-- The twisted matrix of `x` over `ℤ` with the generators written as coordinate vectors, so that
the kernel can evaluate it. -/
private theorem twistedMatrix_eq (x : Cl21Z) (j i : Fin (2 + 1)) :
    twistedMatrix x j i =
      (gradeInvolution x * genZ i * conjugation x : Cl21Z) (Blade.vector (2 + 1) j) := by
  have h : (gen i : Cl21Z) = genZ i := StructAlg.ext fun k => StructAlg.basis_apply _ _
  exact congrArg (fun g : Cl21Z => (gradeInvolution x * g * conjugation x : Cl21Z)
    (Blade.vector (2 + 1) j)) h

/-- Evaluating the spin covering polynomials at an integral `x` gives the entries of the twisted
matrix of `x` over `ℤ`. -/
private theorem eval_spinCoveringMap (x : Cl21Z) (i : Fin ((2 + 1) * (2 + 1))) :
    eval (fun k => (x k : ℚ)) (spinCoveringMap 2 1 ℚ i) =
      (((gradeInvolution x * genZ (finProdFinEquiv.symm i).2 * conjugation x : Cl21Z)
        (Blade.vector (2 + 1) (finProdFinEquiv.symm i).1) : ℤ) : ℚ) := by
  rw [← coe_aeval_eq_eval]
  refine (MatrixAlgGroup.aeval_twistedPoly (ε := LieGroups.signature 2 1 ℚ)
    (mapCl (Int.castRingHom ℚ) x : Cl21) i).trans ?_
  simp only [vecOfMatrix, twistedMatrix_cast, twistedMatrix_eq]

/-- Evaluating the pin covering polynomials at an integral `x` gives `N(x)` times the entries of
the twisted matrix of `x` over `ℤ`. -/
private theorem eval_pinCoveringMap (x : Cl21Z) (i : Fin ((2 + 1) * (2 + 1))) :
    eval (fun k => (x k : ℚ)) (pinCoveringMap 2 1 ℚ i) =
      ((pinNorm x * (gradeInvolution x * genZ (finProdFinEquiv.symm i).2 * conjugation x : Cl21Z)
        (Blade.vector (2 + 1) (finProdFinEquiv.symm i).1) : ℤ) : ℚ) := by
  unfold pinCoveringMap
  have h1 := MatrixAlgGroup.aeval_pinNormPoly (ε := LieGroups.signature 2 1 ℚ)
    (mapCl (Int.castRingHom ℚ) x : Cl21)
  have h2 := MatrixAlgGroup.aeval_twistedPoly (ε := LieGroups.signature 2 1 ℚ)
    (mapCl (Int.castRingHom ℚ) x : Cl21) i
  have h1' : eval (fun k => (x k : ℚ)) (MatrixAlgGroup.pinNormPoly (LieGroups.signature 2 1 ℚ)) =
      pinNorm (mapCl (Int.castRingHom ℚ) x : Cl21) := by rw [← h1]; rfl
  have h2' : eval (fun k => (x k : ℚ)) (MatrixAlgGroup.twistedPoly (LieGroups.signature 2 1 ℚ) i) =
      vecOfMatrix (twistedMatrix (mapCl (Int.castRingHom ℚ) x : Cl21)) i := by rw [← h2]; rfl
  rw [map_mul]
  refine (congrArg₂ (· * ·) h1' h2').trans ?_
  simp only [vecOfMatrix, twistedMatrix_cast, twistedMatrix_eq, pinNorm_cast, Int.cast_mul]

/-- The number of generators in the blade with index `k`. -/
private def bladeGrade (k : Fin (2 ^ (2 + 1))) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 + 1) => (k : ℕ).testBit s).card

/-- Evaluating the pin inverse polynomials at an integral `x` gives `N(x)` times the coordinate of
the Clifford conjugate of `x` with the sign of the record. -/
private theorem eval_pinGroupInverse (x : Cl21Z) (k : Fin (2 ^ (2 + 1))) :
    eval (fun k => (x k : ℚ)) (pinGroupInverse 2 1 ℚ k) =
      ((pinNorm x * ((-1) ^ (bladeGrade k * (bladeGrade k + 1) / 2) * x k) : ℤ) : ℚ) := by
  unfold pinGroupInverse
  have h1 := MatrixAlgGroup.aeval_pinNormPoly (ε := LieGroups.signature 2 1 ℚ)
    (mapCl (Int.castRingHom ℚ) x : Cl21)
  have h1' : eval (fun k => (x k : ℚ)) (MatrixAlgGroup.pinNormPoly (LieGroups.signature 2 1 ℚ)) =
      ((pinNorm x : ℤ) : ℚ) := by rw [← pinNorm_cast, ← h1]; rfl
  have hc := cliffordConjugation_apply (p := 2) (q := 1) (R := MvPolynomial (Fin (2 ^ (2 + 1))) ℚ)
    (fun j => X j) k
  rw [map_mul, hc]
  refine (congrArg₂ (· * ·) h1' rfl).trans ?_
  simp only [map_mul, map_pow, map_neg, map_one, eval_X, bladeGrade]
  push_cast
  rfl

private def xEven : Cl21Z := ![1, 0, 0, 2, 0, -1, 3, 0]
private def xSpin : Cl21Z := ![1, 0, 0, 1, 0, 0, -1, 0]
private def xOdd : Cl21Z := ![0, 2, 1, 0, -3, 0, 0, 1]
private def xPin : Cl21Z := ![0, 1, -1, 0, 0, 0, 0, -1]

/-! ### The spin covering map -/

/-- The spin covering map at `x_even`. -/
example (i : Fin ((2 + 1) * (2 + 1))) : eval (fun k => (xEven k : ℚ)) (spinCoveringMap 2 1 ℚ i) =
    ((![-11, -2, -10, -10, 5, -10, 14, -2, 15] : Fin 9 → ℤ) i : ℚ) := by
  rw [eval_spinCoveringMap]
  congr 1
  revert i
  decide +kernel

/-- The spin covering map at the element `x_spin` of the spin group, a matrix of `SO(2, 1)`. -/
example (i : Fin ((2 + 1) * (2 + 1))) : eval (fun k => (xSpin k : ℚ)) (spinCoveringMap 2 1 ℚ i) =
    ((![-1, 2, 2, -2, 1, 2, -2, 2, 3] : Fin 9 → ℤ) i : ℚ) := by
  rw [eval_spinCoveringMap]
  congr 1
  revert i
  decide +kernel

/-! ### The pin covering map -/

/-- The pin covering map at `x_odd`, whose norm is `N(x_odd) = -5`. -/
example (i : Fin ((2 + 1) * (2 + 1))) : eval (fun k => (xOdd k : ℚ)) (pinCoveringMap 2 1 ℚ i) =
    ((![55, -10, 50, 50, 25, 50, -70, -10, -75] : Fin 9 → ℤ) i : ℚ) := by
  rw [eval_pinCoveringMap]
  congr 1
  revert i
  decide +kernel

/-- The pin covering map at the element `x_pin` of the pin group, a matrix of `O(2, 1)` of
determinant `-1`. -/
example (i : Fin ((2 + 1) * (2 + 1))) : eval (fun k => (xPin k : ℚ)) (pinCoveringMap 2 1 ℚ i) =
    ((![1, 2, 2, 2, 1, 2, 2, 2, 3] : Fin 9 → ℤ) i : ℚ) := by
  rw [eval_pinCoveringMap]
  congr 1
  revert i
  decide +kernel

/-! ### The pin group inverse -/

/-- The pin inverse at `x_odd`. -/
example (k : Fin (2 ^ (2 + 1))) : eval (fun k => (xOdd k : ℚ)) (pinGroupInverse 2 1 ℚ k) =
    ((![0, -10, -5, 0, 15, 0, 0, 5] : Fin 8 → ℤ) k : ℚ) := by
  rw [eval_pinGroupInverse]
  congr 1
  revert k
  decide +kernel

/-- The pin inverse at `x_pin` is `N(x_pin) x̄_pin = e_0 - e_1 + e_012`. -/
example (k : Fin (2 ^ (2 + 1))) : eval (fun k => (xPin k : ℚ)) (pinGroupInverse 2 1 ℚ k) =
    ((![0, 1, -1, 0, 0, 0, 0, 1] : Fin 8 → ℤ) k : ℚ) := by
  rw [eval_pinGroupInverse]
  congr 1
  revert k
  decide +kernel

/-- The product of `x_pin` and its inverse `N(x_pin) x̄_pin` is the identity `e_∅`, the blade
with coordinates `(1, 0, …, 0)`. -/
example : xPin * (show Cl21Z from fun k => pinNorm xPin * conjugation xPin k) =
    (![1, 0, 0, 0, 0, 0, 0, 0] : Cl21Z) := by
  funext k
  revert k
  decide +kernel

end Catalogue.Tests.SpinPinMaps
