import ConstacyclicConvolutionAlgebras.R010485.Main
import PairingQuadraticExtensionFields.R009032.Main
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! For every prime `p` with `p ≡ 3 (mod 4)`, complex multiplication over the field `ZMod p` has
tensor rank at least `3`. For `β = -1` the field `ZMod p[u]/(u^2 - β)` of result R009032 is the
quotient of `ZMod p[x]` by `x^2 + 1`, which defines the complex numbers over `ZMod p`, so complex
multiplication in the basis `1, i` and multiplication in `ZMod p[u]/(u^2 - β)` in the basis `1, u`
have the same coordinate tensor. The element `-1` is not a square in `ZMod p` exactly when
`p ≡ 3 (mod 4)`, so the lower bound of result R009032 applies. -/

namespace ComplexNumbers.R010667

open OpenTanuki Catalogue Module

/-- Let `p` be a natural number. Then complex multiplication over `ZMod p` in the basis `1, i` and
multiplication in `ZMod p[u]/(u^2 - β)` for `β = -1` in the basis `1, u` have the same coordinate
tensor. -/
theorem fp2_tensor (p : ℕ) :
    bilinearTensor (ComplexNumbers.basis (ZMod p)) (ComplexNumbers.basis (ZMod p))
        (ComplexNumbers.basis (ZMod p)) (complexMultiplication (ZMod p)) =
      bilinearTensor (PairingQuadraticExtensionFields.basis p (-1))
        (PairingQuadraticExtensionFields.basis p (-1))
        (PairingQuadraticExtensionFields.basis p (-1)) (fp2Multiplication p (-1)) :=
  ConstacyclicConvolutionAlgebras.R010485.quotient_tensor_eq (by simp [sub_eq_add_neg]) 2 _ _ _ _

/-- Let `p` be a natural number and `x, y ∈ (ZMod p)^2`. Then multiplication in
`ZMod p[u]/(u^2 - β)` for `β = -1` and complex multiplication over `ZMod p`, at the elements with
coordinates `x` and `y` in the bases `1, u` and `1, i`, give values with the same coordinates. -/
theorem coords (p : ℕ) (x y : Fin 2 → ZMod p) (k : Fin 2) :
    (PairingQuadraticExtensionFields.basis p (-1)).repr (fp2Multiplication p (-1)
      (∑ i, x i • PairingQuadraticExtensionFields.basis p (-1) i)
      (∑ i, y i • PairingQuadraticExtensionFields.basis p (-1) i)) k =
      (ComplexNumbers.basis (ZMod p)).repr (complexMultiplication (ZMod p)
        (∑ i, x i • ComplexNumbers.basis (ZMod p) i)
        (∑ i, y i • ComplexNumbers.basis (ZMod p) i)) k := by
  rw [ConstacyclicConvolutionAlgebras.R010485.repr_eq_sum,
    ConstacyclicConvolutionAlgebras.R010485.repr_eq_sum, fp2_tensor]

/-- Let `p` be a prime with `p ≡ 3 (mod 4)`. Then complex multiplication over the field `ZMod p` has
tensor rank at least `3`. -/
theorem main (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    haveI := Module.Free.of_basis (ComplexNumbers.basis (ZMod p))
    haveI := Module.Finite.of_basis (ComplexNumbers.basis (ZMod p))
    3 ≤ bilinearRank (complexMultiplication (ZMod p)) := by
  have := Module.Finite.of_basis (PairingQuadraticExtensionFields.basis p (-1))
  have := Module.Free.of_basis (ComplexNumbers.basis (ZMod p))
  have := Module.Finite.of_basis (ComplexNumbers.basis (ZMod p))
  have h := PairingQuadraticExtensionFields.R009032.main p (-1)
    (fun hs => (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hs hp)
  rw [bilinearRank_eq (PairingQuadraticExtensionFields.basis p (-1))
    (PairingQuadraticExtensionFields.basis p (-1)) (PairingQuadraticExtensionFields.basis p (-1)),
    ← fp2_tensor] at h
  rw [bilinearRank_eq (ComplexNumbers.basis (ZMod p)) (ComplexNumbers.basis (ZMod p))
    (ComplexNumbers.basis (ZMod p))]
  exact h

end ComplexNumbers.R010667
