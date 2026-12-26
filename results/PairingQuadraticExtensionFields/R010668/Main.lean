import ComplexNumbers.R010667.Main

/-! For every natural number `p` and `β = -1`, multiplication in `ZMod p[u]/(u^2 - β)` in the basis
`1, u` has the coordinates of complex multiplication over `ZMod p` in the basis `1, i`, so the
circuit C000230 of complex multiplication, which result R010374 counts, computes multiplication in
`ZMod p[u]/(u^2 - β)` as well. -/

namespace PairingQuadraticExtensionFields.R010668

open OpenTanuki Catalogue Module

/-- Let `p` be a natural number and `x, y ∈ (ZMod p)^2`. Then multiplication in
`ZMod p[u]/(u^2 - β)` for `β = -1` and complex multiplication over `ZMod p`, at the elements with
coordinates `x` and `y` in the bases `1, u` and `1, i`, give values with the same coordinates. -/
theorem main (p : ℕ) (x y : Fin 2 → ZMod p) (k : Fin 2) :
    (PairingQuadraticExtensionFields.basis p (-1)).repr (fp2Multiplication p (-1)
      (∑ i, x i • PairingQuadraticExtensionFields.basis p (-1) i)
      (∑ i, y i • PairingQuadraticExtensionFields.basis p (-1) i)) k =
      (ComplexNumbers.basis (ZMod p)).repr (complexMultiplication (ZMod p)
        (∑ i, x i • ComplexNumbers.basis (ZMod p) i)
        (∑ i, y i • ComplexNumbers.basis (ZMod p) i)) k :=
  ComplexNumbers.R010667.coords p x y k

end PairingQuadraticExtensionFields.R010668
