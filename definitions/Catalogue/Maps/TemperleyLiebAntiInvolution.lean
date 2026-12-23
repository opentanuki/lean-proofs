import Catalogue.TemperleyLiebAlgebras
import Catalogue.Support.Combinatorial

/-! The Temperley-Lieb algebra anti-involution, M000900, on the algebra `TL_n(δ)` of
`Catalogue.TemperleyLiebAlgebras`.

A diagram is stored as the list whose entry `x` is the point matched with `x`, where the points
`0, …, n - 1` are the top points and `n, …, 2n - 1` the bottom points, both from left to right.
Its mirror image `d†` exchanges the top point `i` with the bottom point `n + i`. -/

namespace Catalogue

open OpenTanuki Module

namespace TemperleyLiebAlgebras

/-- The point that the mirror image exchanging the two rows sends `x` to: the top point `x < n`
goes to the bottom point `n + x`, and the bottom point `n + i` to the top point `i`. -/
def mirrorPoint (n x : ℕ) : ℕ :=
  if x < n then n + x else x - n

/-- The mirror image `d†` of a diagram `d` on `n` strands, which exchanges its top and bottom rows:
the point `mirrorPoint n x` is matched with `mirrorPoint n y` when `x` is matched with `y`. -/
def mirror (n : ℕ) (d : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun x => mirrorPoint n (d.getD (mirrorPoint n x) 0)

end TemperleyLiebAlgebras

/-- The anti-involution `x† := ∑_d x_d d†` of `TL_n(δ)`: the linear map that sends each basis
diagram `d` to the sum of the basis diagrams equal to its mirror image `d†`, which exchanges the top
and bottom rows. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def temperleyLiebAntiInvolution (n : ℕ) (F : Type*) [Field F] (δ : F) :
    TemperleyLiebAlgebras n F δ →ₗ[F] TemperleyLiebAlgebras n F δ :=
  basisRelabel (TemperleyLiebAlgebras.basis n F δ) fun a c =>
    TemperleyLiebAlgebras.mirror n (TemperleyLiebAlgebras.diagram n a) ==
      TemperleyLiebAlgebras.diagram n c

namespace TemperleyLiebAlgebras

/-- The anti-involution sends the basis diagram `d_a` to `d_c` when `d_a† = d_c`. For small `n`
every hypothesis is checked by `decide`. -/
theorem antiInvolution_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a c : ℕ}
    (ha : a < (dyckWords n).length) (hc : c < (dyckWords n).length)
    (h : mirror n (diagram n a) = diagram n c)
    (hinj : ∀ k < (dyckWords n).length, diagram n k = diagram n c → k = c) :
    temperleyLiebAntiInvolution n F δ (TemperleyLiebAlgebras.basis n F δ (index n a ha)) =
      TemperleyLiebAlgebras.basis n F δ (index n c hc) := by
  refine basisRelabel_basis _ _ (by simpa [index] using h) fun c' hc' => ?_
  have hk := hinj c' (by rw [length_dyckWords]; exact c'.2)
    ((beq_iff_eq.mp hc').symm.trans h)
  exact Fin.ext (by simpa [index] using hk)

end TemperleyLiebAlgebras

end Catalogue
