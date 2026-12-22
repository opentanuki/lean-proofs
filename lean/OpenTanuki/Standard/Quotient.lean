import OpenTanuki.Algebra.Structure
import Mathlib.RingTheory.AdjoinRoot

/-! Multiplication in `R[x] / (f)` for a monic polynomial `f` of degree `d`, in the monomial
basis `1, x, …, x^(d - 1)`. The coordinate `o` of the product of `x^i` and `x^j` is the
coefficient of `x^o` in the remainder of `x^(i + j)` on division by `f`. Polynomial
multiplication modulo `x^d - 1` is cyclic convolution, and modulo `x^d` it is truncated
multiplication. -/

namespace OpenTanuki

open Polynomial

variable {R : Type*} [CommRing R]

/-- The structure tensor of `R[x] / (f)` in the monomial basis. -/
noncomputable def quotientTensor (f : R[X]) (hf : f.Monic) :
    Tensor f.natDegree f.natDegree f.natDegree R :=
  structureTensor (AdjoinRoot.powerBasis' hf).basis

theorem quotientTensor_apply (f : R[X]) (hf : f.Monic) (i j o : Fin f.natDegree) :
    quotientTensor f hf i j o =
      (AdjoinRoot.powerBasis' hf).basis.repr
        ((AdjoinRoot.powerBasis' hf).basis i * (AdjoinRoot.powerBasis' hf).basis j) o := rfl

end OpenTanuki
