import Catalogue.Basic

/-! Lemmas that the generated circuit proofs use to read the catalogue's maps in coordinates.

An algebra `StructAlg R T` given by a structure tensor `T : Tensor d d d R` has the coordinate
space `Fin d → R` as its underlying module and `StructAlg.basis` as its standard basis. The element
`∑ i, x i • StructAlg.basis i` is the element `StructAlg.equivFun.symm x` with coordinate vector
`x` (`structAlg_sum_smul_basis`), whose coordinate `k` is `x k`
(`structAlg_equivFun_symm_apply_apply`). With `StructAlg.basis_repr` and `StructAlg.mul_apply`,
these lemmas turn coordinate `k` of a product of two such sums into
`∑ i, ∑ j, T i j k * x i * y j`, and every rewrite keeps the type of the term it rewrites, so that
`simp` applies them one after another. -/

namespace Circuits

open OpenTanuki Catalogue Module

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- In an algebra given by structure constants, `∑ i, x i • e_i` over the standard basis `e` is
the element with coordinate vector `x`. -/
theorem structAlg_sum_smul_basis (x : Fin d → R) :
    ∑ i, x i • (StructAlg.basis : Basis (Fin d) R (StructAlg R T)) i =
      StructAlg.equivFun.symm x := by
  rw [← Basis.equivFun_symm_apply, StructAlg.basis, Basis.equivFun_ofEquivFun]

/-- The coordinate `k` of the element with coordinate vector `x` is `x k`. -/
theorem structAlg_equivFun_symm_apply_apply (x : Fin d → R) (k : Fin d) :
    (StructAlg.equivFun.symm x : StructAlg R T) k = x k :=
  rfl

end Circuits
