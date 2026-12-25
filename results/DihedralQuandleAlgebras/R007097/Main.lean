import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.Maps.SemigroupAlgebraProducts

/-! Over every field, multiplication in the quandle algebra `F[Dih_n]` of the dihedral quandle has
tensor rank at least `n`. The quandle is idempotent, `x ◃ x = x`, so every basis element is the
square of itself and the products span the algebra. -/

namespace DihedralQuandleAlgebras.R007097

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, multiplication in `F[Dih_n]` has tensor rank at least `n`: every basis
element `e_x = e_x e_x` is a product, so the products span the algebra. -/
theorem main (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    n ≤ bilinearRank (dihedralQuandleAlgebraMultiplication n F) := by
  have hx : ∀ x : DihedralQuandles n, x * x = x := fun x => by
    change DihedralQuandles.mk (DihedralQuandles.val x) * DihedralQuandles.mk (DihedralQuandles.val x) = x
    rw [DihedralQuandles.mk_mul_mk]
    change (2 * DihedralQuandles.val x - DihedralQuandles.val x : ZMod n) = DihedralQuandles.val x
    ring
  have h := card_le_bilinearRank_of_basis_values (DihedralQuandleAlgebras.basis n F)
    (dihedralQuandleAlgebraMultiplication n F) Finset.univ fun k _ =>
      ⟨DihedralQuandleAlgebras.basis n F k, DihedralQuandleAlgebras.basis n F k, by
        rw [dihedralQuandleAlgebraMultiplication, LinearMap.mul_apply', DihedralQuandleAlgebras.basis,
          Structures.MagmaAlgebra.basis_mul_basis, hx, Equiv.apply_symm_apply]⟩
  rwa [Finset.card_univ, Fintype.card_fin] at h

end DihedralQuandleAlgebras.R007097
