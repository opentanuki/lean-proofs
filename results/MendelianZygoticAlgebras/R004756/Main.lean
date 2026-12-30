import Catalogue.MendelianZygoticAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Zygotic
import OpenTanuki.Tensor.Transform
import Mathlib.Basic.Real.Basic

namespace MendelianZygoticAlgebras.R004756
open OpenTanuki Catalogue

/-- Over the real numbers, multiplication in `Z(n)` needs exactly `n (n + 1) / 2` products: the
decomposition of the zygotic tensor bounds it above, and the products `e_{aa} e_{bb} = e_{ab}`
make the outputs linearly independent. -/
theorem quadraticComplexity_zygotic (n : ℕ) [Invertible (2 : ℝ)]
    (hid : ∀ x y z, ∑ t, (Zygotic.form n t x * Zygotic.form n t y : ℤ) * Zygotic.output n t z =
      Zygotic.count n x y z)
    (g : Fin (Zygotic.dim n) → Fin (Zygotic.dim n) × Fin (Zygotic.dim n))
    (hg : ∀ z z', Zygotic.count n (g z').1 (g z').2 z = if z = z' then 4 else 0) :
    StraightLine.quadraticComplexity (bilinearPolynomials (mendelianZygoticMultiplication n ℝ)) =
      n * (n + 1) / 2 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (mendelianZygoticMultiplication n ℝ)) =
      StraightLine.quadraticComplexity (MendelianZygoticAlgebras.tensor n ℝ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  have hT : MendelianZygoticAlgebras.tensor n ℝ = (Tensor.zygotic (R := ℝ) n).reindex
      (Fin.cast (MendelianZygoticAlgebras.dim_eq n)) (Fin.cast (MendelianZygoticAlgebras.dim_eq n))
      (Fin.cast (MendelianZygoticAlgebras.dim_eq n)) := rfl
  apply le_antisymm
  · refine (Tensor.quadraticComplexity_le_tensorRank _).trans ?_
    rw [hT]
    exact (tensorRank_reindex_le _ _ _ _).trans
      ((Tensor.rank_zygotic n hid g hg ℝ two_ne_zero).1.le.trans (MendelianZygoticAlgebras.dim_eq n).ge)
  · refine le_trans ?_ (Tensor.multiplicativeComplexity_le_quadraticComplexity _)
    have he : ∀ x : Fin (Zygotic.dim n),
        Fin.cast (MendelianZygoticAlgebras.dim_eq n) (Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm x) = x :=
      fun x => Fin.ext rfl
    refine Tensor.le_multiplicativeComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_bilinearPolynomial _ id
        (fun a => Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm
          (g (Fin.cast (MendelianZygoticAlgebras.dim_eq n) a)).1)
        (fun a => Fin.cast (MendelianZygoticAlgebras.dim_eq n).symm
          (g (Fin.cast (MendelianZygoticAlgebras.dim_eq n) a)).2) (fun a b hab => ?_) (fun a => ?_))
    · rw [hT]
      simp only [Tensor.reindex, Tensor.zygotic, he, id, hg]
      split_ifs with h
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h.symm)) hab
      · simp
    · rw [hT]
      simp only [Tensor.reindex, Tensor.zygotic, he, id, hg]
      norm_num

theorem main [Invertible (2 : ℝ)] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.mendelianZygoticMultiplication 4 ℝ)) = 10 := by
  exact quadraticComplexity_zygotic 4 (by decide +kernel) (![(0, 0), (0, 4), (0, 7), (0, 9), (4, 4), (4, 7), (4, 9), (7, 7), (7, 9), (9, 9)] : Fin 10 → Fin 10 × Fin 10) (by decide +kernel)

end MendelianZygoticAlgebras.R004756