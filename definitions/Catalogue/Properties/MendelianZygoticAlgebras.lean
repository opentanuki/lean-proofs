import Catalogue.MendelianZygoticAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Mendelian zygotic algebras `Z(n)` that the record O000254 asserts: `Z(n)`
is commutative over every field in which `2` is invertible (`isCommutative`), since
`e_ij e_kl = (e_ik + e_il + e_jk + e_jl) / 4` is symmetric in the two genotypes. The coefficient
counts the four pairs of alleles that give each genotype, and exchanging the factors only
reorders these pairs (`count_comm`). -/

namespace Catalogue.MendelianZygoticAlgebras

open OpenTanuki Properties

/-- The genotype `{a, b}` does not depend on the order of `a` and `b`. -/
theorem sortPair_comm {n : ℕ} (a b : Fin n) : Zygotic.sortPair a b = Zygotic.sortPair b a := by
  unfold Zygotic.sortPair
  split_ifs with h1 h2 h2
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · exact absurd (le_of_lt (lt_of_not_ge h2)) h1

/-- Four times the coefficient of a genotype in `e_x e_y` equals that in `e_y e_x`. -/
theorem count_comm (n : ℕ) (x y z : Fin (Zygotic.dim n)) :
    Zygotic.count n x y z = Zygotic.count n y x z := by
  simp only [Zygotic.count, List.filter_cons, List.filter_nil]
  simp only [sortPair_comm (Zygotic.genotype n y).1 (Zygotic.genotype n x).1,
    sortPair_comm (Zygotic.genotype n y).1 (Zygotic.genotype n x).2,
    sortPair_comm (Zygotic.genotype n y).2 (Zygotic.genotype n x).1,
    sortPair_comm (Zygotic.genotype n y).2 (Zygotic.genotype n x).2]
  split_ifs <;> simp

/-- For every `n` and every field `F` in which `2` is invertible, the zygotic algebra `Z(n)` is
commutative. -/
theorem isCommutative (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    IsCommutative (MendelianZygoticAlgebras n F) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j k => by
    simp only [tensor, Tensor.zygotic, count_comm]

end Catalogue.MendelianZygoticAlgebras
