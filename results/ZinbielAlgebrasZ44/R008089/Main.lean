import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ44

/-! Over every field `F` and for every `α ∈ F`, multiplication in the Zinbiel algebra `Z⁴₄(α)` has
tensor rank at least `2`. The products `e_1 e_1 = e_3` and `e_1 e_2 = e_4` are two basis vectors, so
the values of multiplication span a space of dimension at least two. -/

namespace ZinbielAlgebrasZ44.R008089

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `Z⁴₄(α)` has tensor rank at least
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    2 ≤ bilinearRank (zinbielZ44Multiplication F α) := by
  let b := Catalogue.ZinbielAlgebrasZ44.basis F α
  have hmul (i j : Fin 4) : (b i * b j : ZinbielAlgebrasZ44 F α) =
      fun k => ZinbielAlgebrasZ44.tensor α i j k :=
    funext fun k => StructAlg.basis_mul_basis_apply i j k
  have h := card_le_bilinearRank_of_basis_values b (zinbielZ44Multiplication F α) {2, 3}
    fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · refine ⟨b 0, b 0, ?_⟩
        rw [zinbielZ44Multiplication, LinearMap.mul_apply', hmul]
        funext c
        simp only [b, Catalogue.ZinbielAlgebrasZ44.basis, StructAlg.basis_apply]
        fin_cases c <;> simp [ZinbielAlgebrasZ44.tensor]
      · refine ⟨b 0, b 1, ?_⟩
        rw [zinbielZ44Multiplication, LinearMap.mul_apply', hmul]
        funext c
        simp only [b, Catalogue.ZinbielAlgebrasZ44.basis, StructAlg.basis_apply]
        fin_cases c <;> simp [ZinbielAlgebrasZ44.tensor]
  simpa using h

end ZinbielAlgebrasZ44.R008089
