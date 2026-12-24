import Catalogue.MendelianGameticAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the Mendelian gametic algebras `G(n)` that the record O000253 asserts, over
every field `F` in which `2` is invertible.

* `G(n)` is commutative (`isCommutative`), since `e_i e_j = (e_i + e_j) / 2`.
* `G(n)` is not associative for `n ≥ 2` (`not_isAssociative`), since the coefficient of `e_1` is
  `1/2` in `(e_1 e_1) e_2 = (e_1 + e_2) / 2` and `3/4` in `e_1 (e_1 e_2) = (3 e_1 + e_2) / 4`. -/

namespace Catalogue.MendelianGameticAlgebras

open OpenTanuki Properties Nonassoc

/-- For every `n` and every field `F` in which `2` is invertible, the gametic algebra `G(n)` is
commutative. -/
theorem isCommutative (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    IsCommutative (MendelianGameticAlgebras n F) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j k => by
    simp only [Tensor.gametic]
    ring

/-- For every `n ≥ 2` and every field `F` in which `2` is invertible, `G(n)` is not associative:
the coefficient of `e_1` is `1/2` in `(e_1 e_1) e_2` and `3/4` in `e_1 (e_1 e_2)`. -/
theorem not_isAssociative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] [Invertible (2 : F)] :
    ¬IsAssociative (MendelianGameticAlgebras n F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  refine not_isAssociative_of_tensor 0 0 1 0 fun h => h2 ?_
  have h0 : ∀ x : Fin m, (0 : Fin (m + 2)) ≠ x.succ.succ := fun x => (Fin.succ_ne_zero _).symm
  have h1 : ∀ x : Fin m, (x.succ.succ : Fin (m + 2)) ≠ 1 := fun x => Fin.succ_succ_ne_one x
  simp [Tensor.gametic, Fin.sum_univ_succ, h0, h1] at h
  exact h

end Catalogue.MendelianGameticAlgebras
