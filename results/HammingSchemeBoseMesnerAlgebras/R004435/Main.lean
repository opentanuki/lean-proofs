import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Standard.Strassen
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Over the complex numbers, multiplication in the Bose–Mesner algebra `𝒜(H(n, q))` of the Hamming
scheme has tensor rank `n + 1`. The identity `A_0` gives an injective slice, so the rank is at
least the dimension `n + 1`. The algebra is commutative and semisimple, so by Wedderburn's theorem
it is a product of `n + 1` copies of `ℂ`, and its rank is at most its dimension. -/

namespace HammingSchemeBoseMesnerAlgebras.R004435
open OpenTanuki Catalogue Module

/-- In a commutative algebra isomorphic to a product of matrix algebras, every block has size
one: two matrix units `E_01` and `E_10` of a block of size at least two do not commute. -/
theorem blocks_eq_one {A : Type*} [CommRing A] [Algebra ℂ A] {t : ℕ} {d : Fin t → ℕ}
    (e : A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) (i : Fin t) (hd : NeZero (d i)) :
    d i = 1 := by
  by_contra h
  have h2 : 2 ≤ d i := by have := hd.ne; omega
  let a : Fin (d i) := ⟨0, by omega⟩
  let b : Fin (d i) := ⟨1, by omega⟩
  let X : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ := Pi.single i (Matrix.single a b 1)
  let Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ := Pi.single i (Matrix.single b a 1)
  have hc : X * Y = Y * X := by
    have := congrArg e (mul_comm (e.symm X) (e.symm Y))
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using this
  have hi := congrFun (congrFun (congrFun hc i) a) a
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  simp [X, Y, Pi.mul_apply, hab] at hi

/-- A commutative semisimple finite-dimensional algebra over `ℂ` has multiplication rank at most
its dimension. -/
theorem algebraRank_le_finrank_of_comm (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    [IsSemisimpleRing A] : algebraRank ℂ A ≤ finrank ℂ A := by
  obtain ⟨t, d, hd, ⟨e⟩, -, hle⟩ := algebraRank_wedderburn_isAlgClosed ℂ A
  have h1 : ∀ i, d i = 1 := fun i => blocks_eq_one e i (hd i)
  have hdim : finrank ℂ A = t := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [h1, Module.finrank_matrix]
  refine hle.trans ?_
  rw [hdim]
  calc ∑ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ ℂ) ≤ ∑ _i : Fin t, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h1 i]
        simpa using tensorRank_matMul_two_pow_le (R := ℂ) 0
    _ = t := by simp

theorem main (n q : ℕ) (hq : 2 ≤ q) :
    OpenTanuki.bilinearRank (Catalogue.hammingBoseMesnerMultiplication n q hq ℂ) = (n + 1) := by
  have _ : IsSemisimpleRing (HammingSchemeBoseMesnerAlgebras n q hq ℂ) :=
    HammingSchemeBoseMesnerAlgebras.isSemisimple n q hq ℂ
  have hdim : finrank ℂ (HammingSchemeBoseMesnerAlgebras n q hq ℂ) = n + 1 :=
    finrank_eq_of_basis (HammingSchemeBoseMesnerAlgebras.basis n q hq ℂ)
  apply le_antisymm
  · exact (algebraRank_le_finrank_of_comm (HammingSchemeBoseMesnerAlgebras n q hq ℂ)).trans hdim.le
  · have h := finrank_le_bilinearRank_of_injective_apply (hammingBoseMesnerMultiplication n q hq ℂ) 1
      (fun y z hyz => by
        have h1 : (1 : HammingSchemeBoseMesnerAlgebras n q hq ℂ) * y = 1 * z := hyz
        simpa using h1)
    rw [hdim] at h
    exact h

end HammingSchemeBoseMesnerAlgebras.R004435