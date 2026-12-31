import Catalogue.HammingSchemeBoseMesnerAlgebras
import Catalogue.Properties.HammingSchemeBoseMesnerAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Strassen
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a quadratic algorithm for the multiplication of the Bose–Mesner
algebra of the Hamming scheme `H(n, q)` needs exactly `n + 1` products. The algebra is commutative
and semisimple of dimension `n + 1`, so over an algebraically closed field it is isomorphic to
`ℂ^(n+1)`: its multiplication has tensor rank at most `n + 1`, and the Alder–Strassen bound for
products of simple algebras gives at least `n + 1` products. -/

namespace HammingSchemeBoseMesnerAlgebras.R004437
open OpenTanuki Catalogue Module

/-- In a product of matrix algebras that is isomorphic to a commutative algebra, every factor has
size one. -/
theorem sizes_eq_one {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A] {t : ℕ}
    {d : Fin t → ℕ} (hd : ∀ i, NeZero (d i))
    (e : A ≃ₐ[F] (∀ i, Matrix (Fin (d i)) (Fin (d i)) F)) (i : Fin t) : d i = 1 := by
  have h0 := (hd i).ne
  by_contra hne
  have h2 : 1 < d i := by omega
  let a0 : Fin (d i) := ⟨0, by omega⟩
  let a1 : Fin (d i) := ⟨1, h2⟩
  let X : ∀ j, Matrix (Fin (d j)) (Fin (d j)) F := Pi.single i (Matrix.single a0 a1 1)
  let Y : ∀ j, Matrix (Fin (d j)) (Fin (d j)) F := Pi.single i (Matrix.single a1 a0 1)
  have hcomm : X * Y = Y * X := by
    have h : e (e.symm X * e.symm Y) = e (e.symm Y * e.symm X) := by rw [mul_comm]
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using h
  have h := congrFun (congrFun (congrFun hcomm i) a0) a0
  have hne' : a1 ≠ a0 := by
    intro h'
    have := congrArg Fin.val h'
    simp [a0, a1] at this
  simp only [Pi.mul_apply, X, Y, Pi.single_eq_same, Matrix.single_mul_single_same, mul_one] at h
  rw [Matrix.single_apply_same, Matrix.single_apply_of_row_ne hne'] at h
  exact one_ne_zero h

/-- A commutative semisimple algebra over an algebraically closed field needs exactly its
dimension in products in a quadratic algorithm for its multiplication. -/
theorem quadraticComplexity_comm_semisimple (F : Type) [Field F] [IsAlgClosed F] (A : Type)
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsSemisimpleRing A] :
    OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul F A)) = finrank F A := by
  obtain ⟨t, d, hd, ⟨e⟩, -, hup⟩ := algebraRank_wedderburn_isAlgClosed F A
  have hd1 := sizes_eq_one hd e
  have hdim : finrank F A = t := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix, hd1]
  suffices hq : OpenTanuki.StraightLine.quadraticComplexity
      (OpenTanuki.bilinearPolynomials (LinearMap.mul F A)) = t by
    rw [hq, hdim]
  apply le_antisymm
  · refine (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans ?_
    change algebraRank F A ≤ t
    refine hup.trans ?_
    have h1 : ∀ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) ≤ 1 := by
      intro i
      rw [hd1 i]
      simpa using tensorRank_matMul_two_pow_le (R := F) 0
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp
  · apply le_quadraticComplexity_of_forall
    intro r h
    have hs := QuadraticAlgorithmWithin.sum_simple_le F
      (fun i => Matrix (Fin (d i)) (Fin (d i)) F) (h.congr_mul e)
    have hsum : (∑ i, (2 * finrank F (Matrix (Fin (d i)) (Fin (d i)) F) - 1)) = t := by
      simp [Module.finrank_matrix, hd1]
    omega

theorem main (n q : ℕ) (hq : 2 ≤ q) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.hammingBoseMesnerMultiplication n q hq ℂ)) = (n + 1) := by
  have : IsSemisimpleRing (HammingSchemeBoseMesnerAlgebras n q hq ℂ) :=
    Catalogue.HammingSchemeBoseMesnerAlgebras.isSemisimple n q hq ℂ
  have h := quadraticComplexity_comm_semisimple ℂ (HammingSchemeBoseMesnerAlgebras n q hq ℂ)
  have hd : finrank ℂ (HammingSchemeBoseMesnerAlgebras n q hq ℂ) = n + 1 := by
    rw [Module.finrank_eq_card_basis (HammingSchemeBoseMesnerAlgebras.basis n q hq ℂ),
      Fintype.card_fin]
  exact h.trans hd

end HammingSchemeBoseMesnerAlgebras.R004437