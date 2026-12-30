import Catalogue.CyclicGroupAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Standard.Strassen
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

namespace CyclicGroupAlgebras.R021921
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

/-- In a unital algebra the products `1 · e_a = e_a` make the outputs linearly independent, so
every program needs at least the dimension in products. -/
theorem finrank_le_multiplicativeComplexity_mul (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    finrank F A ≤ StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  classical
  let b := Module.finBasis F A
  rw [multiplicativeComplexity_bilinearPolynomials b b b]
  refine Tensor.le_multiplicativeComplexity_of_linearIndependent _ id ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have he := congrArg (MvPolynomial.aeval (Fin.append (b.repr 1) (Pi.single a (1 : F)))) hg
  simp only [map_sum, map_smul, Tensor.aeval_bilinearPolynomial, map_zero, id] at he
  have hev : ∀ o, Tensor.eval (fun i j o => algebraMap F F (bilinearTensor b b b (LinearMap.mul F A) i j o))
      (b.repr 1) (Pi.single a 1) o = if o = a then 1 else 0 := by
    intro o
    have h1 : ∑ i, b.repr (b i * b a) o * b.repr 1 i = b.repr (b a) o := by
      conv_rhs => rw [← one_mul (b a), ← b.sum_repr 1, Finset.sum_mul]
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    simp only [Tensor.eval, bilinearTensor, Algebra.algebraMap_self, RingHom.id_apply,
      LinearMap.mul_apply', Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, h1, Basis.repr_self, Finsupp.single_apply]
    by_cases h : o = a
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [hev, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at he
  exact he


theorem main (n : ℕ) [NeZero n] :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.cyclicConvolution n ℂ)) = (n) := by
  have : NeZero (Nat.card (Multiplicative (Fin n)) : ℂ) := ⟨by simp [NeZero.ne n]⟩
  have hdim := finrank_eq_of_basis (CyclicGroupAlgebras.basis n ℂ)
  apply le_antisymm
  · refine (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans ?_
    exact (algebraRank_le_finrank_of_comm (CyclicGroupAlgebras n ℂ)).trans hdim.le
  · have h := finrank_le_multiplicativeComplexity_mul ℂ (CyclicGroupAlgebras n ℂ)
    exact le_trans (by simp [hdim]) (h.trans
      (multiplicativeComplexity_le_quadraticComplexity_bilinearPolynomials _))

end CyclicGroupAlgebras.R021921