import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Basic.Complex.Basic
import Catalogue.VerlindeFusionAlgebrasA1
import Catalogue.Properties.VerlindeFusionAlgebrasA1
import Catalogue.Properties.Support.StructAlgRings
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Standard.Strassen
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening

/-! The border rank is at least the dimension, since multiplying by the unit gives an identity slice, and at most the tensor rank. The following determines the tensor rank. Over the complex numbers, multiplication in the Verlinde fusion algebra `V_k(sl_2)` has tensor
rank `k + 1`. The identity `V_0` gives an injective slice, so the rank is at least the dimension
`k + 1`. The algebra is commutative and associative, and it is reduced: the coefficient of `V_0`
in `V_i V_j` is `δ_ij` and the fusion coefficients are real, so the coefficient of `V_0` in `x x̄`
is `∑ |x_i|²`; for a nilpotent `x` the element `a = x x̄` is nilpotent and fixed by conjugation,
and `b² = 0` with `b̄ = b` forces `b = 0`, so `a = 0` and then `x = 0`. A reduced finite-dimensional
commutative algebra is semisimple, hence a product of copies of `ℂ` by Wedderburn's theorem, and
its rank is at most its dimension. -/

namespace VerlindeFusionAlgebrasA1.R004609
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

/-- The coefficient of `V_0` in `V_i V_j` is `δ_ij`. -/
theorem verl_T0 (k : ℕ) (i j : Fin (k + 1)) :
    VerlindeFusionAlgebrasA1.tensor k ℂ i j 0 = if i = j then 1 else 0 := by
  rw [VerlindeFusionAlgebrasA1.tensor_eq]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff]
  unfold VerlindeFusionAlgebrasA1.Adm
  have := i.2
  have := j.2
  simp only [Fin.val_zero]
  omega

/-- The fusion coefficients are real. -/
theorem verl_real (k : ℕ) (i j l : Fin (k + 1)) :
    starRingEnd ℂ (VerlindeFusionAlgebrasA1.tensor k ℂ i j l) =
      VerlindeFusionAlgebrasA1.tensor k ℂ i j l := by
  rw [VerlindeFusionAlgebrasA1.tensor_eq]
  split_ifs <;> simp

/-- The coefficient of `V_0` in `xy` is `∑ x_i y_i`. -/
theorem verl_coord0 (k : ℕ) (x y : VerlindeFusionAlgebrasA1 k ℂ) :
    (x * y) 0 = ∑ i, x i * y i := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [verl_T0]
  · intro j _ hj
    simp [verl_T0, Ne.symm hj]
  · simp

/-- Complex conjugation of the coordinates. -/
def cj (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) : VerlindeFusionAlgebrasA1 k ℂ :=
  fun i => starRingEnd ℂ (x i)

theorem cj_mul (k : ℕ) (x y : VerlindeFusionAlgebrasA1 k ℂ) : cj k (x * y) = cj k x * cj k y := by
  funext l
  simp only [cj, StructAlg.mul_apply, map_sum, map_mul, verl_real]

theorem cj_cj (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) : cj k (cj k x) = x := by
  funext l
  simp [cj]

/-- If the coefficient of `V_0` in `x x̄` vanishes, then `x = 0`. -/
theorem eq_zero_of_coord0 (k : ℕ) (x : VerlindeFusionAlgebrasA1 k ℂ) (h : (x * cj k x) 0 = 0) :
    x = 0 := by
  rw [verl_coord0] at h
  simp only [cj, Complex.mul_conj] at h
  have h' : (∑ i, Complex.normSq (x i) : ℝ) = 0 := by exact_mod_cast h
  have h'' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp h'
  funext i
  exact Complex.normSq_eq_zero.mp (h'' i (Finset.mem_univ i))

theorem verl_reduced (k : ℕ) : IsReduced (VerlindeFusionAlgebrasA1 k ℂ) := by
  have hcomm : ∀ x y : VerlindeFusionAlgebrasA1 k ℂ, x * y = y * x :=
    Properties.isCommutative_iff.1 (VerlindeFusionAlgebrasA1.isCommutative k ℂ)
  have cj_pow : ∀ (b : VerlindeFusionAlgebrasA1 k ℂ) (j : ℕ), cj k (b ^ (j + 1)) = cj k b ^ (j + 1) := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, cj_mul, ih, ← pow_succ]
  have key : ∀ m (b : VerlindeFusionAlgebrasA1 k ℂ), cj k b = b → b ^ (2 ^ m) = 0 → b = 0 := by
    intro m
    induction m with
    | zero => intro b _ hb; simpa using hb
    | succ m ih =>
      intro b hb hz
      apply ih b hb
      obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = j + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
      have hc : cj k (b ^ (2 ^ m)) = b ^ (2 ^ m) := by rw [hj, cj_pow, hb]
      refine eq_zero_of_coord0 k _ ?_
      rw [hc, ← pow_add, ← two_mul, ← pow_succ', hz]
      rfl
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have ha : cj k (x * cj k x) = x * cj k x := by rw [cj_mul, cj_cj, hcomm]
  have hpow : (x * cj k x) ^ n = 0 := by
    have hc : Commute x (cj k x) := hcomm x (cj k x)
    rw [hc.mul_pow, hn, zero_mul]
  have hz := key n _ ha (pow_eq_zero_of_le (Nat.lt_two_pow_self).le hpow)
  exact eq_zero_of_coord0 k x (by rw [hz]; rfl)

theorem rank_main (k : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.verlindeA1FusionMultiplication k ℂ) = (k + 1) := by
  have hcomm : ∀ x y : VerlindeFusionAlgebrasA1 k ℂ, x * y = y * x :=
    Properties.isCommutative_iff.1 (VerlindeFusionAlgebrasA1.isCommutative k ℂ)
  let _ : CommRing (VerlindeFusionAlgebrasA1 k ℂ) :=
    { (inferInstance : Ring (VerlindeFusionAlgebrasA1 k ℂ)) with mul_comm := hcomm }
  have _ : IsReduced (VerlindeFusionAlgebrasA1 k ℂ) := verl_reduced k
  have _ : IsArtinianRing (VerlindeFusionAlgebrasA1 k ℂ) := IsArtinianRing.of_finite ℂ _
  have _ : IsSemisimpleRing (VerlindeFusionAlgebrasA1 k ℂ) :=
    IsArtinianRing.isSemisimpleRing_of_isReduced _
  have hdim : finrank ℂ (VerlindeFusionAlgebrasA1 k ℂ) = k + 1 :=
    finrank_eq_of_basis (VerlindeFusionAlgebrasA1.basis k ℂ)
  apply le_antisymm
  · exact (algebraRank_le_finrank_of_comm (VerlindeFusionAlgebrasA1 k ℂ)).trans hdim.le
  · have h := finrank_le_bilinearRank_of_injective_apply (verlindeA1FusionMultiplication k ℂ) 1
      (fun y z hyz => by
        have h1 : (1 : VerlindeFusionAlgebrasA1 k ℂ) * y = 1 * z := hyz
        simpa using h1)
    rw [hdim] at h
    exact h


/-- A unital algebra of dimension `d` has border rank at least `d`: multiplying by the unit gives an
identity slice of the structure tensor. -/
theorem le_bilinearBorderRank_of_unit {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A] {d : ℕ}
    (b : Basis (Fin d) ℂ A) : d ≤ OpenTanuki.bilinearBorderRank (LinearMap.mul ℂ A) := by
  rw [OpenTanuki.bilinearBorderRank_mul_eq b]
  let c : Matrix (Fin 1) (Fin d) ℂ := fun _ j => b.repr 1 j
  have hT : ∀ i o, Tensor.mapSecond c (structureTensor b) i 0 o = if i = o then 1 else 0 := by
    intro i o
    simp only [Tensor.mapSecond, c, structureTensor_apply]
    have h1 : b i * 1 = ∑ j, b.repr 1 j • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    have h2 := congrArg (fun x => b.repr x o) h1
    simp only [mul_one, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at h2
    rw [← h2]
  have hsel := le_borderRank_of_selection_first (Tensor.mapSecond c (structureTensor b))
    (fun i => (0, i)) (fun i i' => by rw [hT])
  exact hsel.trans (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _))

theorem main (k : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.verlindeA1FusionMultiplication k ℂ) = (k + 1) := by
  refine le_antisymm ((OpenTanuki.bilinearBorderRank_le_bilinearRank _).trans (rank_main k).le) ?_
  exact le_bilinearBorderRank_of_unit (VerlindeFusionAlgebrasA1.basis k ℂ)

end VerlindeFusionAlgebrasA1.R004609