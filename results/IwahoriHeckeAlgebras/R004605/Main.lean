import Catalogue.IwahoriHeckeAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.Properties.TruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.SimultaneousProducts
import OpenTanuki.Algebra.SimpleRank
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Tensor.Slices
import OpenTanuki.Tensor.Additivity
import OpenTanuki.Catalogue.Schoolbook

/-! The Iwahori-Hecke algebra `H_3(-1)` of type `A` has tensor rank `10`. The two-dimensional
representation `T_1 ↦ ((-1, 1), (0, -1))`, `T_2 ↦ ((-1, 0), (-1, -1))` and the homomorphism
`T_s ↦ -1 + ε` to `ℂ[ε]/(ε²)` give an isomorphism `H_3(-1) ≅ M_2(ℂ) × ℂ[ε]/(ε²)` with an
integer matrix of determinant `1`. Strassen's seven products and three for `ℂ[ε]/(ε²)` give the
upper bound; for the lower bound, the simple factor contributes `2 · 4 - 1` and the local factor
`2 · 2 - 1`. -/

namespace IwahoriHeckeAlgebras.R004605
open OpenTanuki Catalogue SparseDecomposition Module

theorem h6 : (IwahoriHeckeAlgebras.TypeA.perms 3).length = 6 := by decide +kernel

/-- The basis index `i < 6` of `H_3`. -/
def ix (i : ℕ) (h : i < 6 := by decide) : Fin (IwahoriHeckeAlgebras.TypeA.perms 3).length := ⟨i, h6 ▸ h⟩

/-- The structure constants of `H_3(-1)` as an integer table. -/
def Hz : Tensor (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length ℤ := fun a b c =>
  ((IwahoriHeckeAlgebras.TypeA.structurePoly 3 a b c).mapIdx fun k (t : ℤ) => t * (-1 : ℤ) ^ k).sum

theorem mapIdx_sum_cast (l : List ℤ) : ∀ s : ℕ,
    (((l.mapIdx fun k (t : ℤ) => t * (-1 : ℤ) ^ (k + s)).sum : ℤ) : ℂ) =
      (l.mapIdx fun k (t : ℤ) => (t : ℂ) * (-1 : ℂ) ^ (k + s)).sum := by
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    simp only [List.mapIdx_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    congr 1
    have := ih (s + 1)
    simp only [show ∀ k : ℕ, k + (s + 1) = k + 1 + s from fun k => by omega] at this
    exact this

theorem tensor_cast : IwahoriHeckeAlgebras.TypeA.tensor 3 ℂ (-1 : ℂ) = fun a b c => (Hz a b c : ℂ) := by
  funext a b c
  have := mapIdx_sum_cast (IwahoriHeckeAlgebras.TypeA.structurePoly 3 a b c) 0
  simp only [add_zero] at this
  rw [Hz, this]
  rfl

/-- Ten products: Strassen's seven on the matrix coordinates and three for `ℂ[ε]/(ε²)`. -/
def terms : List (Term (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length (IwahoriHeckeAlgebras.TypeA.perms 3).length ℤ) := [
  ⟨[(ix 0, 2), (ix 1, -2), (ix 2, -2), (ix 3, 1), (ix 4, 1)], [(ix 0, 2), (ix 1, -2), (ix 2, -2), (ix 3, 1), (ix 4, 1)], [(ix 0, -2), (ix 1, -2), (ix 2, -2), (ix 3, -1), (ix 4, -1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -2), (ix 2, -1), (ix 3, 2), (ix 4, 1), (ix 5, -1)], [(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 4, 1)], [(ix 0, 1), (ix 1, 1), (ix 2, 2), (ix 3, 1), (ix 4, 2), (ix 5, 1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 4, 1)], [(ix 0, -1), (ix 1, 1), (ix 2, 2), (ix 3, -2), (ix 4, -1), (ix 5, 1)], [(ix 0, -1), (ix 1, -2), (ix 2, -1), (ix 3, -1), (ix 4, -2), (ix 5, -1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1)], [(ix 0, -1), (ix 2, 1), (ix 3, 1), (ix 5, -1)], [(ix 0, -1), (ix 1, -1), (ix 4, 1), (ix 5, 1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -1), (ix 3, -1), (ix 5, 1)], [(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1)], [(ix 0, 1), (ix 2, 1), (ix 4, -1), (ix 5, -1)]⟩,
  ⟨[(ix 0, -1), (ix 2, 1), (ix 3, 1), (ix 5, -1)], [(ix 0, 1), (ix 1, -1), (ix 3, -1), (ix 5, 1)], [(ix 0, -1), (ix 1, -1), (ix 2, -1), (ix 4, -1)]⟩,
  ⟨[(ix 0, -1), (ix 1, 1), (ix 2, 2), (ix 3, -2), (ix 4, -1), (ix 5, 1)], [(ix 0, 1), (ix 1, -2), (ix 2, -1), (ix 3, 2), (ix 4, 1), (ix 5, -1)], [(ix 0, -1), (ix 1, -1), (ix 2, -1), (ix 3, -1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1), (ix 4, 1), (ix 5, -1)], [(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1), (ix 4, 1), (ix 5, -1)], [(ix 0, 3), (ix 1, 2), (ix 2, 2), (ix 3, 1), (ix 4, 1)]⟩,
  ⟨[(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1), (ix 4, 1), (ix 5, -1)], [(ix 1, 1), (ix 2, 1), (ix 3, -2), (ix 4, -2), (ix 5, 3)], [(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1)]⟩,
  ⟨[(ix 1, 1), (ix 2, 1), (ix 3, -2), (ix 4, -2), (ix 5, 3)], [(ix 0, 1), (ix 1, -1), (ix 2, -1), (ix 3, 1), (ix 4, 1), (ix 5, -1)], [(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1)]⟩
]

theorem checked : check terms (StructuredMatMul.denseSlices fun i j o => 1 * Hz i j o) = true := by
  decide +kernel

theorem length_terms : terms.length = 10 := by
  decide +kernel

theorem upper : OpenTanuki.bilinearRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) ≤ 10 := by
  have h := StructuredMatMul.tensorRank_le_of_check Hz 1 terms checked ℂ (by simp)
  rw [length_terms, ← tensor_cast] at h
  exact (Phase1.algebraRank_structAlg _).trans_le h

theorem structureTensor_truncated (R : Type) [CommRing R] (n : ℕ) (i j k : Fin n) :
    structureTensor (TruncatedPolynomialAlgebras.basis n R) i j k =
      ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : R) := by
  rw [structureTensor_apply]
  simp only [TruncatedPolynomialAlgebras.basis, monicQuotientBasis_apply, ← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [show AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) =
        monicQuotientBasis (Polynomial.X ^ n) n (Polynomial.degree_X_pow_le n)
          (Polynomial.coeff_X_pow_self n) ⟨(i : ℕ) + j, h⟩ by
        rw [monicQuotientBasis_apply], Basis.repr_self, Finsupp.single_apply]
    by_cases hk : (i : ℕ) + j = k
    · simp [hk]
    · simp [hk, Fin.ext_iff]
  · have hz : AdjoinRoot.root (Polynomial.X ^ n : Polynomial R) ^ ((i : ℕ) + j) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [hm, pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]
    have hk : (i : ℕ) + j ≠ k := fun e => h (e ▸ k.isLt)
    simp [hz, hk]

/-- The structure tensor of `M_2 × ℂ[ε]/(ε²)` in the basis of matrix units and `1, ε`. -/
def Sz : Tensor (2 * 2 + 2) (2 * 2 + 2) (2 * 2 + 2) ℤ :=
  (Tensor.matMul 2 2 2 : Tensor (2 * 2) (2 * 2) (2 * 2) ℤ).directSum
    (fun i j k : Fin 2 => if (i : ℕ) + j = k then 1 else 0)

/-- The inverse change of basis, transposed. -/
def Pz : Fin (2 * 2 + 2) → Fin (IwahoriHeckeAlgebras.TypeA.perms 3).length → ℤ := fun i a => (![![-1, -1, -1, -1, 0, 0], ![0, -1, 0, -1, -1, -1], ![0, 0, 1, 1, 1, 1], ![-1, -1, -1, 0, -1, 0], ![3, 2, 2, 1, 1, 0], ![1, 1, 1, 1, 1, 1]] : Fin 6 → Fin 6 → ℤ) i (Fin.cast h6 a)

/-- The isomorphism `H_3(-1) → M_2(ℂ) × ℂ[ε]/(ε²)` in coordinates. -/
def Qz : Fin (2 * 2 + 2) → Fin (IwahoriHeckeAlgebras.TypeA.perms 3).length → ℤ := fun o c => (![![1, -1, -1, 0, 1, 0], ![0, 0, 1, -1, -1, 1], ![0, -1, 0, 1, 1, -1], ![1, -1, -1, 1, 0, 0], ![1, -1, -1, 1, 1, -1], ![0, 1, 1, -2, -2, 3]] : Fin 6 → Fin 6 → ℤ) o (Fin.cast h6 c)

theorem hS : ∀ i j o, Sz i j o = ∑ a, Pz i a * ∑ b, Pz j b * ∑ c, Qz o c * Hz a b c := by
  decide +kernel

theorem lower : 10 ≤ OpenTanuki.bilinearRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) := by
  let bM : Basis (Fin (2 * 2)) ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).reindex finProdFinEquiv
  let bT := TruncatedPolynomialAlgebras.basis 2 ℂ
  have hloc : IsLocalRing (TruncatedPolynomialAlgebras 2 ℂ) :=
    TruncatedPolynomialAlgebras.isLocal (by norm_num) ℂ
  have h1 := algebraRank_alderStrassen_local ℂ (TruncatedPolynomialAlgebras 2 ℂ)
  rw [finrank_eq_of_basis bT] at h1
  have h2 := algebraRank_prod_simple_add_le (F := ℂ) (A := Matrix (Fin 2) (Fin 2) ℂ)
    (B := TruncatedPolynomialAlgebras 2 ℂ)
  rw [finrank_eq_of_basis bM] at h2
  rw [algebraRank_eq (prodBasis bM bT), structureTensor_prod, structureTensor_matrix] at h2
  have hT : structureTensor bT = fun (i j k : Fin 2) => ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : ℂ) := by
    funext i j k
    exact structureTensor_truncated ℂ 2 i j k
  rw [hT] at h2
  have hcast : (Tensor.matMul 2 2 2 : Tensor (2 * 2) (2 * 2) (2 * 2) ℂ).directSum
      (fun i j k : Fin 2 => ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : ℂ)) =
      Tensor.mapFirst (Matrix.of fun i a => (Pz i a : ℂ)) (Tensor.mapSecond (Matrix.of fun i a => (Pz i a : ℂ))
        (Tensor.mapThird (Matrix.of fun o c => (Qz o c : ℂ)) fun a b c => (Hz a b c : ℂ))) := by
    have hm : ∀ a b c, (Tensor.matMul 2 2 2 : Tensor (2 * 2) (2 * 2) (2 * 2) ℂ) a b c =
        ((Tensor.matMul 2 2 2 : Tensor (2 * 2) (2 * 2) (2 * 2) ℤ) a b c : ℂ) :=
      fun a b c => Tensor.matMul_eq_cast 2 2 2 a b c
    funext i j o
    have e := hS i j o
    have e2 : ((Sz i j o : ℤ) : ℂ) = (Tensor.matMul 2 2 2 : Tensor (2 * 2) (2 * 2) (2 * 2) ℂ).directSum
        (fun i j k : Fin 2 => ((if (i : ℕ) + j = k then 1 else 0 : ℤ) : ℂ)) i j o := by
      simp only [Sz]
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        induction o using Fin.addCases <;> simp [Tensor.directSum, hm]
    rw [← e2, e]
    simp only [Tensor.mapFirst, Tensor.mapSecond, Tensor.mapThird, Matrix.of_apply]
    push_cast
    rfl
  rw [hcast] at h2
  have h3 := (tensorRank_mapFirst_le (Matrix.of fun i a => (Pz i a : ℂ)) _).trans
    ((tensorRank_mapSecond_le (Matrix.of fun i a => (Pz i a : ℂ)) _).trans
    (tensorRank_mapThird_le (Matrix.of fun o c => (Qz o c : ℂ)) fun a b c => (Hz a b c : ℂ)))
  have h4 : tensorRank (fun a b c => (Hz a b c : ℂ)) =
      OpenTanuki.bilinearRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) := by
    rw [← tensor_cast]
    exact (Phase1.algebraRank_structAlg _).symm
  omega

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.iwahoriHeckeMultiplicationTypeA 3 ℂ (-1 : ℂ)) = 10 := by
  exact le_antisymm upper lower

end IwahoriHeckeAlgebras.R004605