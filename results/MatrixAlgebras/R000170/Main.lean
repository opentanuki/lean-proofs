import Catalogue.Maps.ToeplitzMatrixVectorProduct
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.BaseChange
import Mathlib.LinearAlgebra.Vandermonde

/-! Over every field `F`, the product of an `m × n` Toeplitz matrix and a vector, `m, n ≥ 1`, has
border rank `m + n - 1`. The output `w_i = ∑_j t_{i+n-1-j} v_j` is the coefficient of `x^{i+n-1}` in
`(∑_s t_s x^s)(∑_j v_j x^j)`, so the coefficient tensor at `(s, j, i)` is `1` exactly when
`s = i + n - 1 - j`: it is the coefficient of `x^s` in the monomial `x^{n-1-j} x^i`, whose degree is
less than `m + n - 1`. Over the field `K := F(u)` the `m + n - 1` nodes `u^l` are distinct, so
evaluating both factors at the nodes and interpolating with the inverse Vandermonde matrix gives a
decomposition of length `m + n - 1`, and border rank does not change under the extension from `F` to
`K`. For the lower bound, each `s` is reached at the position `(n - 1 - s, 0)` when `s ≤ n - 1` and at
`(0, s - n + 1)` otherwise, which gives an identity submatrix of size `m + n - 1` in the first
flattening. -/

namespace MatrixAlgebras.R000170
open OpenTanuki Catalogue Polynomial Module

/-- The variable `u` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

/-- Distinct nodes have an invertible Vandermonde matrix. -/
theorem vand_inv (F : Type*) [Field F] {N : ℕ} (v : Fin N → F) (hv : Function.Injective v) :
    ∃ Cv : Matrix (Fin N) (Fin N) F,
      ∀ e' e : Fin N, ∑ l, Cv e' l * v l ^ (e : ℕ) = if e' = e then 1 else 0 := by
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(Matrix.vandermonde v)⁻¹, fun e' e => ?_⟩
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) e') e
  rw [Matrix.mul_apply] at h
  simpa [Matrix.vandermonde_apply, Matrix.one_apply] using h

/-- The powers `u^l`, `l < N`, are distinct in `F(u)`. -/
theorem tF_pow_injective (F : Type*) [Field F] (N : ℕ) :
    Function.Injective (fun l : Fin N => tF F ^ (l : ℕ)) := by
  intro a b h
  simp only [tF, ← map_pow] at h
  have h' := congrArg natDegree (IsFractionRing.injective F[X] (FractionRing F[X]) h)
  simp only [natDegree_X_pow] at h'
  exact Fin.ext h'

/-- The coefficient tensor: the diagonal value `t_s` times `v_j` enters the output `i` when
`s = i + n - 1 - j`. -/
def toepT (m n : ℕ) (F : Type*) [Field F] : Tensor (m + n - 1) n m F :=
  fun s j i => if (s : ℕ) = i + (n - 1) - j then 1 else 0

theorem tensor_eq (R : Type) [Field R] (m n : ℕ) :
    bilinearTensor (Pi.basisFun R (Fin (m + n - 1))) (Pi.basisFun R (Fin n))
      (Pi.basisFun R (Fin m)) (toeplitzMatrixVectorProduct R m n) = toepT m n R := by
  funext s j i
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, toeplitzMatrixVectorProduct,
    LinearMap.mk₂_apply, toepT]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro j' _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem toepT_upper (m n : ℕ) (F : Type*) [Field F] : borderRank (toepT m n F) ≤ m + n - 1 := by
  let K := FractionRing F[X]
  have e : (fun s j i => algebraMap F K (toepT m n F s j i)) = toepT m n K := by
    funext s j i
    simp only [toepT]
    split_ifs <;> simp
  rw [← borderRank_map (L := K), e]
  obtain ⟨Cv, hCv⟩ := vand_inv K _ (tF_pow_injective F (m + n - 1))
  refine borderRank_le_of_decomposition
    { a := fun l s => Cv s l
      b := fun l j => (tF F ^ (l : ℕ)) ^ (n - 1 - (j : ℕ))
      c := fun l i => (tF F ^ (l : ℕ)) ^ (i : ℕ)
      coefficients := fun s j i => ?_ }
  have hlt : (i : ℕ) + (n - 1) - j < m + n - 1 := by have := i.isLt; have := j.isLt; omega
  have e2 : ∀ l : Fin (m + n - 1), Cv s l * (tF F ^ (l : ℕ)) ^ (n - 1 - (j : ℕ)) *
      (tF F ^ (l : ℕ)) ^ (i : ℕ) =
        Cv s l * (tF F ^ (l : ℕ)) ^ ((⟨(i : ℕ) + (n - 1) - j, hlt⟩ : Fin (m + n - 1)) : ℕ) := by
    intro l
    rw [mul_assoc, ← pow_add]
    congr 2
    simp only
    have := j.isLt
    omega
  simp only [e2, toepT]
  have h := hCv s ⟨(i : ℕ) + (n - 1) - j, hlt⟩
  simp only [Fin.ext_iff] at h
  exact h.symm

theorem toepT_lower (m n : ℕ) (F : Type*) [Field F] (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m + n - 1 ≤ borderRank (toepT m n F) := by
  refine le_borderRank_of_selection_first _ (fun s => if h : (s : ℕ) ≤ n - 1 then
      ((⟨n - 1 - s, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin m))
    else ((⟨0, by omega⟩ : Fin n), (⟨(s : ℕ) - (n - 1), by have := s.isLt; omega⟩ : Fin m)))
    fun s s' => ?_
  have key : ∀ a : ℕ, a = (s' : ℕ) →
      ((if (s : ℕ) = a then (1 : F) else 0) = if s = s' then 1 else 0) := by
    intro a ha
    subst ha
    simp [Fin.ext_iff]
  by_cases h : (s' : ℕ) ≤ n - 1
  · simp only [h, ↓reduceDIte, toepT]
    exact key _ (by omega)
  · simp only [h, ↓reduceDIte, toepT]
    exact key _ (by have := s'.isLt; omega)

theorem main (R : Type) [Field R] (m n : ℕ) (h_m : 1 ≤ m) (h_n : 1 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.toeplitzMatrixVectorProduct R m n) = (m + n - 1) := by
  rw [bilinearBorderRank_eq (Pi.basisFun R (Fin (m + n - 1))) (Pi.basisFun R (Fin n))
    (Pi.basisFun R (Fin m)), tensor_eq]
  exact le_antisymm (toepT_upper m n R) (toepT_lower m n R h_m h_n)

end MatrixAlgebras.R000170