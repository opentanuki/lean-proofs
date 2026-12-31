import Catalogue.CliffordAlgebras
import Catalogue.SplitQuaternions
import Catalogue.Properties.SplitQuaternions
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds

/-! The signed permutation `e_1 ↦ j`, `e_2 ↦ i`, `e_1 e_2 ↦ -k` carries the structure constants of
the split quaternions to those of `Cl_{1,1}`, so the two products have the same tensor rank. Over a
field of characteristic other than `2` the split quaternions are simple of dimension `4`, and the
Alder-Strassen bound gives tensor rank at least `7`. -/

namespace CliffordAlgebras.R013497
open OpenTanuki Catalogue Module

/-- The structure constants of `Cl_{1,1}` in the basis of blades `1, e_1, e_2, e_1 e_2`. -/
def clTable : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]]

/-- The structure constants of the split quaternions in the basis `1, i, j, k`. -/
def sqTable : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]]

/-- The signed permutation of the coordinates. -/
def perm (R : Type) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, -1]

theorem perm_mul_perm (R : Type) [CommRing R] : perm R * perm R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perm, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The structure constants of `Cl_{p,q}` over a commutative ring are the casts of the integer
ones. -/
theorem tensor_cast (p q : ℕ) (R : Type) [CommRing R] :
    CliffordAlgebras.tensor p q R =
      fun a b c => ((CliffordAlgebras.tensor p q ℤ a b c : ℤ) : R) := by
  funext a b c
  simp only [CliffordAlgebras.tensor, CliffordAlgebras.sign]
  split_ifs <;> simp

theorem cl_eq (R : Type) [CommRing R] :
    CliffordAlgebras.tensor 1 1 R = fun a b c => ((clTable a b c : ℤ) : R) := by
  have h : ∀ a b c, CliffordAlgebras.tensor 1 1 ℤ a b c = clTable a b c := by decide +kernel
  rw [tensor_cast]
  funext a b c
  rw [h]

theorem sq_eq (R : Type) [CommRing R] :
    structureTensor (SplitQuaternions.basis R) = fun a b c => ((sqTable a b c : ℤ) : R) := by
  funext i j k
  rw [structureTensor_apply, SplitQuaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [QuaternionAlgebra.basisOneIJK, sqTable]

theorem cl_eq_transform (R : Type) [CommRing R] :
    (fun a b c => ((clTable a b c : ℤ) : R) : Tensor 4 4 4 R) =
      Tensor.transform (fun a b c => ((sqTable a b c : ℤ) : R) : Tensor 4 4 4 R) (perm R) (perm R)
        (perm R) := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Tensor.transform_apply, Fin.sum_univ_succ, perm, clTable, sqTable]

theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    7 ≤ OpenTanuki.bilinearRank (Catalogue.cliffordProduct 1 1 R) := by
  have hSQ : 2 * 4 - 1 ≤ bilinearRank (splitQuaternionMultiplication R) := by
    have : IsSimpleRing (SplitQuaternions R) := Catalogue.SplitQuaternions.isSimple hchar2
    have h := algebraRank_alderStrassen_simple R (SplitQuaternions R)
    rw [finrank_eq_of_basis (Catalogue.SplitQuaternions.basis R)] at h
    exact h
  change _ ≤ algebraRank R (SplitQuaternions R) at hSQ
  rw [algebraRank_eq (SplitQuaternions.basis R), sq_eq] at hSQ
  change 7 ≤ algebraRank R (StructAlg R (CliffordAlgebras.tensor 1 1 R))
  rw [OpenTanuki.Phase1.algebraRank_structAlg, cl_eq, cl_eq_transform,
    tensorRank_transform_eq _ _ _ _ (perm R) (perm R) (perm R) (perm_mul_perm R) (perm_mul_perm R)
      (perm_mul_perm R)]
  exact hSQ

end CliffordAlgebras.R013497