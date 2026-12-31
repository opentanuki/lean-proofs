import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.SymmetricGroups
import OpenTanuki.Tensor.SparseDecomposition
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard

namespace GroupAlgebras.R004185
open OpenTanuki Catalogue

/-- The elements of `S_3` in a fixed order. -/
def ofIdx : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The position of an element of `S_3` in that order. -/
def toIdx (g : Equiv.Perm (Fin 3)) : Fin 6 :=
  if g = ofIdx 0 then 0 else if g = ofIdx 1 then 1 else if g = ofIdx 2 then 2 else
    if g = ofIdx 3 then 3 else if g = ofIdx 4 then 4 else 5

/-- A numbering of `S_3`. -/
def eS3 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := toIdx
  invFun := ofIdx
  left_inv := by
    show ∀ g, ofIdx (toIdx g) = g
    decide
  right_inv := by
    show ∀ i, toIdx (ofIdx i) = i
    decide

/-- The integer multiplication table of `S_3`. -/
abbrev cT : Fin 6 → Fin 6 → Fin 6 → ℤ := Structures.tableTensor ℤ eS3

theorem hcast (F : Type*) [CommRing F] (i j k : Fin 6) :
    structureTensor (Structures.MagmaAlgebra.basis F (Equiv.Perm (Fin 3)) eS3) i j k = (cT i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cT]
  split_ifs <;> simp

theorem rank_bridge_basis {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}
    (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem coefficient_append_int {ι : Type} [DecidableEq ι] (xs ys : List (ι × ℤ)) (i : ι) :
    SparseDecomposition.coefficient (xs ++ ys) i =
      SparseDecomposition.coefficient xs i + SparseDecomposition.coefficient ys i := by
  simp only [SparseDecomposition.coefficient, List.map_append, List.sum_append]

theorem coefficient_map_mul_int {ι : Type} [DecidableEq ι] (q : ℤ) (xs : List (ι × ℤ)) (i : ι) :
    SparseDecomposition.coefficient (xs.map fun e => (e.1, q * e.2)) i =
      q * SparseDecomposition.coefficient xs i := by
  induction xs with
  | nil => simp [SparseDecomposition.coefficient]
  | cons x xs ih =>
    simp only [SparseDecomposition.coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

open SparseDecomposition in
/-- An integer decomposition of `D T + q E` bounds the tensor rank of `T` over every commutative
ring in which `q` vanishes and `D` is a unit. -/
theorem tensorRank_le_of_check_mod {m n k : ℕ} (T : Tensor m n k ℤ) (D q : ℤ)
    (err : Fin m → Slice n k ℤ) (terms : List (Term m n k ℤ))
    (h : check terms (fun i => StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
      (err i).map fun e => (e.1, q * e.2)) = true)
    (S : Type) [CommRing S] (hq : (q : S) = 0) (hD : IsUnit (D : S)) :
    tensorRank (fun i j o => (T i j o : S)) ≤ terms.length := by
  have d := ((ofCheck terms _ h).map (Int.castRingHom S)).smul (hD.unit⁻¹ : Sˣ).val
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o => (Int.castRingHom S) (toTensor (fun i =>
      StructuredMatMul.denseSlices (fun i j o => D * T i j o) i ++
        (err i).map fun e => (e.1, q * e.2)) i j o)) = fun i j o => (T i j o : S) := by
    funext i j o
    have hd : coefficient (StructuredMatMul.denseSlices (fun i j o => D * T i j o) i) (j, o) =
        D * T i j o :=
      congrFun (congrFun (congrFun (StructuredMatMul.toTensor_denseSlices
        (fun i j o => D * T i j o)) i) j) o
    simp only [toTensor, coefficient_append_int, coefficient_map_mul_int, hd, Pi.smul_apply,
      smul_eq_mul, eq_intCast, Int.cast_add, Int.cast_mul, hq, zero_mul, add_zero, ← mul_assoc]
    rw [show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
  exact tensorRank_le (hT ▸ d)

def terms : List (SparseDecomposition.Term 6 6 6 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, -1), (1, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(2, -1), (3, 1), (4, 1), (5, -1)], [(2, -1), (3, 1), (4, 1), (5, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(2, -1), (3, -1), (4, -1), (5, -1)], [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(0, -1), (1, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(2, 1), (3, -1), (4, 1), (5, -1)], [(2, 1), (3, -1), (4, 1), (5, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(2, 1), (3, 1), (4, -1), (5, -1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, 1), (5, -1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(2, -1), (3, 1), (4, 1), (5, -1)]⟩,
  ⟨[(2, -1), (3, 1), (4, 1), (5, -1)], [(2, 1), (3, -1), (4, 1), (5, -1)], [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(2, 1), (3, -1), (4, 1), (5, -1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(2, 1), (3, -1), (4, 1), (5, -1)]⟩,
  ⟨[(2, 1), (3, -1), (4, 1), (5, -1)], [(2, -1), (3, 1), (4, 1), (5, -1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, -1)]⟩,
  ⟨[(2, -1), (3, -1), (4, -1), (5, -1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], [(0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(2, 1), (3, 1), (4, -1), (5, -1)], [(0, 1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, -1)]⟩
]

def err : Fin 6 → SparseDecomposition.Slice 6 6 ℤ := ![[((0, 0), -1), ((1, 1), -1), ((2, 2), 1), ((3, 3), 1), ((4, 4), 1), ((5, 5), 1)],
  [((0, 1), -1), ((1, 0), -1), ((2, 5), 1), ((3, 4), 1), ((4, 3), 1), ((5, 2), 1)],
  [((0, 2), 1), ((1, 4), 1), ((2, 0), 1), ((2, 4), 2), ((2, 5), 2), ((3, 4), 2), ((3, 5), -1), ((4, 1), 1), ((4, 2), 2), ((4, 3), 2), ((5, 2), 2), ((5, 3), -1)],
  [((0, 3), 1), ((1, 5), 1), ((2, 4), -1), ((2, 5), 2), ((3, 0), 1), ((3, 4), 2), ((3, 5), 2), ((4, 2), -1), ((4, 3), 2), ((5, 1), 1), ((5, 2), 2), ((5, 3), 2)],
  [((0, 4), 1), ((1, 2), 1), ((2, 2), 2), ((2, 3), -1), ((3, 1), 1), ((3, 2), 2), ((3, 3), 2), ((4, 4), 2), ((4, 5), -1), ((5, 0), 1), ((5, 4), 2), ((5, 5), 2)],
  [((0, 5), 1), ((1, 3), 1), ((2, 1), 1), ((2, 2), 2), ((2, 3), 2), ((3, 2), -1), ((3, 3), 2), ((4, 0), 1), ((4, 4), 2), ((4, 5), 2), ((5, 4), -1), ((5, 5), 2)]]

/-- Twelve products, one for each nonzero structure constant of the path basis of `F_3[S_3]`, with the
idempotents `-(1 ± s)` for a transposition `s` and the arrows cut from `c - 1` for a `3`-cycle `c`. -/
theorem rank_le (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.bilinearRank (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 3) R) ≤ 12 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP R 3 := charP_of_card_eq_prime hcard
  unfold Catalogue.groupAlgebraMultiplication
  rw [rank_bridge_basis (Structures.MagmaAlgebra.basis R (Equiv.Perm (Fin 3)) eS3) cT (hcast R)]
  exact (tensorRank_le_of_check_mod cT 1 3 err terms (by decide +kernel) R
    (by exact_mod_cast CharP.cast_eq_zero R 3) (by simp)).trans (by decide)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 3) R)) ≤ 12 := by
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (Catalogue.groupAlgebraMultiplication (Catalogue.SymmetricGroups 3) R)).trans (rank_le R hcard)

end GroupAlgebras.R004185