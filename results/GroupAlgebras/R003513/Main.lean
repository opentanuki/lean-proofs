import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.AlternatingGroups
import OpenTanuki.Tensor.SparseDecomposition
import OpenTanuki.Structures.MagmaAlgebra
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Algebra.Structure
import Mathlib.Algebra.CharP.CharAndCard

namespace GroupAlgebras.R003513
open OpenTanuki Catalogue

/-- The elements of `A_4` in a fixed order: `v t^k` with `v` running through `1, (0 1)(2 3),
(0 2)(1 3), (0 3)(1 2)` and `t := (0 1 2)`. -/
def ofIdxP : Fin 12 → Equiv.Perm (Fin 4) :=
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  ![1, a, b, c, t, a * t, b * t, c * t, t * t, a * (t * t), b * (t * t), c * (t * t)]

theorem ofIdxP_sign : ∀ i, Equiv.Perm.sign (ofIdxP i) = 1 := by decide +kernel

theorem ofIdxP_mem (i : Fin 12) : ofIdxP i ∈ alternatingGroup (Fin 4) :=
  Equiv.Perm.mem_alternatingGroup.mpr (ofIdxP_sign i)

/-- The element of `A_4` at a position. -/
def ofIdx (i : Fin 12) : alternatingGroup (Fin 4) := ⟨ofIdxP i, ofIdxP_mem i⟩

/-- The position of an even permutation of `Fin 4` in that order. -/
def toIdxP (g : Equiv.Perm (Fin 4)) : Fin 12 :=
  if g = ofIdxP 0 then 0 else if g = ofIdxP 1 then 1 else if g = ofIdxP 2 then 2 else
  if g = ofIdxP 3 then 3 else if g = ofIdxP 4 then 4 else if g = ofIdxP 5 then 5 else
  if g = ofIdxP 6 then 6 else if g = ofIdxP 7 then 7 else if g = ofIdxP 8 then 8 else
  if g = ofIdxP 9 then 9 else if g = ofIdxP 10 then 10 else 11

theorem ofIdxP_toIdxP : ∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 → ofIdxP (toIdxP g) = g := by
  decide +kernel

theorem toIdxP_ofIdxP : ∀ i, toIdxP (ofIdxP i) = i := by decide +kernel

/-- A numbering of `A_4`. -/
def eA4 : alternatingGroup (Fin 4) ≃ Fin 12 where
  toFun g := toIdxP g.1
  invFun := ofIdx
  left_inv g := Subtype.ext (ofIdxP_toIdxP g.1 (Equiv.Perm.mem_alternatingGroup.mp g.2))
  right_inv := toIdxP_ofIdxP

/-- The integer multiplication table of `A_4`. -/
abbrev cA : Fin 12 → Fin 12 → Fin 12 → ℤ := Structures.tableTensor ℤ eA4

theorem hcastA (F : Type*) [CommRing F] (i j k : Fin 12) :
    structureTensor (Structures.MagmaAlgebra.basis F (alternatingGroup (Fin 4)) eA4) i j k =
      (cA i j k : F) := by
  rw [Structures.structureTensor_magmaAlgebra_basis]
  simp only [Structures.tableTensor, cA]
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

def terms : List (SparseDecomposition.Term 12 12 12 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(3, 1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 1), (3, 2)], [(0, 1), (1, 2), (2, 1), (3, 2)], [(2, -1), (3, -1)]⟩,
  ⟨[(1, 1), (3, 1)], [(1, 1), (3, 1)], [(0, -1), (1, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 2), (3, 2)], [(0, 1), (1, 1), (2, 2), (3, 2)], [(1, -1), (3, -1)]⟩,
  ⟨[(2, 1), (3, 1)], [(2, 1), (3, 1)], [(0, -1), (2, -1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 2), (3, 4)], [(0, 1), (1, 2), (2, 2), (3, 4)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 3)], [(1, 1), (2, 1), (3, 3)], [(0, -1), (1, -1), (2, -1), (3, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 2)], [(1, 1), (2, 1), (3, 2)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)], [(7, 1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 1), (3, 2)], [(4, 1), (5, 2), (6, 1), (7, 2)], [(6, -1), (7, -1)]⟩,
  ⟨[(1, 1), (3, 1)], [(5, 1), (7, 1)], [(4, -1), (5, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 2), (3, 2)], [(4, 1), (5, 1), (6, 2), (7, 2)], [(5, -1), (7, -1)]⟩,
  ⟨[(2, 1), (3, 1)], [(6, 1), (7, 1)], [(4, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 2), (3, 4)], [(4, 1), (5, 2), (6, 2), (7, 4)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 3)], [(5, 1), (6, 1), (7, 3)], [(4, -1), (5, -1), (6, -1), (7, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 2)], [(5, 1), (6, 1), (7, 2)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], [(8, 1), (9, 1), (10, 1), (11, 1)], [(11, 1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 1), (3, 2)], [(8, 1), (9, 2), (10, 1), (11, 2)], [(10, -1), (11, -1)]⟩,
  ⟨[(1, 1), (3, 1)], [(9, 1), (11, 1)], [(8, -1), (9, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 2), (3, 2)], [(8, 1), (9, 1), (10, 2), (11, 2)], [(9, -1), (11, -1)]⟩,
  ⟨[(2, 1), (3, 1)], [(10, 1), (11, 1)], [(8, -1), (10, -1)]⟩,
  ⟨[(0, 1), (1, 2), (2, 2), (3, 4)], [(8, 1), (9, 2), (10, 2), (11, 4)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 3)], [(9, 1), (10, 1), (11, 3)], [(8, -1), (9, -1), (10, -1), (11, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 2)], [(9, 1), (10, 1), (11, 2)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(7, 1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 1), (7, 2)], [(0, 1), (1, 2), (2, 2), (3, 1)], [(6, -1), (7, -1)]⟩,
  ⟨[(5, 1), (7, 1)], [(1, 1), (2, 1)], [(4, -1), (5, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 2), (7, 2)], [(0, 1), (1, 2), (2, 1), (3, 2)], [(5, -1), (7, -1)]⟩,
  ⟨[(6, 1), (7, 1)], [(1, 1), (3, 1)], [(4, -1), (6, -1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 2), (7, 4)], [(0, 1), (1, 4), (2, 2), (3, 2)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 3)], [(1, 3), (2, 1), (3, 1)], [(4, -1), (5, -1), (6, -1), (7, -1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 2)], [(1, 2), (2, 1), (3, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1), (7, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)], [(11, 1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 1), (7, 2)], [(4, 1), (5, 2), (6, 2), (7, 1)], [(10, -1), (11, -1)]⟩,
  ⟨[(5, 1), (7, 1)], [(5, 1), (6, 1)], [(8, -1), (9, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 2), (7, 2)], [(4, 1), (5, 2), (6, 1), (7, 2)], [(9, -1), (11, -1)]⟩,
  ⟨[(6, 1), (7, 1)], [(5, 1), (7, 1)], [(8, -1), (10, -1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 2), (7, 4)], [(4, 1), (5, 4), (6, 2), (7, 2)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 3)], [(5, 3), (6, 1), (7, 1)], [(8, -1), (9, -1), (10, -1), (11, -1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 2)], [(5, 2), (6, 1), (7, 1)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1), (7, 1)], [(8, 1), (9, 1), (10, 1), (11, 1)], [(3, 1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 1), (7, 2)], [(8, 1), (9, 2), (10, 2), (11, 1)], [(2, -1), (3, -1)]⟩,
  ⟨[(5, 1), (7, 1)], [(9, 1), (10, 1)], [(0, -1), (1, -1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 2), (7, 2)], [(8, 1), (9, 2), (10, 1), (11, 2)], [(1, -1), (3, -1)]⟩,
  ⟨[(6, 1), (7, 1)], [(9, 1), (11, 1)], [(0, -1), (2, -1)]⟩,
  ⟨[(4, 1), (5, 2), (6, 2), (7, 4)], [(8, 1), (9, 4), (10, 2), (11, 2)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 3)], [(9, 3), (10, 1), (11, 1)], [(0, -1), (1, -1), (2, -1), (3, -1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 2)], [(9, 2), (10, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 1), (11, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(11, 1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 1), (11, 2)], [(0, 1), (1, 1), (2, 2), (3, 2)], [(10, -1), (11, -1)]⟩,
  ⟨[(9, 1), (11, 1)], [(2, 1), (3, 1)], [(8, -1), (9, -1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 2), (11, 2)], [(0, 1), (1, 2), (2, 2), (3, 1)], [(9, -1), (11, -1)]⟩,
  ⟨[(10, 1), (11, 1)], [(1, 1), (2, 1)], [(8, -1), (10, -1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 2), (11, 4)], [(0, 1), (1, 2), (2, 4), (3, 2)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 3)], [(1, 1), (2, 3), (3, 1)], [(8, -1), (9, -1), (10, -1), (11, -1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 2)], [(1, 1), (2, 2), (3, 1)], [(8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 1), (11, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)], [(3, 1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 1), (11, 2)], [(4, 1), (5, 1), (6, 2), (7, 2)], [(2, -1), (3, -1)]⟩,
  ⟨[(9, 1), (11, 1)], [(6, 1), (7, 1)], [(0, -1), (1, -1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 2), (11, 2)], [(4, 1), (5, 2), (6, 2), (7, 1)], [(1, -1), (3, -1)]⟩,
  ⟨[(10, 1), (11, 1)], [(5, 1), (6, 1)], [(0, -1), (2, -1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 2), (11, 4)], [(4, 1), (5, 2), (6, 4), (7, 2)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 3)], [(5, 1), (6, 3), (7, 1)], [(0, -1), (1, -1), (2, -1), (3, -1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 2)], [(5, 1), (6, 2), (7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 1), (11, 1)], [(8, 1), (9, 1), (10, 1), (11, 1)], [(7, 1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 1), (11, 2)], [(8, 1), (9, 1), (10, 2), (11, 2)], [(6, -1), (7, -1)]⟩,
  ⟨[(9, 1), (11, 1)], [(10, 1), (11, 1)], [(4, -1), (5, -1)]⟩,
  ⟨[(8, 1), (9, 1), (10, 2), (11, 2)], [(8, 1), (9, 2), (10, 2), (11, 1)], [(5, -1), (7, -1)]⟩,
  ⟨[(10, 1), (11, 1)], [(9, 1), (10, 1)], [(4, -1), (6, -1)]⟩,
  ⟨[(8, 1), (9, 2), (10, 2), (11, 4)], [(8, 1), (9, 2), (10, 4), (11, 2)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 3)], [(9, 1), (10, 3), (11, 1)], [(4, -1), (5, -1), (6, -1), (7, -1)]⟩,
  ⟨[(9, 1), (10, 1), (11, 2)], [(9, 1), (10, 2), (11, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)]⟩
]

def err : Fin 12 → SparseDecomposition.Slice 12 12 ℤ := ![[((1, 0), 1), ((2, 0), 1), ((3, 0), 2), ((3, 1), 1), ((3, 2), 1), ((5, 4), 1), ((6, 4), 1), ((7, 4), 2), ((7, 5), 1), ((7, 6), 1), ((9, 8), 1), ((10, 8), 1), ((11, 8), 2), ((11, 9), 1), ((11, 10), 1)],
  [((0, 0), 1), ((1, 0), 1), ((1, 1), 1), ((2, 0), 2), ((2, 1), 1), ((2, 2), 1), ((3, 0), 3), ((3, 1), 2), ((3, 2), 1), ((3, 3), 1), ((4, 4), 1), ((5, 4), 1), ((5, 5), 1), ((6, 4), 2), ((6, 5), 1), ((6, 6), 1), ((7, 4), 3), ((7, 5), 2), ((7, 6), 1), ((7, 7), 1), ((8, 8), 1), ((9, 8), 1), ((9, 9), 1), ((10, 8), 2), ((10, 9), 1), ((10, 10), 1), ((11, 8), 3), ((11, 9), 2), ((11, 10), 1), ((11, 11), 1)],
  [((0, 0), 1), ((1, 0), 2), ((1, 1), 1), ((1, 2), 1), ((2, 0), 1), ((2, 2), 1), ((3, 0), 3), ((3, 1), 1), ((3, 2), 2), ((3, 3), 1), ((4, 4), 1), ((5, 4), 2), ((5, 5), 1), ((5, 6), 1), ((6, 4), 1), ((6, 6), 1), ((7, 4), 3), ((7, 5), 1), ((7, 6), 2), ((7, 7), 1), ((8, 8), 1), ((9, 8), 2), ((9, 9), 1), ((9, 10), 1), ((10, 8), 1), ((10, 10), 1), ((11, 8), 3), ((11, 9), 1), ((11, 10), 2), ((11, 11), 1)],
  [((0, 0), 2), ((0, 1), 1), ((0, 2), 1), ((1, 0), 3), ((1, 1), 2), ((1, 2), 1), ((1, 3), 1), ((2, 0), 3), ((2, 1), 1), ((2, 2), 2), ((2, 3), 1), ((3, 0), 4), ((3, 1), 3), ((3, 2), 3), ((3, 3), 2), ((4, 4), 2), ((4, 5), 1), ((4, 6), 1), ((5, 4), 3), ((5, 5), 2), ((5, 6), 1), ((5, 7), 1), ((6, 4), 3), ((6, 5), 1), ((6, 6), 2), ((6, 7), 1), ((7, 4), 4), ((7, 5), 3), ((7, 6), 3), ((7, 7), 2), ((8, 8), 2), ((8, 9), 1), ((8, 10), 1), ((9, 8), 3), ((9, 9), 2), ((9, 10), 1), ((9, 11), 1), ((10, 8), 3), ((10, 9), 1), ((10, 10), 2), ((10, 11), 1), ((11, 8), 4), ((11, 9), 3), ((11, 10), 3), ((11, 11), 2)],
  [((1, 4), 2), ((1, 5), 1), ((1, 6), 1), ((2, 4), 1), ((3, 4), 1), ((5, 8), 2), ((5, 9), 1), ((5, 10), 1), ((6, 8), 1), ((7, 8), 1), ((9, 0), 2), ((9, 1), 1), ((9, 2), 1), ((10, 0), 1), ((11, 0), 1)],
  [((0, 4), 1), ((1, 4), 3), ((1, 5), 2), ((1, 6), 1), ((1, 7), 1), ((2, 4), 1), ((2, 5), 1), ((3, 4), 2), ((3, 5), 1), ((3, 6), 1), ((4, 8), 1), ((5, 8), 3), ((5, 9), 2), ((5, 10), 1), ((5, 11), 1), ((6, 8), 1), ((6, 9), 1), ((7, 8), 2), ((7, 9), 1), ((7, 10), 1), ((8, 0), 1), ((9, 0), 3), ((9, 1), 2), ((9, 2), 1), ((9, 3), 1), ((10, 0), 1), ((10, 1), 1), ((11, 0), 2), ((11, 1), 1), ((11, 2), 1)],
  [((0, 4), 1), ((1, 4), 3), ((1, 5), 1), ((1, 6), 2), ((1, 7), 1), ((2, 4), 2), ((2, 5), 1), ((2, 6), 1), ((3, 4), 1), ((3, 6), 1), ((4, 8), 1), ((5, 8), 3), ((5, 9), 1), ((5, 10), 2), ((5, 11), 1), ((6, 8), 2), ((6, 9), 1), ((6, 10), 1), ((7, 8), 1), ((7, 10), 1), ((8, 0), 1), ((9, 0), 3), ((9, 1), 1), ((9, 2), 2), ((9, 3), 1), ((10, 0), 2), ((10, 1), 1), ((10, 2), 1), ((11, 0), 1), ((11, 2), 1)],
  [((0, 4), 2), ((0, 5), 1), ((0, 6), 1), ((1, 4), 4), ((1, 5), 3), ((1, 6), 3), ((1, 7), 2), ((2, 4), 3), ((2, 5), 2), ((2, 6), 1), ((2, 7), 1), ((3, 4), 3), ((3, 5), 1), ((3, 6), 2), ((3, 7), 1), ((4, 8), 2), ((4, 9), 1), ((4, 10), 1), ((5, 8), 4), ((5, 9), 3), ((5, 10), 3), ((5, 11), 2), ((6, 8), 3), ((6, 9), 2), ((6, 10), 1), ((6, 11), 1), ((7, 8), 3), ((7, 9), 1), ((7, 10), 2), ((7, 11), 1), ((8, 0), 2), ((8, 1), 1), ((8, 2), 1), ((9, 0), 4), ((9, 1), 3), ((9, 2), 3), ((9, 3), 2), ((10, 0), 3), ((10, 1), 2), ((10, 2), 1), ((10, 3), 1), ((11, 0), 3), ((11, 1), 1), ((11, 2), 2), ((11, 3), 1)],
  [((1, 8), 1), ((2, 8), 2), ((2, 9), 1), ((2, 10), 1), ((3, 8), 1), ((5, 0), 1), ((6, 0), 2), ((6, 1), 1), ((6, 2), 1), ((7, 0), 1), ((9, 4), 1), ((10, 4), 2), ((10, 5), 1), ((10, 6), 1), ((11, 4), 1)],
  [((0, 8), 1), ((1, 8), 2), ((1, 9), 1), ((1, 10), 1), ((2, 8), 3), ((2, 9), 2), ((2, 10), 1), ((2, 11), 1), ((3, 8), 1), ((3, 9), 1), ((4, 0), 1), ((5, 0), 2), ((5, 1), 1), ((5, 2), 1), ((6, 0), 3), ((6, 1), 2), ((6, 2), 1), ((6, 3), 1), ((7, 0), 1), ((7, 1), 1), ((8, 4), 1), ((9, 4), 2), ((9, 5), 1), ((9, 6), 1), ((10, 4), 3), ((10, 5), 2), ((10, 6), 1), ((10, 7), 1), ((11, 4), 1), ((11, 5), 1)],
  [((0, 8), 1), ((1, 8), 1), ((1, 10), 1), ((2, 8), 3), ((2, 9), 1), ((2, 10), 2), ((2, 11), 1), ((3, 8), 2), ((3, 9), 1), ((3, 10), 1), ((4, 0), 1), ((5, 0), 1), ((5, 2), 1), ((6, 0), 3), ((6, 1), 1), ((6, 2), 2), ((6, 3), 1), ((7, 0), 2), ((7, 1), 1), ((7, 2), 1), ((8, 4), 1), ((9, 4), 1), ((9, 6), 1), ((10, 4), 3), ((10, 5), 1), ((10, 6), 2), ((10, 7), 1), ((11, 4), 2), ((11, 5), 1), ((11, 6), 1)],
  [((0, 8), 2), ((0, 9), 1), ((0, 10), 1), ((1, 8), 3), ((1, 9), 1), ((1, 10), 2), ((1, 11), 1), ((2, 8), 4), ((2, 9), 3), ((2, 10), 3), ((2, 11), 2), ((3, 8), 3), ((3, 9), 2), ((3, 10), 1), ((3, 11), 1), ((4, 0), 2), ((4, 1), 1), ((4, 2), 1), ((5, 0), 3), ((5, 1), 1), ((5, 2), 2), ((5, 3), 1), ((6, 0), 4), ((6, 1), 3), ((6, 2), 3), ((6, 3), 2), ((7, 0), 3), ((7, 1), 2), ((7, 2), 1), ((7, 3), 1), ((8, 4), 2), ((8, 5), 1), ((8, 6), 1), ((9, 4), 3), ((9, 5), 1), ((9, 6), 2), ((9, 7), 1), ((10, 4), 4), ((10, 5), 3), ((10, 6), 3), ((10, 7), 2), ((11, 4), 3), ((11, 5), 2), ((11, 6), 1), ((11, 7), 1)]]

/-- With `A_4 = V_4 ⋊ ⟨t⟩`, a product `(∑ X_k t^k)(∑ Y_l t^l)` is the sum of the nine products
`X_k (t^k Y_l t^(-k)) t^(k+l)` in `F[V_4]`. In characteristic `2`, `F[V_4] = F[x, y]/(x^2, y^2)` with
`x := 1 + a`, `y := 1 + b`, which takes eight products: `a_0 b_0`, `a_1 b_1`, `a_2 b_2`,
`(a_0 + a_1)(b_0 + b_1)`, `(a_0 + a_2)(b_0 + b_2)`, `(a_1 + a_2)(b_1 + b_2)`,
`(a_1 + a_2 + a_3)(b_1 + b_2 + b_3)` and `(a_0 + a_1 + a_2 + a_3)(b_0 + b_1 + b_2 + b_3)`. -/
theorem rank_le (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.groupAlgebraMultiplication (Catalogue.AlternatingGroups 4) R) ≤ 72 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : CharP R 2 := charP_of_card_eq_prime hcard
  unfold Catalogue.groupAlgebraMultiplication
  rw [rank_bridge_basis (Structures.MagmaAlgebra.basis R (alternatingGroup (Fin 4)) eA4) cA (hcastA R)]
  exact (tensorRank_le_of_check_mod cA 1 2 err terms (by decide +kernel) R
    (by exact_mod_cast CharP.cast_eq_zero R 2) (by simp)).trans (by decide)

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.groupAlgebraMultiplication (Catalogue.AlternatingGroups 4) R)) ≤ 72 := by
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank
    (Catalogue.groupAlgebraMultiplication (Catalogue.AlternatingGroups 4) R)).trans (rank_le R hcard)

end GroupAlgebras.R003513