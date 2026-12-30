import Catalogue.OctonionsCharacteristic2
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Octonion multiplication in characteristic 2 has tensor rank at most `19`: nineteen products of
linear forms compute it modulo 2. -/

namespace OctonionsCharacteristic2.R020364
open OpenTanuki Catalogue SparseDecomposition

theorem coefficient_append_int {ι : Type} [DecidableEq ι] (xs ys : List (ι × ℤ)) (i : ι) :
    coefficient (xs ++ ys) i = coefficient xs i + coefficient ys i := by
  simp only [coefficient, List.map_append, List.sum_append]

theorem coefficient_map_mul_int {ι : Type} [DecidableEq ι] (q : ℤ) (xs : List (ι × ℤ)) (i : ι) :
    coefficient (xs.map fun e => (e.1, q * e.2)) i = q * coefficient xs i := by
  induction xs with
  | nil => simp [coefficient]
  | cons x xs ih =>
    simp only [coefficient, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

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

/-- The structure constants of the octonions in characteristic 2 as an integer table. -/
def Tz : Tensor 8 8 8 ℤ := fun a b c => (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c

theorem zorn_expand (F : Type) [Field F] (p q : Fin 8 → F) (k : Fin 8) :
    OctonionsCharacteristic2.zornProduct F p q k = ∑ i, ∑ j, (Tz i j k : F) * p i * q j := by
  fin_cases k <;>
    simp [OctonionsCharacteristic2.zornProduct, Tz, Fin.sum_univ_succ, cross_apply, dotProduct] <;>
    ring

theorem tensor_cast (F : Type) [Field F] (a b c : Fin 8) :
    OctonionsCharacteristic2.tensor F a b c = (Tz a b c : F) := by
  simp only [OctonionsCharacteristic2.tensor, Hypercomplex.tensorOfBilin, zorn_expand,
    Pi.single_apply]
  simp

def termsPart0 : List (Term 8 8 8 ℤ) := [
  ⟨[(6, 1)], [(4, 1), (5, 1), (6, 1), (7, 1)], [(1, 1), (7, 1)]⟩,
  ⟨[(2, 1), (4, 1), (7, 1)], [(0, 1), (1, 1), (5, 1), (6, 1)], [(0, 1), (2, 1), (4, 1), (6, 1)]⟩,
  ⟨[(5, 1), (6, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1)], [(0, 1), (1, 1), (2, 1), (4, 1), (7, 1)]⟩,
  ⟨[(4, 1)], [(0, 1), (5, 1)], [(3, 1), (5, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, 1), (6, 1)], [(0, 1), (7, 1)], [(3, 1), (4, 1), (6, 1)]⟩,
  ⟨[(2, 1), (6, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (6, 1), (7, 1)], [(2, 1), (4, 1), (6, 1)]⟩,
  ⟨[(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (6, 1)], [(0, 1), (4, 1), (6, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, 1), (4, 1), (6, 1)], [(0, 1)], [(3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (2, 1), (5, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(2, 1), (6, 1)]⟩,
  ⟨[(1, 1), (6, 1)], [(4, 1), (7, 1)], [(1, 1), (3, 1), (4, 1), (6, 1)]⟩,
  ⟨[(5, 1), (6, 1), (7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1)], [(2, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], [(0, 1), (2, 1)], [(6, 1)]⟩,
  ⟨[(1, 1), (5, 1), (6, 1)], [(0, 1), (3, 1), (4, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (6, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)], [(2, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)], [(0, 1), (1, 1)], [(0, 1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨[(0, 1), (1, 1), (5, 1), (6, 1)], [(0, 1), (3, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨[(0, 1), (5, 1), (6, 1)], [(0, 1), (1, 1), (3, 1)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, 1)]⟩,
  ⟨[(4, 1), (7, 1)], [(0, 1), (1, 1), (5, 1)], [(0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1), (3, 1)], [(2, 1), (6, 1), (7, 1)], [(4, 1), (6, 1)]⟩
]

def terms : List (Term 8 8 8 ℤ) :=
  termsPart0

/-- An integer tensor `E` such that the terms sum to `1 T + 2 E`. -/
def err : Fin 8 → Slice 8 8 ℤ := ![
  [((0, 0), 1), ((0, 1), 1), ((0, 2), 1), ((0, 3), 1), ((0, 4), 2), ((0, 5), 2), ((0, 6), 2), ((1, 0), 1), ((1, 2), 1), ((1, 4), 1), ((1, 5), 1), ((1, 6), 1), ((2, 6), 1), ((3, 0), 1), ((3, 1), 1), ((3, 2), 1), ((3, 4), 1), ((3, 5), 1), ((3, 6), 1)],
  [((0, 0), 1), ((0, 1), 1), ((0, 3), 2), ((0, 4), 2), ((0, 5), 1), ((0, 6), 2), ((3, 0), 1), ((3, 1), 1), ((3, 3), 1), ((3, 4), 1), ((3, 5), 1), ((3, 6), 1), ((4, 1), 1), ((4, 3), 1), ((4, 4), 1), ((4, 6), 1), ((7, 3), 1), ((7, 4), 1), ((7, 6), 1)],
  [((0, 0), 1), ((0, 2), 1), ((0, 4), 1), ((0, 6), 2), ((1, 0), 1), ((1, 2), 1), ((1, 4), 1), ((1, 6), 2), ((2, 2), 1), ((2, 4), 1), ((2, 6), 2), ((3, 2), 1), ((3, 6), 1), ((5, 2), 1), ((5, 4), 1), ((5, 6), 1), ((6, 0), 1), ((6, 2), 1), ((6, 4), 2), ((6, 6), 2), ((7, 4), 1), ((7, 6), 1)],
  [((0, 0), 1), ((0, 3), 1), ((0, 4), 2), ((0, 5), 1), ((0, 6), 2), ((1, 0), 1), ((1, 4), 1), ((1, 6), 1), ((2, 4), 1), ((2, 6), 1), ((6, 4), 1), ((6, 6), 1), ((7, 4), 1), ((7, 6), 1)],
  [((0, 0), 2), ((0, 2), 1), ((0, 3), 1), ((0, 4), 2), ((0, 5), 2), ((0, 6), 2), ((0, 7), 1), ((1, 0), 2), ((1, 2), 1), ((1, 4), 2), ((1, 5), 1), ((1, 6), 2), ((5, 0), 1), ((5, 2), 1), ((5, 4), 1), ((5, 5), 1), ((5, 6), 1), ((5, 7), 1), ((6, 0), 1), ((6, 2), 1), ((6, 4), 1), ((6, 6), 1)],
  [((0, 0), 3), ((0, 1), 2), ((0, 2), 2), ((0, 3), 1), ((0, 4), 3), ((0, 5), 1), ((0, 6), 3), ((0, 7), 1), ((1, 0), 2), ((1, 1), 1), ((1, 2), 2), ((1, 4), 2), ((1, 5), 1), ((1, 6), 2), ((1, 7), 1), ((2, 2), 1), ((2, 6), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 2), ((3, 3), 1), ((3, 4), 2), ((3, 5), 1), ((3, 6), 2), ((3, 7), 1), ((4, 0), 1), ((4, 1), 1), ((4, 2), 1), ((4, 3), 1), ((4, 4), 1), ((4, 6), 1), ((4, 7), 1), ((6, 0), 1), ((6, 2), 1), ((6, 4), 1), ((6, 6), 1), ((6, 7), 1)],
  [((0, 0), 3), ((0, 1), 2), ((0, 2), 2), ((0, 3), 2), ((0, 4), 4), ((0, 5), 2), ((0, 6), 3), ((0, 7), 1), ((1, 0), 2), ((1, 1), 1), ((1, 2), 2), ((1, 4), 2), ((1, 5), 1), ((1, 6), 2), ((1, 7), 1), ((2, 2), 2), ((2, 4), 1), ((2, 6), 2), ((2, 7), 1), ((3, 0), 2), ((3, 1), 2), ((3, 2), 3), ((3, 3), 1), ((3, 4), 3), ((3, 5), 1), ((3, 6), 3), ((3, 7), 1), ((4, 0), 1), ((4, 1), 2), ((4, 2), 1), ((4, 3), 1), ((4, 4), 2), ((4, 6), 2), ((4, 7), 2), ((5, 1), 1), ((5, 2), 1), ((5, 4), 1), ((5, 6), 1), ((5, 7), 1), ((6, 0), 1), ((6, 1), 1), ((6, 2), 2), ((6, 4), 2), ((6, 6), 2), ((6, 7), 2), ((7, 1), 1), ((7, 2), 1), ((7, 3), 1), ((7, 4), 2), ((7, 6), 2), ((7, 7), 1)],
  [((0, 0), 2), ((0, 2), 2), ((0, 4), 2), ((0, 5), 1), ((0, 6), 3), ((0, 7), 1), ((1, 0), 2), ((1, 2), 2), ((1, 4), 2), ((1, 5), 1), ((1, 6), 3), ((1, 7), 1), ((2, 2), 2), ((2, 4), 1), ((2, 6), 2), ((2, 7), 1), ((3, 2), 2), ((3, 4), 1), ((3, 6), 2), ((3, 7), 1), ((4, 2), 1), ((4, 6), 1), ((4, 7), 1), ((5, 0), 1), ((5, 2), 2), ((5, 4), 2), ((5, 6), 2), ((5, 7), 1), ((6, 0), 1), ((6, 2), 2), ((6, 4), 2), ((6, 6), 2), ((6, 7), 1), ((7, 2), 1), ((7, 4), 1), ((7, 6), 1)]
]

/-- `1` times the integer structure tensor plus `2` times `E`, slice by slice. -/
def target : Fin 8 → Slice 8 8 ℤ := fun i =>
  StructuredMatMul.denseSlices (fun i j o => 1 * Tz i j o) i ++
    (err i).map fun e => (e.1, 2 * e.2)

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7

theorem length_terms : terms.length = 19 := by
  decide +kernel

theorem main (F : Type) [Field F] [CharP F 2] :
    OpenTanuki.bilinearRank (Catalogue.octonionMultiplicationCharacteristic2 F) ≤ 19 := by
  have h := tensorRank_le_of_check_mod Tz 1 2 err terms checked F
    (by push_cast; exact CharTwo.two_eq_zero) (by simp)
  have e : (fun i j o => ((Tz i j o : ℤ) : F)) = OctonionsCharacteristic2.tensor F := by
    funext a b c
    exact (tensor_cast F a b c).symm
  rw [e, length_terms] at h
  exact (Phase1.algebraRank_structAlg _).trans_le h

end OctonionsCharacteristic2.R020364