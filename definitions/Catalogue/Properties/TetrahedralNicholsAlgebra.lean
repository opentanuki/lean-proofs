import Catalogue.TetrahedralNicholsAlgebra
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Nichols algebra `𝓑` of the tetrahedral rack that the record O000275
asserts, and its commutativity.

The structure constants of `𝓑` are integers, and `TetrahedralNicholsAlgebra.sparse` lists them as
terms `(k, c, ())`, each contributing `c` to the coefficient of the `k`-th basis element.

* The basis element `1` is an identity (`isUnital`).
* `𝓑` is associative over every field `F` (`isAssociative`, with the ring structure `instRing` that
  the definition module leaves out): the basis elements `1`, `d`, `y`, `c`, `a`, and `b - a` (indices
  `0`, `1`, `2`, `6`, `12`, `24`) associate on the right with all pairs of basis elements, checked
  term by term (`genCheck`), and every other basis element `e_k` is, up to sign, the leading term
  of a product `e_i e_j` with `i, j < k` whose other terms come before `e_k` (`witnesses`), so that
  `isAssociative_of_generators` applies.
* `𝓑` is local over every field `F` (`isLocal`): the degree `n_1 + n_2 + n_3 + 2 n_4 + n_5` of the
  basis element `(b - a)^{n_1} a^{n_2} c^{n_3} y^{n_4} d^{n_5}` is a weight that the product does
  not lower, and `1` is the only basis element of degree `0`.
* `𝓑` is not commutative (`not_isCommutative`): the coordinate of `c d` at the basis element
  `c d` is `1`, while that of `d c` is `0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace TetrahedralNicholsAlgebra

/-- The table's term `k, s, c` as the triple `(k, (-1)^s c, ())`. -/
def toTriple (t : List ℕ) : ℕ × ℤ × Unit := (t.getD 0 0, (-1) ^ t.getD 1 0 * (t.getD 2 0 : ℤ), ())

/-- The terms of a flat list `k_1, s_1, c_1, k_2, s_2, c_2, …` of the table as triples
`(k, (-1)^s c, ())`, read three numbers at a time. -/
def chunk : List ℕ → List (ℕ × ℤ × Unit)
  | k :: s :: c :: rest => (k, (-1) ^ s * (c : ℤ), ()) :: chunk rest
  | _ => []

/-- The terms of the product of the `i`-th and `j`-th basis elements as triples `(k, c, ())`, each
contributing `c` to the coefficient of the `k`-th basis element; it is `terms i j` read through
`toTriple` (`terms_map`). -/
def sparse (i j : ℕ) : List (ℕ × ℤ × Unit) := chunk ((table.getD i []).getD j [])

/-- The table read through `toTriple` is `sparse`, its terms are nonempty lists, and their indices
are below `72`, checked by evaluation. -/
def tableCheck : Bool :=
  (List.range 72).all fun i => (List.range 72).all fun j =>
    ((terms i j).map toTriple == sparse i j) && ((terms i j).all fun t => !t.isEmpty) &&
      (sparse i j).all fun t => decide (t.1 < 72)

private theorem tableCheck_eq : tableCheck = true := by
  decide +kernel

private theorem tableCheck_at (i j : Fin 72) :
    (terms i j).map toTriple = sparse i j ∧ (∀ t ∈ terms i j, t ≠ []) ∧
      ∀ t ∈ sparse i j, t.1 < 72 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 tableCheck_eq i (List.mem_range.2 i.isLt)) j
    (List.mem_range.2 j.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

variable {F : Type*} [Field F]

/-- The structure constants are the values of the sparse table. -/
theorem tensor_eq (i j k : Fin 72) :
    tensor F i j k = sparseVal (fun _ => (1 : F)) (sparse i j) k := by
  rw [← (tableCheck_at i j).1]
  simp only [tensor, sparseVal, List.filter_map, List.map_map]
  have hfilter : ((terms i j).filter fun t => t.head? = some (k : ℕ)) =
      (terms i j).filter ((fun t => decide (t.1 = (k : ℕ))) ∘ toTriple) := by
    refine List.filter_congr fun t ht => ?_
    obtain ⟨a, t', rfl⟩ := List.exists_cons_of_ne_nil ((tableCheck_at i j).2.1 t ht)
    simp [toTriple]
  rw [hfilter]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, toTriple, mul_one]
  push_cast
  ring

/-- The values of a sparse table with trivial keys are integers. -/
theorem sparseVal_one (L : List (ℕ × ℤ × Unit)) (l : ℕ) :
    sparseVal (fun _ => (1 : F)) L l = (((L.filter fun t => t.1 = l).map fun t => t.2.1).sum : ℤ) := by
  simp only [sparseVal, mul_one, Int.cast_list_sum, List.map_map, Function.comp_def]

/-- The products with the basis element `1`, the index `0`, on either side. -/
private theorem unitCheck : ((List.range 72).all fun j =>
    (sparse 0 j == [(j, 1, ())]) && (sparse j 0 == [(j, 1, ())])) = true := by
  decide +kernel

/-- The basis element `1` is a two-sided identity of the structure constants. -/
theorem tensor_zero (j k : Fin 72) :
    tensor F 0 j k = (if j = k then 1 else 0) ∧ tensor F j 0 k = (if j = k then 1 else 0) := by
  have h := List.all_eq_true.1 unitCheck j (List.mem_range.2 j.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [tensor_eq, tensor_eq, show ((0 : Fin 72) : ℕ) = 0 from rfl, h.1, h.2]
  by_cases hjk : j = k
  · subst hjk; simp [sparseVal]
  · simp [sparseVal, hjk, Fin.val_eq_val]

/-- `𝓑` is unital, with the basis element `1` as identity, over every field `F`. -/
theorem isUnital (F : Type*) [Field F] : Properties.IsUnital (TetrahedralNicholsAlgebra F) :=
  StructAlg.isUnital_of_tensor 0 (fun j k => (tensor_zero j k).1) (fun i k => (tensor_zero i k).2)

/-- The generators `1`, `d`, `y`, `c`, `a`, `b - a`, the indices `0`, `1`, `2`, `6`, `12`, `24`. -/
def gens : List ℕ := [0, 1, 2, 6, 12, 24]

/-- The product of keys, all trivial. -/
def mulKey (_ _ : Unit) : Unit := ()

/-- The associativity checks at `(i, j, g)` for the generators `g`. -/
def genCheck (i : ℕ) : Bool :=
  gens.all fun g => (List.range 72).all fun j => sparseCheck mulKey sparse i j g

private theorem genCheck_0 : genCheck 0 = true := by
  decide +kernel

private theorem genCheck_1 : genCheck 1 = true := by
  decide +kernel

private theorem genCheck_2 : genCheck 2 = true := by
  decide +kernel

private theorem genCheck_3 : genCheck 3 = true := by
  decide +kernel

private theorem genCheck_4 : genCheck 4 = true := by
  decide +kernel

private theorem genCheck_5 : genCheck 5 = true := by
  decide +kernel

private theorem genCheck_6 : genCheck 6 = true := by
  decide +kernel

private theorem genCheck_7 : genCheck 7 = true := by
  decide +kernel

private theorem genCheck_8 : genCheck 8 = true := by
  decide +kernel

private theorem genCheck_9 : genCheck 9 = true := by
  decide +kernel

private theorem genCheck_10 : genCheck 10 = true := by
  decide +kernel

private theorem genCheck_11 : genCheck 11 = true := by
  decide +kernel

private theorem genCheck_12 : genCheck 12 = true := by
  decide +kernel

private theorem genCheck_13 : genCheck 13 = true := by
  decide +kernel

private theorem genCheck_14 : genCheck 14 = true := by
  decide +kernel

private theorem genCheck_15 : genCheck 15 = true := by
  decide +kernel

private theorem genCheck_16 : genCheck 16 = true := by
  decide +kernel

private theorem genCheck_17 : genCheck 17 = true := by
  decide +kernel

private theorem genCheck_18 : genCheck 18 = true := by
  decide +kernel

private theorem genCheck_19 : genCheck 19 = true := by
  decide +kernel

private theorem genCheck_20 : genCheck 20 = true := by
  decide +kernel

private theorem genCheck_21 : genCheck 21 = true := by
  decide +kernel

private theorem genCheck_22 : genCheck 22 = true := by
  decide +kernel

private theorem genCheck_23 : genCheck 23 = true := by
  decide +kernel

private theorem genCheck_24 : genCheck 24 = true := by
  decide +kernel

private theorem genCheck_25 : genCheck 25 = true := by
  decide +kernel

private theorem genCheck_26 : genCheck 26 = true := by
  decide +kernel

private theorem genCheck_27 : genCheck 27 = true := by
  decide +kernel

private theorem genCheck_28 : genCheck 28 = true := by
  decide +kernel

private theorem genCheck_29 : genCheck 29 = true := by
  decide +kernel

private theorem genCheck_30 : genCheck 30 = true := by
  decide +kernel

private theorem genCheck_31 : genCheck 31 = true := by
  decide +kernel

private theorem genCheck_32 : genCheck 32 = true := by
  decide +kernel

private theorem genCheck_33 : genCheck 33 = true := by
  decide +kernel

private theorem genCheck_34 : genCheck 34 = true := by
  decide +kernel

private theorem genCheck_35 : genCheck 35 = true := by
  decide +kernel

private theorem genCheck_36 : genCheck 36 = true := by
  decide +kernel

private theorem genCheck_37 : genCheck 37 = true := by
  decide +kernel

private theorem genCheck_38 : genCheck 38 = true := by
  decide +kernel

private theorem genCheck_39 : genCheck 39 = true := by
  decide +kernel

private theorem genCheck_40 : genCheck 40 = true := by
  decide +kernel

private theorem genCheck_41 : genCheck 41 = true := by
  decide +kernel

private theorem genCheck_42 : genCheck 42 = true := by
  decide +kernel

private theorem genCheck_43 : genCheck 43 = true := by
  decide +kernel

private theorem genCheck_44 : genCheck 44 = true := by
  decide +kernel

private theorem genCheck_45 : genCheck 45 = true := by
  decide +kernel

private theorem genCheck_46 : genCheck 46 = true := by
  decide +kernel

private theorem genCheck_47 : genCheck 47 = true := by
  decide +kernel

private theorem genCheck_48 : genCheck 48 = true := by
  decide +kernel

private theorem genCheck_49 : genCheck 49 = true := by
  decide +kernel

private theorem genCheck_50 : genCheck 50 = true := by
  decide +kernel

private theorem genCheck_51 : genCheck 51 = true := by
  decide +kernel

private theorem genCheck_52 : genCheck 52 = true := by
  decide +kernel

private theorem genCheck_53 : genCheck 53 = true := by
  decide +kernel

private theorem genCheck_54 : genCheck 54 = true := by
  decide +kernel

private theorem genCheck_55 : genCheck 55 = true := by
  decide +kernel

private theorem genCheck_56 : genCheck 56 = true := by
  decide +kernel

private theorem genCheck_57 : genCheck 57 = true := by
  decide +kernel

private theorem genCheck_58 : genCheck 58 = true := by
  decide +kernel

private theorem genCheck_59 : genCheck 59 = true := by
  decide +kernel

private theorem genCheck_60 : genCheck 60 = true := by
  decide +kernel

private theorem genCheck_61 : genCheck 61 = true := by
  decide +kernel

private theorem genCheck_62 : genCheck 62 = true := by
  decide +kernel

private theorem genCheck_63 : genCheck 63 = true := by
  decide +kernel

private theorem genCheck_64 : genCheck 64 = true := by
  decide +kernel

private theorem genCheck_65 : genCheck 65 = true := by
  decide +kernel

private theorem genCheck_66 : genCheck 66 = true := by
  decide +kernel

private theorem genCheck_67 : genCheck 67 = true := by
  decide +kernel

private theorem genCheck_68 : genCheck 68 = true := by
  decide +kernel

private theorem genCheck_69 : genCheck 69 = true := by
  decide +kernel

private theorem genCheck_70 : genCheck 70 = true := by
  decide +kernel

private theorem genCheck_71 : genCheck 71 = true := by
  decide +kernel

/-- The associativity equations hold at `(i, j, g)` for every generator `g`, checked term by
term. -/
theorem gen_check (i j : Fin 72) (g : ℕ) (hg : g ∈ gens) (hg' : g < 72) :
    sparseCheck mulKey sparse i j (⟨g, hg'⟩ : Fin 72) = true := by
  have h : genCheck i = true := by
    fin_cases i
    exacts [genCheck_0, genCheck_1, genCheck_2, genCheck_3, genCheck_4, genCheck_5, genCheck_6,
      genCheck_7, genCheck_8, genCheck_9, genCheck_10, genCheck_11, genCheck_12, genCheck_13,
      genCheck_14, genCheck_15, genCheck_16, genCheck_17, genCheck_18, genCheck_19, genCheck_20,
      genCheck_21, genCheck_22, genCheck_23, genCheck_24, genCheck_25, genCheck_26, genCheck_27,
      genCheck_28, genCheck_29, genCheck_30, genCheck_31, genCheck_32, genCheck_33, genCheck_34,
      genCheck_35, genCheck_36, genCheck_37, genCheck_38, genCheck_39, genCheck_40, genCheck_41,
      genCheck_42, genCheck_43, genCheck_44, genCheck_45, genCheck_46, genCheck_47, genCheck_48,
      genCheck_49, genCheck_50, genCheck_51, genCheck_52, genCheck_53, genCheck_54, genCheck_55,
      genCheck_56, genCheck_57, genCheck_58, genCheck_59, genCheck_60, genCheck_61, genCheck_62,
      genCheck_63, genCheck_64, genCheck_65, genCheck_66, genCheck_67, genCheck_68, genCheck_69,
      genCheck_70, genCheck_71]
  exact List.all_eq_true.1 (List.all_eq_true.1 h g hg) j (List.mem_range.2 j.isLt)

/-- The witnesses `(k, i, j)`: `e_k` is, up to sign, the leading term of `e_i e_j`. -/
def witnesses : List (ℕ × ℕ × ℕ) := [(3, 1, 2), (4, 2, 2), (5, 1, 4), (7, 6, 1), (8, 6, 2), (9, 6, 3), (10, 6, 4), (11, 6, 5), (13, 12, 1), (14, 12, 2), (15, 12, 3), (16, 4, 6), (17, 4, 7), (18, 1, 12), (19, 1, 13), (20, 1, 14), (21, 1, 15), (22, 1, 16), (23, 1, 17), (25, 24, 1), (26, 2, 6), (27, 2, 7), (28, 2, 8), (29, 2, 9), (30, 24, 6), (31, 24, 7), (32, 24, 8), (33, 24, 9), (34, 24, 10), (35, 24, 11), (36, 1, 6), (37, 1, 7), (38, 1, 8), (39, 1, 9), (40, 1, 10), (41, 1, 11), (42, 24, 18), (43, 24, 19), (44, 8, 30), (45, 8, 31), (46, 8, 32), (47, 5, 42), (48, 6, 12), (49, 6, 13), (50, 2, 30), (51, 2, 31), (52, 2, 32), (53, 2, 33), (54, 6, 18), (55, 6, 19), (56, 3, 48), (57, 3, 42), (58, 3, 50), (59, 3, 44), (60, 1, 30), (61, 1, 31), (62, 1, 32), (63, 1, 33), (64, 1, 34), (65, 1, 35), (66, 6, 60), (67, 1, 66), (68, 2, 66), (69, 1, 68), (70, 2, 68), (71, 1, 70)]

/-- The witnesses cover every basis element that is not a generator, and each witness `(k, i, j)`
has `i, j < k`, coefficient `±1` of `e_k` in `e_i e_j`, and no term of `e_i e_j` after `e_k`. -/
def witnessCheck : Bool :=
  ((List.range 72).all fun k => gens.contains k || witnesses.any fun w => w.1 == k) &&
    witnesses.all fun w =>
      decide (w.2.1 < w.1) && decide (w.2.2 < w.1) && decide (w.1 < 72) &&
        (let c := (((sparse w.2.1 w.2.2).filter fun t => t.1 = w.1).map fun t => t.2.1).sum
         decide (c = 1 ∨ c = -1)) &&
        (sparse w.2.1 w.2.2).all fun t => decide (t.1 ≤ w.1)

private theorem witnessCheck_eq : witnessCheck = true := by
  decide +kernel

/-- Every basis element that is not a generator is the leading term of a product of earlier
ones. -/
theorem exists_witness (k : Fin 72) (hk : ¬(k : ℕ) ∈ gens) :
    ∃ i j : Fin 72, i < k ∧ j < k ∧ tensor F i j k ≠ 0 ∧
      ∀ l : Fin 72, l ≠ k → tensor F i j l ≠ 0 → l < k := by
  have hW := witnessCheck_eq
  simp only [witnessCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hW
  obtain ⟨hcover, hwit⟩ := hW
  obtain hg | ⟨w, hw, hwk⟩ := hcover k (List.mem_range.2 k.isLt)
  · exact absurd hg hk
  obtain ⟨⟨⟨⟨hi, hj⟩, hk72⟩, hc⟩, hle⟩ := hwit w hw
  refine ⟨⟨w.2.1, by omega⟩, ⟨w.2.2, by omega⟩, by simp only [Fin.lt_def]; omega,
    by simp only [Fin.lt_def]; omega, ?_, fun l hl h0 => ?_⟩
  · rw [tensor_eq, sparseVal_one, show (k : ℕ) = w.1 from hwk.symm]
    rcases hc with hc | hc <;> rw [hc] <;> simp
  · rw [tensor_eq, sparseVal] at h0
    obtain ⟨t, ht, htl⟩ : ∃ t ∈ sparse w.2.1 w.2.2, t.1 = (l : ℕ) := by
      by_contra hne
      push Not at hne
      refine h0 ?_
      rw [List.filter_eq_nil_iff.2 fun t ht => by simpa using hne t ht]
      rfl
    have := hle t ht
    have hlk : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
    simp only [Fin.lt_def]
    omega

/-- The structure constants of `𝓑` satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor F) := by
  refine StructAlg.isAssociative_iff_tensor.1 (isAssociative_of_generators
    (fun k => (k : ℕ) ∈ gens) (fun g hg i j => StructAlg.ext fun l => ?_)
    (fun k hk => exists_witness k hk))
  rw [StructAlg.basis_mul_basis_mul_basis_apply, StructAlg.basis_mul_basis_mul_basis_apply']
  exact assoc_of_sparseCheck (tensor F) (fun _ => 1) mulKey (fun _ _ => (mul_one 1).symm) sparse
    tensor_eq (fun i j => (tableCheck_at i j).2.2) i j g (gen_check i j g hg g.isLt) l

/-- The coordinates of the identity, the basis element `1` with index `0`. -/
def one (F : Type*) [Field F] : Fin 72 → F := fun i => if i = 0 then 1 else 0

/-- The basis element `1` is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor F) (one F) := by
  intro j k
  rw [sum_eq_single 0 (fun b _ hb => by simp only [one, hb, ite_false, zero_mul])
    (fun h => absurd (mem_univ 0) h)]
  simp only [one, ite_true, one_mul, (tensor_zero j k).1]

/-- The basis element `1` is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor F) (one F) := by
  intro i k
  rw [sum_eq_single 0 (fun b _ hb => by simp only [one, hb, ite_false, zero_mul])
    (fun h => absurd (mem_univ 0) h)]
  simp only [one, ite_true, one_mul, (tensor_zero i k).2]

end TetrahedralNicholsAlgebra

/-- `𝓑` is an associative ring with identity the basis element `1`. -/
noncomputable instance TetrahedralNicholsAlgebra.instRing (F : Type*) [Field F] :
    Ring (TetrahedralNicholsAlgebra F) :=
  StructAlg.ring (show StructAlg _ _ from TetrahedralNicholsAlgebra.one F)
    (StructAlg.mul_of_isLeftUnit TetrahedralNicholsAlgebra.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit TetrahedralNicholsAlgebra.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc TetrahedralNicholsAlgebra.tensor_assoc)

/-- `𝓑` is an associative unital `F`-algebra. -/
noncomputable instance TetrahedralNicholsAlgebra.instAlgebra (F : Type*) [Field F] :
    Algebra F (TetrahedralNicholsAlgebra F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

namespace TetrahedralNicholsAlgebra

/-- `𝓑` is associative over every field `F`. -/
theorem isAssociative (F : Type*) [Field F] : IsAssociative (TetrahedralNicholsAlgebra F) :=
  isAssociative_ring

/-- The degree `n_1 + n_2 + n_3 + 2 n_4 + n_5` of the basis element with index
`24 n_1 + 12 n_2 + 6 n_3 + 2 n_4 + n_5`. -/
def degree (i : Fin 72) : ℕ :=
  (i : ℕ) / 24 + (i : ℕ) / 12 % 2 + (i : ℕ) / 6 % 2 + 2 * ((i : ℕ) / 2 % 3) + (i : ℕ) % 2

/-- The product does not lower degrees, checked by evaluation. -/
private theorem degreeCheck : ((List.finRange 72).all fun i => (List.finRange 72).all fun j =>
    (sparse i j).all fun t => decide (t.2.1 = 0 ∨ ∀ h : t.1 < 72, degree i + degree j ≤
      degree ⟨t.1, h⟩)) = true := by
  decide +kernel

/-- `𝓑` is local over every field `F`: the elements of positive degree form a nilpotent ideal
whose quotient is `F`. -/
theorem isLocal (F : Type*) [Field F] : IsLocal (TetrahedralNicholsAlgebra F) := by
  refine isLocal_of_weight_field _ _ _ _ 0 (fun k => rfl) degree (by decide)
    (fun i j k h => ?_)
  rw [tensor_eq, sparseVal] at h
  obtain ⟨t, ht, htk, hc⟩ : ∃ t ∈ sparse i j, t.1 = (k : ℕ) ∧ t.2.1 ≠ 0 := by
    by_contra hne
    push Not at hne
    refine h (List.sum_eq_zero fun x hx => ?_)
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hx
    have := List.mem_filter.1 htm
    rw [hne t this.1 (by simpa using this.2), Int.cast_zero, zero_mul]
  have hd := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 degreeCheck i
    (List.mem_finRange i)) j (List.mem_finRange j)) t ht
  simp only [decide_eq_true_eq] at hd
  rcases hd with h0 | hd
  · exact absurd h0 hc
  · have := hd (htk ▸ k.isLt)
    simpa [htk] using this

/-- `𝓑` is not commutative over any field `F`: the coordinate of `c d` at the basis element `c d`
is `1`, while that of `d c` is `0`. -/
theorem not_isCommutative (F : Type*) [Field F] : ¬IsCommutative (TetrahedralNicholsAlgebra F) :=
  not_isCommutative_of_tensor (i := 6) (j := 1) (k := 7) (by
    rw [tensor_eq, tensor_eq, show sparse ((6 : Fin 72) : ℕ) ((1 : Fin 72) : ℕ) = [(7, 1, ())] by
        decide +kernel,
      show sparse ((1 : Fin 72) : ℕ) ((6 : Fin 72) : ℕ) =
        [(2, -1, ()), (13, -1, ()), (18, 1, ()), (25, -1, ()), (36, 1, ())] by decide +kernel]
    simp [sparseVal])

end TetrahedralNicholsAlgebra

end Catalogue
