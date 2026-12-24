import Catalogue.NilpotentLieAlgebrasLieAlgdb
import Catalogue.Properties.Support.Lie

/-! Properties of the classified nilpotent Lie algebras that the record O000213 asserts, for the
tables of de Graaf's list of dimension at most six that Lean transcribes,
`NilpotentLieAlgebrasLieAlgdb.deGraaf n i ε`.

* The tables commute with ring homomorphisms (`deGraaf_map`), so the structure constants over a
  field are the images of those over `ℤ` (`tensor_cast`), except for the parameter `ε` of the four
  families `L_{6,19}(ε)`, `L_{6,21}(ε)`, `L_{6,22}(ε)`, `L_{6,24}(ε)`.
* For every table without the parameter, the integer structure constants are alternating and
  satisfy the Jacobi equations, checked by evaluation for all `n ≤ 6` (`tensor_lie_int`), so the
  bracket is a Lie bracket (`isLie`).
* Every entry `[x_j, x_k] = c x_l` of every table, with or without the parameter, has `l > j` and
  `l > k`, so the product raises the index and is nilpotent (`isNilpotentAlgebra`), and for the
  tables without the parameter the Lie algebra is nilpotent (`isNilpotentLie`).
* The four families with a parameter, Schneider's lists in dimensions seven to nine, and the entries
  that LieAlgDB adds over fields of characteristic two are not covered: for the families the Jacobi
  identity in terms of `ε` is not checked here, and the other lists are not transcribed. -/

namespace Catalogue

open OpenTanuki Properties

namespace NilpotentLieAlgebrasLieAlgdb

/-- The map of a ring homomorphism on the coefficients of a table. -/
def mapTable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : List (ℕ × ℕ × ℕ × R)) :
    List (ℕ × ℕ × ℕ × S) :=
  t.map fun e => (e.1, e.2.1, e.2.2.1, φ e.2.2.2)

/-- The tables of de Graaf's list commute with ring homomorphisms. -/
theorem deGraaf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n i : ℕ) (ε : R) :
    mapTable φ (deGraaf n i ε) = deGraaf n i (φ ε) := by
  unfold deGraaf
  split <;> simp [mapTable]

/-- The lookup commutes with ring homomorphisms. -/
theorem lookup_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : List (ℕ × ℕ × ℕ × R)) (j k l : ℕ) : lookup (mapTable φ t) j k l = φ (lookup t j k l) := by
  simp only [lookup, mapTable, List.filter_map, List.map_map, map_list_sum]
  rfl

/-- Whether the label `(n, i)` is one of the four families with a parameter. -/
def HasParameter (n i : ℕ) : Prop := n = 6 ∧ (i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 24)

/-- Without a parameter, the table does not depend on `ε`. -/
theorem deGraaf_eq_zero {R : Type*} [CommRing R] {n i : ℕ} (h : ¬ HasParameter n i) (ε : R) :
    deGraaf n i ε = deGraaf n i 0 := by
  unfold deGraaf
  split <;> first | rfl | (exfalso; apply h; unfold HasParameter; omega)

/-- Without a parameter, the structure constants over a commutative ring are the images of those
over `ℤ`. -/
theorem tensor_cast {R : Type*} [CommRing R] {n i : ℕ} (h : ¬ HasParameter n i) (ε : R)
    (a b c : Fin n) :
    tensor n (deGraaf n i ε) a b c = ((tensor n (deGraaf n i (0 : ℤ)) a b c : ℤ) : R) := by
  rw [deGraaf_eq_zero h, ← map_zero (Int.castRingHom R), ← deGraaf_map]
  simp only [tensor, lookup_map, eq_intCast, Int.cast_sub]

/-- The integer structure constants of the table `t` of dimension `n` are alternating and satisfy
the Jacobi equations. -/
def LieInt (n : ℕ) (t : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  (∀ a c : Fin n, tensor n t a a c = 0) ∧
    (∀ a b c : Fin n, tensor n t a b c + tensor n t b a c = 0) ∧
    ∀ a b c d : Fin n, ∑ m, tensor n t b c m * tensor n t a m d +
      ∑ m, tensor n t c a m * tensor n t b m d + ∑ m, tensor n t a b m * tensor n t c m d = 0

/-- The check of the Lie identities for an integer table is decidable. -/
instance (n : ℕ) (t : List (ℕ × ℕ × ℕ × ℤ)) : Decidable (LieInt n t) := by
  unfold LieInt; infer_instance

/-- Over `ℤ`, the structure constants of `L_{3,2}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_3_2 : LieInt 3 (deGraaf 3 2 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{4,2}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_4_2 : LieInt 4 (deGraaf 4 2 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{4,3}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_4_3 : LieInt 4 (deGraaf 4 3 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,2}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_2 : LieInt 5 (deGraaf 5 2 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,3}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_3 : LieInt 5 (deGraaf 5 3 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,4}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_4 : LieInt 5 (deGraaf 5 4 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,5}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_5 : LieInt 5 (deGraaf 5 5 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,6}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_6 : LieInt 5 (deGraaf 5 6 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,7}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_7 : LieInt 5 (deGraaf 5 7 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,8}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_8 : LieInt 5 (deGraaf 5 8 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{5,9}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_5_9 : LieInt 5 (deGraaf 5 9 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,2}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_2 : LieInt 6 (deGraaf 6 2 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,3}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_3 : LieInt 6 (deGraaf 6 3 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,4}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_4 : LieInt 6 (deGraaf 6 4 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,5}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_5 : LieInt 6 (deGraaf 6 5 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,6}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_6 : LieInt 6 (deGraaf 6 6 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,7}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_7 : LieInt 6 (deGraaf 6 7 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,8}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_8 : LieInt 6 (deGraaf 6 8 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,9}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_9 : LieInt 6 (deGraaf 6 9 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,10}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_10 : LieInt 6 (deGraaf 6 10 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,11}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_11 : LieInt 6 (deGraaf 6 11 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,12}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_12 : LieInt 6 (deGraaf 6 12 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,13}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_13 : LieInt 6 (deGraaf 6 13 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,14}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_14 : LieInt 6 (deGraaf 6 14 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,15}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_15 : LieInt 6 (deGraaf 6 15 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,16}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_16 : LieInt 6 (deGraaf 6 16 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,17}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_17 : LieInt 6 (deGraaf 6 17 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,18}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_18 : LieInt 6 (deGraaf 6 18 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,20}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_20 : LieInt 6 (deGraaf 6 20 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,23}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_23 : LieInt 6 (deGraaf 6 23 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,25}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_25 : LieInt 6 (deGraaf 6 25 (0 : ℤ)) := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `L_{6,26}` are alternating and satisfy the Jacobi
equations. -/
theorem lieInt_6_26 : LieInt 6 (deGraaf 6 26 (0 : ℤ)) := by
  decide +kernel

/-- The empty table, the abelian Lie algebra, passes the check. -/
theorem lieInt_nil (n : ℕ) : LieInt n [] := by
  refine ⟨fun a c => ?_, fun a b c => ?_, fun a b c d => ?_⟩ <;> simp [tensor, lookup]

/-- For `n ≥ 7` or `i ≥ 27` the table is empty. -/
theorem deGraaf_eq_nil {R : Type*} [CommRing R] {n i : ℕ} (h : 7 ≤ n ∨ 27 ≤ i) (ε : R) :
    deGraaf n i ε = [] := by
  unfold deGraaf
  split <;> first | rfl | omega

/-- Over `ℤ`, the structure constants of every table without a parameter are alternating and
satisfy the Jacobi equations. -/
theorem lieInt_all (n i : ℕ) (h : ¬ HasParameter n i) : LieInt n (deGraaf n i (0 : ℤ)) := by
  by_cases hni : n < 7 ∧ i < 27
  · obtain ⟨hn, hi⟩ := hni
    interval_cases n <;> interval_cases i <;>
      first
        | exact lieInt_nil _
        | exact lieInt_3_2
        | exact lieInt_4_2
        | exact lieInt_4_3
        | exact lieInt_5_2
        | exact lieInt_5_3
        | exact lieInt_5_4
        | exact lieInt_5_5
        | exact lieInt_5_6
        | exact lieInt_5_7
        | exact lieInt_5_8
        | exact lieInt_5_9
        | exact lieInt_6_2
        | exact lieInt_6_3
        | exact lieInt_6_4
        | exact lieInt_6_5
        | exact lieInt_6_6
        | exact lieInt_6_7
        | exact lieInt_6_8
        | exact lieInt_6_9
        | exact lieInt_6_10
        | exact lieInt_6_11
        | exact lieInt_6_12
        | exact lieInt_6_13
        | exact lieInt_6_14
        | exact lieInt_6_15
        | exact lieInt_6_16
        | exact lieInt_6_17
        | exact lieInt_6_18
        | exact lieInt_6_20
        | exact lieInt_6_23
        | exact lieInt_6_25
        | exact lieInt_6_26
        | exact absurd ⟨rfl, by decide⟩ h
  · rw [deGraaf_eq_nil (by omega)]
    exact lieInt_nil n

/-- For every label of de Graaf's list without a parameter, every field `F`, and every `ε ∈ F`,
the bracket of `L_{n,i}(F)` is a Lie bracket. -/
theorem isLie (n i : ℕ) (h : ¬ HasParameter n i) (F : Type*) [Field F] (ε : F) :
    IsLie (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) := by
  obtain ⟨hd, ha, hj⟩ := lieInt_all n i h
  refine StructAlg.isLie_of_tensor (fun a c => ?_) (fun a b c => ?_) (fun a b c d => ?_)
  · rw [tensor_cast h ε, hd, Int.cast_zero]
  · simp only [tensor_cast h ε]
    rw [← Int.cast_add, ha, Int.cast_zero]
  · simp only [tensor_cast h ε, ← Int.cast_mul, ← Int.cast_sum, ← Int.cast_add]
    rw [hj, Int.cast_zero]

/-- Every entry `[x_j, x_k] = c x_l` of every table of de Graaf's list has `l > j` and `l > k`. -/
theorem deGraaf_lt {R : Type*} [CommRing R] (n i : ℕ) (ε : R) :
    ∀ e ∈ deGraaf n i ε, e.1 < e.2.2.1 ∧ e.2.1 < e.2.2.1 := by
  unfold deGraaf
  split <;> simp

/-- A table whose entries `[x_j, x_k] = c x_l` all have `l > j` and `l > k` gives structure
constants that raise the index. -/
theorem tensor_ne_zero_lt {R : Type*} [CommRing R] {n : ℕ} {t : List (ℕ × ℕ × ℕ × R)}
    (ht : ∀ e ∈ t, e.1 < e.2.2.1 ∧ e.2.1 < e.2.2.1) {a b c : Fin n} (h : tensor n t a b c ≠ 0) :
    a < c ∧ b < c := by
  have key : ∀ j k l, lookup t j k l ≠ 0 → j < l ∧ k < l := by
    intro j k l hl
    by_contra hc
    apply hl
    simp only [lookup]
    rw [List.filter_eq_nil_iff.mpr, List.map_nil, List.sum_nil]
    intro e he
    simp only [decide_eq_true_eq]
    rintro ⟨rfl, rfl, rfl⟩
    exact hc (ht e he)
  simp only [tensor] at h
  rw [Fin.lt_def, Fin.lt_def]
  by_cases h1 : lookup t (a + 1) (b + 1) (c + 1) = 0
  · rw [h1, zero_sub, neg_ne_zero] at h
    have := key _ _ _ h
    omega
  · have := key _ _ _ h1
    omega

/-- For every label of de Graaf's list, with or without a parameter, every field `F`, and every
`ε ∈ F`, the product of `L_{n,i}(F)` is nilpotent: it raises the index. -/
theorem isNilpotentAlgebra (n i : ℕ) (F : Type*) [Field F] (ε : F) :
    IsNilpotentAlgebra (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) :=
  StructAlg.isNilpotentAlgebra_of_lt fun _ _ _ h => tensor_ne_zero_lt (deGraaf_lt n i ε) h

/-- The Lie ring structure on `L_{n,i}(F)` for a label without a parameter. -/
abbrev lieRingOf (n i : ℕ) (h : ¬ HasParameter n i) (F : Type*) [Field F] (ε : F) :
    LieRing (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) :=
  StructAlg.lieRing (isLie n i h F ε).1 (isLie n i h F ε).leibniz

/-- For every label of de Graaf's list without a parameter, every field `F`, and every `ε ∈ F`,
`L_{n,i}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (n i : ℕ) (h : ¬ HasParameter n i) (F : Type*) [Field F] (ε : F) :
    @IsNilpotentLie (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) (lieRingOf n i h F ε) :=
  let _ := lieRingOf n i h F ε
  (isNilpotentAlgebra n i F ε).isNilpotentLie fun _ _ => rfl

end NilpotentLieAlgebrasLieAlgdb

end Catalogue
