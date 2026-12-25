import Catalogue.Properties.CoxeterGroupH4
import Catalogue.Properties.Support.CoxeterTablesH4
import OpenTanuki.RepresentationTheory.CoxeterSources
import OpenTanuki.RepresentationTheory.ListMatrices
import OpenTanuki.RepresentationTheory.GoldenIntegers
import Catalogue.Properties.Characters.Support.CoxeterGroupH4Final

/-! The complex characters of the Coxeter group `W(H_4)` of record O000727. The group has order
`14400` and `34` conjugacy classes, and its irreducible complex characters are 2 of degree 1, 4 of
degree 4, 2 of degree 6, 2 of degree 8, 4 of degree 9, one of degree 10, 6 of degree 16, one of
degree 18, 4 of degree 24, 2 of degree 25, 2 of degree 30, 2 of degree 36, one of degree 40, and one
of degree 48.

The proof is a certificate checked by computation in the kernel (`CharacterData.of_table`). The `34`
classes are given by representatives `s_{a_1} ⋯ s_{a_l}` and certified sizes: each class is listed
as a tree under conjugation by the simple reflections, in chunks of a stack program run on codes of
the permutations of the faithful representation `perm`, and the images of a few base points show
that the `14400` listed elements are distinct, so they exhaust the group
(`ClassCover.Config.classSum`). The characters are integer combinations of `34` sources: permutation
representations on the cosets of subgroups, the geometric representation of the simple reflections,
its exterior square, their Galois conjugates, and their products. Their values at the class
representatives lie in the ring `ℤ[φ]` of the golden ratio, embedded in the real numbers, and the
combinations satisfy the orthogonality relations with the certified class sizes, have natural
numbers as degrees, and have squared degrees adding up to `14400`. -/

namespace Catalogue.CoxeterGroupH4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives. -/
def rep (c : Fin 34) : CoxeterGroupH4 := cs.wordProd (words c)

theorem gc_eq : ∀ a : Fin 4, cfg.gc.getD a 0 = permCode cfg.b (perm (cs.simple a)) := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem gp_eq : ∀ a : Fin 4, cfg.gp.getD a [] = permVals (perm (cs.simple a))⁻¹ := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem roots_eq (c : Fin 34) : roots c = permCode cfg.b (perm (rep c)) := by
  rw [roots, rep, CoxeterSystem.wordProd]
  exact Config.wordCode_eq (C := cfg) (φ := perm) (gens := cs.simple) (by decide) gc_eq (words c)

end Catalogue.CoxeterGroupH4.CharacterCertificate

namespace Catalogue.CoxeterGroupH4.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

local notation "gi" => GoldenInt.mk

/-- A finite enumeration of `CoxeterGroupH4`, used for the sums over the group. -/
@[instance_reducible] noncomputable def fintypeInst : Fintype CoxeterGroupH4 := Fintype.ofFinite _

attribute [local instance] fintypeInst

/-- Every class function is a sum over the class representatives weighted by the class sizes, and
the group has order `14400`. -/
theorem classSum : Fintype.card CoxeterGroupH4 = 14400 ∧ ∀ f : CoxeterGroupH4 → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) →
    ∑ g, f g = ∑ c, (sizes c : ℂ) * f (rep c) := by
  have hcard : Fintype.card CoxeterGroupH4 ≤ 34 + (chunks.map Chunk.len).sum := by
    rw [total_eq, ← Nat.card_eq_fintype_card]
    exact finite_and_card_le.2
  have hb : 120 ≤ 2 ^ cfg.b := by decide
  have hr : 0 < cfg.r := by decide
  have h0 := Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 14400 chunks_ok final_ok
    hcard (fun _ => (0 : ℂ)) (fun _ _ => rfl)
  refine ⟨h0.1.trans total_eq, fun f hf => ?_⟩
  rw [(Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 14400 chunks_ok final_ok
    hcard f hf).2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sizes_eq, nsmul_eq_mul]

/-- The permutations of the simple reflections on the `1` cosets of a subgroup. -/
def perm0 : Fin 4 → Equiv.Perm (Fin 1) :=
  ![permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel)]

theorem perm0_lift : CoxeterMatrix.H₄.IsLiftable perm0 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 0. -/
def val0 : Fin 34 → GoldenInt := ![gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0]

/-- The fixed points of the class representatives in the source 0. -/
def fix0 : Fin 34 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The source 0: the permutation representation on `1` points. -/
noncomputable def src0 : CharSource CoxeterGroupH4 := permSource cs perm0 perm0_lift

theorem fix0_0 : (List.finRange 1).countP (fun x => decide (((words 0).map perm0).prod x = x)) =
    fix0 0 := by
  decide +kernel

theorem fix0_1 : (List.finRange 1).countP (fun x => decide (((words 1).map perm0).prod x = x)) =
    fix0 1 := by
  decide +kernel

theorem fix0_2 : (List.finRange 1).countP (fun x => decide (((words 2).map perm0).prod x = x)) =
    fix0 2 := by
  decide +kernel

theorem fix0_3 : (List.finRange 1).countP (fun x => decide (((words 3).map perm0).prod x = x)) =
    fix0 3 := by
  decide +kernel

theorem fix0_4 : (List.finRange 1).countP (fun x => decide (((words 4).map perm0).prod x = x)) =
    fix0 4 := by
  decide +kernel

theorem fix0_5 : (List.finRange 1).countP (fun x => decide (((words 5).map perm0).prod x = x)) =
    fix0 5 := by
  decide +kernel

theorem fix0_6 : (List.finRange 1).countP (fun x => decide (((words 6).map perm0).prod x = x)) =
    fix0 6 := by
  decide +kernel

theorem fix0_7 : (List.finRange 1).countP (fun x => decide (((words 7).map perm0).prod x = x)) =
    fix0 7 := by
  decide +kernel

theorem fix0_8 : (List.finRange 1).countP (fun x => decide (((words 8).map perm0).prod x = x)) =
    fix0 8 := by
  decide +kernel

theorem fix0_9 : (List.finRange 1).countP (fun x => decide (((words 9).map perm0).prod x = x)) =
    fix0 9 := by
  decide +kernel

theorem fix0_10 : (List.finRange 1).countP (fun x => decide (((words 10).map perm0).prod x = x)) =
    fix0 10 := by
  decide +kernel

theorem fix0_11 : (List.finRange 1).countP (fun x => decide (((words 11).map perm0).prod x = x)) =
    fix0 11 := by
  decide +kernel

theorem fix0_12 : (List.finRange 1).countP (fun x => decide (((words 12).map perm0).prod x = x)) =
    fix0 12 := by
  decide +kernel

theorem fix0_13 : (List.finRange 1).countP (fun x => decide (((words 13).map perm0).prod x = x)) =
    fix0 13 := by
  decide +kernel

theorem fix0_14 : (List.finRange 1).countP (fun x => decide (((words 14).map perm0).prod x = x)) =
    fix0 14 := by
  decide +kernel

theorem fix0_15 : (List.finRange 1).countP (fun x => decide (((words 15).map perm0).prod x = x)) =
    fix0 15 := by
  decide +kernel

theorem fix0_16 : (List.finRange 1).countP (fun x => decide (((words 16).map perm0).prod x = x)) =
    fix0 16 := by
  decide +kernel

theorem fix0_17 : (List.finRange 1).countP (fun x => decide (((words 17).map perm0).prod x = x)) =
    fix0 17 := by
  decide +kernel

theorem fix0_18 : (List.finRange 1).countP (fun x => decide (((words 18).map perm0).prod x = x)) =
    fix0 18 := by
  decide +kernel

theorem fix0_19 : (List.finRange 1).countP (fun x => decide (((words 19).map perm0).prod x = x)) =
    fix0 19 := by
  decide +kernel

theorem fix0_20 : (List.finRange 1).countP (fun x => decide (((words 20).map perm0).prod x = x)) =
    fix0 20 := by
  decide +kernel

theorem fix0_21 : (List.finRange 1).countP (fun x => decide (((words 21).map perm0).prod x = x)) =
    fix0 21 := by
  decide +kernel

theorem fix0_22 : (List.finRange 1).countP (fun x => decide (((words 22).map perm0).prod x = x)) =
    fix0 22 := by
  decide +kernel

theorem fix0_23 : (List.finRange 1).countP (fun x => decide (((words 23).map perm0).prod x = x)) =
    fix0 23 := by
  decide +kernel

theorem fix0_24 : (List.finRange 1).countP (fun x => decide (((words 24).map perm0).prod x = x)) =
    fix0 24 := by
  decide +kernel

theorem fix0_25 : (List.finRange 1).countP (fun x => decide (((words 25).map perm0).prod x = x)) =
    fix0 25 := by
  decide +kernel

theorem fix0_26 : (List.finRange 1).countP (fun x => decide (((words 26).map perm0).prod x = x)) =
    fix0 26 := by
  decide +kernel

theorem fix0_27 : (List.finRange 1).countP (fun x => decide (((words 27).map perm0).prod x = x)) =
    fix0 27 := by
  decide +kernel

theorem fix0_28 : (List.finRange 1).countP (fun x => decide (((words 28).map perm0).prod x = x)) =
    fix0 28 := by
  decide +kernel

theorem fix0_29 : (List.finRange 1).countP (fun x => decide (((words 29).map perm0).prod x = x)) =
    fix0 29 := by
  decide +kernel

theorem fix0_30 : (List.finRange 1).countP (fun x => decide (((words 30).map perm0).prod x = x)) =
    fix0 30 := by
  decide +kernel

theorem fix0_31 : (List.finRange 1).countP (fun x => decide (((words 31).map perm0).prod x = x)) =
    fix0 31 := by
  decide +kernel

theorem fix0_32 : (List.finRange 1).countP (fun x => decide (((words 32).map perm0).prod x = x)) =
    fix0 32 := by
  decide +kernel

theorem fix0_33 : (List.finRange 1).countP (fun x => decide (((words 33).map perm0).prod x = x)) =
    fix0 33 := by
  decide +kernel

theorem fix0_eq (c : Fin 34) :
    (List.finRange 1).countP (fun x => decide (((words c).map perm0).prod x = x)) = fix0 c := by
  fin_cases c
  · exact fix0_0
  · exact fix0_1
  · exact fix0_2
  · exact fix0_3
  · exact fix0_4
  · exact fix0_5
  · exact fix0_6
  · exact fix0_7
  · exact fix0_8
  · exact fix0_9
  · exact fix0_10
  · exact fix0_11
  · exact fix0_12
  · exact fix0_13
  · exact fix0_14
  · exact fix0_15
  · exact fix0_16
  · exact fix0_17
  · exact fix0_18
  · exact fix0_19
  · exact fix0_20
  · exact fix0_21
  · exact fix0_22
  · exact fix0_23
  · exact fix0_24
  · exact fix0_25
  · exact fix0_26
  · exact fix0_27
  · exact fix0_28
  · exact fix0_29
  · exact fix0_30
  · exact fix0_31
  · exact fix0_32
  · exact fix0_33

theorem src0_val (c : Fin 34) : (src0).character (rep c) = GoldenInt.toComplex (val0 c) := by
  rw [src0, rep, permSource_character_eq cs GoldenInt.toComplex perm0 perm0_lift words fix0 fix0_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm1 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm1_lift : CoxeterMatrix.H₄.IsLiftable perm1 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 1. -/
def val1 : Fin 34 → GoldenInt := ![gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 1. -/
def fix1 : Fin 34 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 1: the permutation representation on `2` points. -/
noncomputable def src1 : CharSource CoxeterGroupH4 := permSource cs perm1 perm1_lift

theorem fix1_0 : (List.finRange 2).countP (fun x => decide (((words 0).map perm1).prod x = x)) =
    fix1 0 := by
  decide +kernel

theorem fix1_1 : (List.finRange 2).countP (fun x => decide (((words 1).map perm1).prod x = x)) =
    fix1 1 := by
  decide +kernel

theorem fix1_2 : (List.finRange 2).countP (fun x => decide (((words 2).map perm1).prod x = x)) =
    fix1 2 := by
  decide +kernel

theorem fix1_3 : (List.finRange 2).countP (fun x => decide (((words 3).map perm1).prod x = x)) =
    fix1 3 := by
  decide +kernel

theorem fix1_4 : (List.finRange 2).countP (fun x => decide (((words 4).map perm1).prod x = x)) =
    fix1 4 := by
  decide +kernel

theorem fix1_5 : (List.finRange 2).countP (fun x => decide (((words 5).map perm1).prod x = x)) =
    fix1 5 := by
  decide +kernel

theorem fix1_6 : (List.finRange 2).countP (fun x => decide (((words 6).map perm1).prod x = x)) =
    fix1 6 := by
  decide +kernel

theorem fix1_7 : (List.finRange 2).countP (fun x => decide (((words 7).map perm1).prod x = x)) =
    fix1 7 := by
  decide +kernel

theorem fix1_8 : (List.finRange 2).countP (fun x => decide (((words 8).map perm1).prod x = x)) =
    fix1 8 := by
  decide +kernel

theorem fix1_9 : (List.finRange 2).countP (fun x => decide (((words 9).map perm1).prod x = x)) =
    fix1 9 := by
  decide +kernel

theorem fix1_10 : (List.finRange 2).countP (fun x => decide (((words 10).map perm1).prod x = x)) =
    fix1 10 := by
  decide +kernel

theorem fix1_11 : (List.finRange 2).countP (fun x => decide (((words 11).map perm1).prod x = x)) =
    fix1 11 := by
  decide +kernel

theorem fix1_12 : (List.finRange 2).countP (fun x => decide (((words 12).map perm1).prod x = x)) =
    fix1 12 := by
  decide +kernel

theorem fix1_13 : (List.finRange 2).countP (fun x => decide (((words 13).map perm1).prod x = x)) =
    fix1 13 := by
  decide +kernel

theorem fix1_14 : (List.finRange 2).countP (fun x => decide (((words 14).map perm1).prod x = x)) =
    fix1 14 := by
  decide +kernel

theorem fix1_15 : (List.finRange 2).countP (fun x => decide (((words 15).map perm1).prod x = x)) =
    fix1 15 := by
  decide +kernel

theorem fix1_16 : (List.finRange 2).countP (fun x => decide (((words 16).map perm1).prod x = x)) =
    fix1 16 := by
  decide +kernel

theorem fix1_17 : (List.finRange 2).countP (fun x => decide (((words 17).map perm1).prod x = x)) =
    fix1 17 := by
  decide +kernel

theorem fix1_18 : (List.finRange 2).countP (fun x => decide (((words 18).map perm1).prod x = x)) =
    fix1 18 := by
  decide +kernel

theorem fix1_19 : (List.finRange 2).countP (fun x => decide (((words 19).map perm1).prod x = x)) =
    fix1 19 := by
  decide +kernel

theorem fix1_20 : (List.finRange 2).countP (fun x => decide (((words 20).map perm1).prod x = x)) =
    fix1 20 := by
  decide +kernel

theorem fix1_21 : (List.finRange 2).countP (fun x => decide (((words 21).map perm1).prod x = x)) =
    fix1 21 := by
  decide +kernel

theorem fix1_22 : (List.finRange 2).countP (fun x => decide (((words 22).map perm1).prod x = x)) =
    fix1 22 := by
  decide +kernel

theorem fix1_23 : (List.finRange 2).countP (fun x => decide (((words 23).map perm1).prod x = x)) =
    fix1 23 := by
  decide +kernel

theorem fix1_24 : (List.finRange 2).countP (fun x => decide (((words 24).map perm1).prod x = x)) =
    fix1 24 := by
  decide +kernel

theorem fix1_25 : (List.finRange 2).countP (fun x => decide (((words 25).map perm1).prod x = x)) =
    fix1 25 := by
  decide +kernel

theorem fix1_26 : (List.finRange 2).countP (fun x => decide (((words 26).map perm1).prod x = x)) =
    fix1 26 := by
  decide +kernel

theorem fix1_27 : (List.finRange 2).countP (fun x => decide (((words 27).map perm1).prod x = x)) =
    fix1 27 := by
  decide +kernel

theorem fix1_28 : (List.finRange 2).countP (fun x => decide (((words 28).map perm1).prod x = x)) =
    fix1 28 := by
  decide +kernel

theorem fix1_29 : (List.finRange 2).countP (fun x => decide (((words 29).map perm1).prod x = x)) =
    fix1 29 := by
  decide +kernel

theorem fix1_30 : (List.finRange 2).countP (fun x => decide (((words 30).map perm1).prod x = x)) =
    fix1 30 := by
  decide +kernel

theorem fix1_31 : (List.finRange 2).countP (fun x => decide (((words 31).map perm1).prod x = x)) =
    fix1 31 := by
  decide +kernel

theorem fix1_32 : (List.finRange 2).countP (fun x => decide (((words 32).map perm1).prod x = x)) =
    fix1 32 := by
  decide +kernel

theorem fix1_33 : (List.finRange 2).countP (fun x => decide (((words 33).map perm1).prod x = x)) =
    fix1 33 := by
  decide +kernel

theorem fix1_eq (c : Fin 34) :
    (List.finRange 2).countP (fun x => decide (((words c).map perm1).prod x = x)) = fix1 c := by
  fin_cases c
  · exact fix1_0
  · exact fix1_1
  · exact fix1_2
  · exact fix1_3
  · exact fix1_4
  · exact fix1_5
  · exact fix1_6
  · exact fix1_7
  · exact fix1_8
  · exact fix1_9
  · exact fix1_10
  · exact fix1_11
  · exact fix1_12
  · exact fix1_13
  · exact fix1_14
  · exact fix1_15
  · exact fix1_16
  · exact fix1_17
  · exact fix1_18
  · exact fix1_19
  · exact fix1_20
  · exact fix1_21
  · exact fix1_22
  · exact fix1_23
  · exact fix1_24
  · exact fix1_25
  · exact fix1_26
  · exact fix1_27
  · exact fix1_28
  · exact fix1_29
  · exact fix1_30
  · exact fix1_31
  · exact fix1_32
  · exact fix1_33

theorem src1_val (c : Fin 34) : (src1).character (rep c) = GoldenInt.toComplex (val1 c) := by
  rw [src1, rep, permSource_character_eq cs GoldenInt.toComplex perm1 perm1_lift words fix1 fix1_eq c]
  congr 1
  revert c
  decide +kernel

/-- The matrices of the simple reflections in the source `refl`, as lists of rows. -/
def matL_refl : Fin 4 → List (List GoldenInt) :=
  ![[[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 1 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi 1 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi 0 1, gi 1 0]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 1], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]]]

theorem matL_refl_wf : ∀ a, wfB 4 (matL_refl a) = true := by
  decide +kernel

theorem mat_refl_lift : CoxeterMatrix.H₄.IsLiftable fun a => ofRows 4 (matL_refl a) :=
  isLiftable_of_rows matL_refl matL_refl_wf (by decide +kernel)

/-- The matrix source `refl`. -/
noncomputable def msrc_refl : CharSource CoxeterGroupH4 :=
  matSource cs GoldenInt.toComplex (fun a => ofRows 4 (matL_refl a)) mat_refl_lift

/-- The values of the matrix source `refl`. -/
def mval_refl : Fin 34 → GoldenInt := ![gi 4 0, gi (-4) (0), gi 0 0, gi (-1) (-1), gi 1 1, gi (2) (-1), gi (-2) (1), gi 1 0, gi (-1) (0), gi 0 0, gi (0) (-2), gi 0 2, gi (2) (-2), gi (-2) (2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi 2 0, gi (-2) (0), gi 0 1, gi (0) (-1), gi (1) (-1), gi (-1) (1), gi 0 0, gi 1 0, gi (-1) (0)]

theorem mval_refl_0 : traceL 4 (prodL 4 ((words 0).map matL_refl)) = mval_refl 0 := by
  decide +kernel

theorem mval_refl_1 : traceL 4 (prodL 4 ((words 1).map matL_refl)) = mval_refl 1 := by
  decide +kernel

theorem mval_refl_2 : traceL 4 (prodL 4 ((words 2).map matL_refl)) = mval_refl 2 := by
  decide +kernel

theorem mval_refl_3 : traceL 4 (prodL 4 ((words 3).map matL_refl)) = mval_refl 3 := by
  decide +kernel

theorem mval_refl_4 : traceL 4 (prodL 4 ((words 4).map matL_refl)) = mval_refl 4 := by
  decide +kernel

theorem mval_refl_5 : traceL 4 (prodL 4 ((words 5).map matL_refl)) = mval_refl 5 := by
  decide +kernel

theorem mval_refl_6 : traceL 4 (prodL 4 ((words 6).map matL_refl)) = mval_refl 6 := by
  decide +kernel

theorem mval_refl_7 : traceL 4 (prodL 4 ((words 7).map matL_refl)) = mval_refl 7 := by
  decide +kernel

theorem mval_refl_8 : traceL 4 (prodL 4 ((words 8).map matL_refl)) = mval_refl 8 := by
  decide +kernel

theorem mval_refl_9 : traceL 4 (prodL 4 ((words 9).map matL_refl)) = mval_refl 9 := by
  decide +kernel

theorem mval_refl_10 : traceL 4 (prodL 4 ((words 10).map matL_refl)) = mval_refl 10 := by
  decide +kernel

theorem mval_refl_11 : traceL 4 (prodL 4 ((words 11).map matL_refl)) = mval_refl 11 := by
  decide +kernel

theorem mval_refl_12 : traceL 4 (prodL 4 ((words 12).map matL_refl)) = mval_refl 12 := by
  decide +kernel

theorem mval_refl_13 : traceL 4 (prodL 4 ((words 13).map matL_refl)) = mval_refl 13 := by
  decide +kernel

theorem mval_refl_14 : traceL 4 (prodL 4 ((words 14).map matL_refl)) = mval_refl 14 := by
  decide +kernel

theorem mval_refl_15 : traceL 4 (prodL 4 ((words 15).map matL_refl)) = mval_refl 15 := by
  decide +kernel

theorem mval_refl_16 : traceL 4 (prodL 4 ((words 16).map matL_refl)) = mval_refl 16 := by
  decide +kernel

theorem mval_refl_17 : traceL 4 (prodL 4 ((words 17).map matL_refl)) = mval_refl 17 := by
  decide +kernel

theorem mval_refl_18 : traceL 4 (prodL 4 ((words 18).map matL_refl)) = mval_refl 18 := by
  decide +kernel

theorem mval_refl_19 : traceL 4 (prodL 4 ((words 19).map matL_refl)) = mval_refl 19 := by
  decide +kernel

theorem mval_refl_20 : traceL 4 (prodL 4 ((words 20).map matL_refl)) = mval_refl 20 := by
  decide +kernel

theorem mval_refl_21 : traceL 4 (prodL 4 ((words 21).map matL_refl)) = mval_refl 21 := by
  decide +kernel

theorem mval_refl_22 : traceL 4 (prodL 4 ((words 22).map matL_refl)) = mval_refl 22 := by
  decide +kernel

theorem mval_refl_23 : traceL 4 (prodL 4 ((words 23).map matL_refl)) = mval_refl 23 := by
  decide +kernel

theorem mval_refl_24 : traceL 4 (prodL 4 ((words 24).map matL_refl)) = mval_refl 24 := by
  decide +kernel

theorem mval_refl_25 : traceL 4 (prodL 4 ((words 25).map matL_refl)) = mval_refl 25 := by
  decide +kernel

theorem mval_refl_26 : traceL 4 (prodL 4 ((words 26).map matL_refl)) = mval_refl 26 := by
  decide +kernel

theorem mval_refl_27 : traceL 4 (prodL 4 ((words 27).map matL_refl)) = mval_refl 27 := by
  decide +kernel

theorem mval_refl_28 : traceL 4 (prodL 4 ((words 28).map matL_refl)) = mval_refl 28 := by
  decide +kernel

theorem mval_refl_29 : traceL 4 (prodL 4 ((words 29).map matL_refl)) = mval_refl 29 := by
  decide +kernel

theorem mval_refl_30 : traceL 4 (prodL 4 ((words 30).map matL_refl)) = mval_refl 30 := by
  decide +kernel

theorem mval_refl_31 : traceL 4 (prodL 4 ((words 31).map matL_refl)) = mval_refl 31 := by
  decide +kernel

theorem mval_refl_32 : traceL 4 (prodL 4 ((words 32).map matL_refl)) = mval_refl 32 := by
  decide +kernel

theorem mval_refl_33 : traceL 4 (prodL 4 ((words 33).map matL_refl)) = mval_refl 33 := by
  decide +kernel

theorem mval_refl_eq (c : Fin 34) : traceL 4 (prodL 4 ((words c).map matL_refl)) = mval_refl c := by
  fin_cases c
  · exact mval_refl_0
  · exact mval_refl_1
  · exact mval_refl_2
  · exact mval_refl_3
  · exact mval_refl_4
  · exact mval_refl_5
  · exact mval_refl_6
  · exact mval_refl_7
  · exact mval_refl_8
  · exact mval_refl_9
  · exact mval_refl_10
  · exact mval_refl_11
  · exact mval_refl_12
  · exact mval_refl_13
  · exact mval_refl_14
  · exact mval_refl_15
  · exact mval_refl_16
  · exact mval_refl_17
  · exact mval_refl_18
  · exact mval_refl_19
  · exact mval_refl_20
  · exact mval_refl_21
  · exact mval_refl_22
  · exact mval_refl_23
  · exact mval_refl_24
  · exact mval_refl_25
  · exact mval_refl_26
  · exact mval_refl_27
  · exact mval_refl_28
  · exact mval_refl_29
  · exact mval_refl_30
  · exact mval_refl_31
  · exact mval_refl_32
  · exact mval_refl_33

theorem msrc_refl_val (c : Fin 34) :
    (msrc_refl).character (rep c) = GoldenInt.toComplex (mval_refl c) :=
  matSource_character_eq_of_rows cs GoldenInt.toComplex matL_refl matL_refl_wf mat_refl_lift words
    mval_refl mval_refl_eq c

/-- The source 2: the matrices `refl`. -/
noncomputable def src2 : CharSource CoxeterGroupH4 := msrc_refl

/-- The values of the source 2. -/
def val2 : Fin 34 → GoldenInt := mval_refl

theorem src2_val (c : Fin 34) : (src2).character (rep c) = GoldenInt.toComplex (val2 c) :=
  msrc_refl_val c

/-- The matrices of the simple reflections in the source `reflc`, as lists of rows. -/
def matL_reflc : Fin 4 → List (List GoldenInt) :=
  ![[[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 1 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi 1 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi (1) (-1), gi 1 0]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi (1) (-1)], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]]]

theorem matL_reflc_wf : ∀ a, wfB 4 (matL_reflc a) = true := by
  decide +kernel

theorem mat_reflc_lift : CoxeterMatrix.H₄.IsLiftable fun a => ofRows 4 (matL_reflc a) :=
  isLiftable_of_rows matL_reflc matL_reflc_wf (by decide +kernel)

/-- The matrix source `reflc`. -/
noncomputable def msrc_reflc : CharSource CoxeterGroupH4 :=
  matSource cs GoldenInt.toComplex (fun a => ofRows 4 (matL_reflc a)) mat_reflc_lift

/-- The values of the matrix source `reflc`. -/
def mval_reflc : Fin 34 → GoldenInt := ![gi 4 0, gi (-4) (0), gi 0 0, gi (-2) (1), gi (2) (-1), gi 1 1, gi (-1) (-1), gi 1 0, gi (-1) (0), gi 0 0, gi (-2) (2), gi (2) (-2), gi 0 2, gi (0) (-2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi 2 0, gi (-2) (0), gi (1) (-1), gi (-1) (1), gi 0 1, gi (0) (-1), gi 0 0, gi 1 0, gi (-1) (0)]

theorem mval_reflc_0 : traceL 4 (prodL 4 ((words 0).map matL_reflc)) = mval_reflc 0 := by
  decide +kernel

theorem mval_reflc_1 : traceL 4 (prodL 4 ((words 1).map matL_reflc)) = mval_reflc 1 := by
  decide +kernel

theorem mval_reflc_2 : traceL 4 (prodL 4 ((words 2).map matL_reflc)) = mval_reflc 2 := by
  decide +kernel

theorem mval_reflc_3 : traceL 4 (prodL 4 ((words 3).map matL_reflc)) = mval_reflc 3 := by
  decide +kernel

theorem mval_reflc_4 : traceL 4 (prodL 4 ((words 4).map matL_reflc)) = mval_reflc 4 := by
  decide +kernel

theorem mval_reflc_5 : traceL 4 (prodL 4 ((words 5).map matL_reflc)) = mval_reflc 5 := by
  decide +kernel

theorem mval_reflc_6 : traceL 4 (prodL 4 ((words 6).map matL_reflc)) = mval_reflc 6 := by
  decide +kernel

theorem mval_reflc_7 : traceL 4 (prodL 4 ((words 7).map matL_reflc)) = mval_reflc 7 := by
  decide +kernel

theorem mval_reflc_8 : traceL 4 (prodL 4 ((words 8).map matL_reflc)) = mval_reflc 8 := by
  decide +kernel

theorem mval_reflc_9 : traceL 4 (prodL 4 ((words 9).map matL_reflc)) = mval_reflc 9 := by
  decide +kernel

theorem mval_reflc_10 : traceL 4 (prodL 4 ((words 10).map matL_reflc)) = mval_reflc 10 := by
  decide +kernel

theorem mval_reflc_11 : traceL 4 (prodL 4 ((words 11).map matL_reflc)) = mval_reflc 11 := by
  decide +kernel

theorem mval_reflc_12 : traceL 4 (prodL 4 ((words 12).map matL_reflc)) = mval_reflc 12 := by
  decide +kernel

theorem mval_reflc_13 : traceL 4 (prodL 4 ((words 13).map matL_reflc)) = mval_reflc 13 := by
  decide +kernel

theorem mval_reflc_14 : traceL 4 (prodL 4 ((words 14).map matL_reflc)) = mval_reflc 14 := by
  decide +kernel

theorem mval_reflc_15 : traceL 4 (prodL 4 ((words 15).map matL_reflc)) = mval_reflc 15 := by
  decide +kernel

theorem mval_reflc_16 : traceL 4 (prodL 4 ((words 16).map matL_reflc)) = mval_reflc 16 := by
  decide +kernel

theorem mval_reflc_17 : traceL 4 (prodL 4 ((words 17).map matL_reflc)) = mval_reflc 17 := by
  decide +kernel

theorem mval_reflc_18 : traceL 4 (prodL 4 ((words 18).map matL_reflc)) = mval_reflc 18 := by
  decide +kernel

theorem mval_reflc_19 : traceL 4 (prodL 4 ((words 19).map matL_reflc)) = mval_reflc 19 := by
  decide +kernel

theorem mval_reflc_20 : traceL 4 (prodL 4 ((words 20).map matL_reflc)) = mval_reflc 20 := by
  decide +kernel

theorem mval_reflc_21 : traceL 4 (prodL 4 ((words 21).map matL_reflc)) = mval_reflc 21 := by
  decide +kernel

theorem mval_reflc_22 : traceL 4 (prodL 4 ((words 22).map matL_reflc)) = mval_reflc 22 := by
  decide +kernel

theorem mval_reflc_23 : traceL 4 (prodL 4 ((words 23).map matL_reflc)) = mval_reflc 23 := by
  decide +kernel

theorem mval_reflc_24 : traceL 4 (prodL 4 ((words 24).map matL_reflc)) = mval_reflc 24 := by
  decide +kernel

theorem mval_reflc_25 : traceL 4 (prodL 4 ((words 25).map matL_reflc)) = mval_reflc 25 := by
  decide +kernel

theorem mval_reflc_26 : traceL 4 (prodL 4 ((words 26).map matL_reflc)) = mval_reflc 26 := by
  decide +kernel

theorem mval_reflc_27 : traceL 4 (prodL 4 ((words 27).map matL_reflc)) = mval_reflc 27 := by
  decide +kernel

theorem mval_reflc_28 : traceL 4 (prodL 4 ((words 28).map matL_reflc)) = mval_reflc 28 := by
  decide +kernel

theorem mval_reflc_29 : traceL 4 (prodL 4 ((words 29).map matL_reflc)) = mval_reflc 29 := by
  decide +kernel

theorem mval_reflc_30 : traceL 4 (prodL 4 ((words 30).map matL_reflc)) = mval_reflc 30 := by
  decide +kernel

theorem mval_reflc_31 : traceL 4 (prodL 4 ((words 31).map matL_reflc)) = mval_reflc 31 := by
  decide +kernel

theorem mval_reflc_32 : traceL 4 (prodL 4 ((words 32).map matL_reflc)) = mval_reflc 32 := by
  decide +kernel

theorem mval_reflc_33 : traceL 4 (prodL 4 ((words 33).map matL_reflc)) = mval_reflc 33 := by
  decide +kernel

theorem mval_reflc_eq (c : Fin 34) : traceL 4 (prodL 4 ((words c).map matL_reflc)) = mval_reflc c := by
  fin_cases c
  · exact mval_reflc_0
  · exact mval_reflc_1
  · exact mval_reflc_2
  · exact mval_reflc_3
  · exact mval_reflc_4
  · exact mval_reflc_5
  · exact mval_reflc_6
  · exact mval_reflc_7
  · exact mval_reflc_8
  · exact mval_reflc_9
  · exact mval_reflc_10
  · exact mval_reflc_11
  · exact mval_reflc_12
  · exact mval_reflc_13
  · exact mval_reflc_14
  · exact mval_reflc_15
  · exact mval_reflc_16
  · exact mval_reflc_17
  · exact mval_reflc_18
  · exact mval_reflc_19
  · exact mval_reflc_20
  · exact mval_reflc_21
  · exact mval_reflc_22
  · exact mval_reflc_23
  · exact mval_reflc_24
  · exact mval_reflc_25
  · exact mval_reflc_26
  · exact mval_reflc_27
  · exact mval_reflc_28
  · exact mval_reflc_29
  · exact mval_reflc_30
  · exact mval_reflc_31
  · exact mval_reflc_32
  · exact mval_reflc_33

theorem msrc_reflc_val (c : Fin 34) :
    (msrc_reflc).character (rep c) = GoldenInt.toComplex (mval_reflc c) :=
  matSource_character_eq_of_rows cs GoldenInt.toComplex matL_reflc matL_reflc_wf mat_reflc_lift words
    mval_reflc mval_reflc_eq c

/-- The source 3: the matrices `reflc`. -/
noncomputable def src3 : CharSource CoxeterGroupH4 := msrc_reflc

/-- The values of the source 3. -/
def val3 : Fin 34 → GoldenInt := mval_reflc

theorem src3_val (c : Fin 34) : (src3).character (rep c) = GoldenInt.toComplex (val3 c) :=
  msrc_reflc_val c

/-- The matrices of the simple reflections in the source `ext2c`, as lists of rows. -/
def matL_ext2c : Fin 4 → List (List GoldenInt) :=
  ![[[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 1 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0]],
    [[gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi (1) (-1), gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi (1) (-1), gi 1 0, gi 1 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi (1) (-1), gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (1) (-1), gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]]]

theorem matL_ext2c_wf : ∀ a, wfB 6 (matL_ext2c a) = true := by
  decide +kernel

theorem mat_ext2c_lift : CoxeterMatrix.H₄.IsLiftable fun a => ofRows 6 (matL_ext2c a) :=
  isLiftable_of_rows matL_ext2c matL_ext2c_wf (by decide +kernel)

/-- The matrix source `ext2c`. -/
noncomputable def msrc_ext2c : CharSource CoxeterGroupH4 :=
  matSource cs GoldenInt.toComplex (fun a => ofRows 6 (matL_ext2c a)) mat_ext2c_lift

/-- The values of the matrix source `ext2c`. -/
def mval_ext2c : Fin 34 → GoldenInt := ![gi 6 0, gi 6 0, gi (-2) (0), gi (2) (-2), gi (2) (-2), gi 0 2, gi 0 2, gi 0 0, gi 0 0, gi 2 0, gi (4) (-1), gi (4) (-1), gi 3 1, gi 3 1, gi 3 0, gi 3 0, gi (0) (-1), gi (-1) (1), gi (-1) (0), gi 1 0, gi 1 0, gi (1) (-1), gi (1) (-1), gi 0 1, gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

theorem mval_ext2c_0 : traceL 6 (prodL 6 ((words 0).map matL_ext2c)) = mval_ext2c 0 := by
  decide +kernel

theorem mval_ext2c_1 : traceL 6 (prodL 6 ((words 1).map matL_ext2c)) = mval_ext2c 1 := by
  decide +kernel

theorem mval_ext2c_2 : traceL 6 (prodL 6 ((words 2).map matL_ext2c)) = mval_ext2c 2 := by
  decide +kernel

theorem mval_ext2c_3 : traceL 6 (prodL 6 ((words 3).map matL_ext2c)) = mval_ext2c 3 := by
  decide +kernel

theorem mval_ext2c_4 : traceL 6 (prodL 6 ((words 4).map matL_ext2c)) = mval_ext2c 4 := by
  decide +kernel

theorem mval_ext2c_5 : traceL 6 (prodL 6 ((words 5).map matL_ext2c)) = mval_ext2c 5 := by
  decide +kernel

theorem mval_ext2c_6 : traceL 6 (prodL 6 ((words 6).map matL_ext2c)) = mval_ext2c 6 := by
  decide +kernel

theorem mval_ext2c_7 : traceL 6 (prodL 6 ((words 7).map matL_ext2c)) = mval_ext2c 7 := by
  decide +kernel

theorem mval_ext2c_8 : traceL 6 (prodL 6 ((words 8).map matL_ext2c)) = mval_ext2c 8 := by
  decide +kernel

theorem mval_ext2c_9 : traceL 6 (prodL 6 ((words 9).map matL_ext2c)) = mval_ext2c 9 := by
  decide +kernel

theorem mval_ext2c_10 : traceL 6 (prodL 6 ((words 10).map matL_ext2c)) = mval_ext2c 10 := by
  decide +kernel

theorem mval_ext2c_11 : traceL 6 (prodL 6 ((words 11).map matL_ext2c)) = mval_ext2c 11 := by
  decide +kernel

theorem mval_ext2c_12 : traceL 6 (prodL 6 ((words 12).map matL_ext2c)) = mval_ext2c 12 := by
  decide +kernel

theorem mval_ext2c_13 : traceL 6 (prodL 6 ((words 13).map matL_ext2c)) = mval_ext2c 13 := by
  decide +kernel

theorem mval_ext2c_14 : traceL 6 (prodL 6 ((words 14).map matL_ext2c)) = mval_ext2c 14 := by
  decide +kernel

theorem mval_ext2c_15 : traceL 6 (prodL 6 ((words 15).map matL_ext2c)) = mval_ext2c 15 := by
  decide +kernel

theorem mval_ext2c_16 : traceL 6 (prodL 6 ((words 16).map matL_ext2c)) = mval_ext2c 16 := by
  decide +kernel

theorem mval_ext2c_17 : traceL 6 (prodL 6 ((words 17).map matL_ext2c)) = mval_ext2c 17 := by
  decide +kernel

theorem mval_ext2c_18 : traceL 6 (prodL 6 ((words 18).map matL_ext2c)) = mval_ext2c 18 := by
  decide +kernel

theorem mval_ext2c_19 : traceL 6 (prodL 6 ((words 19).map matL_ext2c)) = mval_ext2c 19 := by
  decide +kernel

theorem mval_ext2c_20 : traceL 6 (prodL 6 ((words 20).map matL_ext2c)) = mval_ext2c 20 := by
  decide +kernel

theorem mval_ext2c_21 : traceL 6 (prodL 6 ((words 21).map matL_ext2c)) = mval_ext2c 21 := by
  decide +kernel

theorem mval_ext2c_22 : traceL 6 (prodL 6 ((words 22).map matL_ext2c)) = mval_ext2c 22 := by
  decide +kernel

theorem mval_ext2c_23 : traceL 6 (prodL 6 ((words 23).map matL_ext2c)) = mval_ext2c 23 := by
  decide +kernel

theorem mval_ext2c_24 : traceL 6 (prodL 6 ((words 24).map matL_ext2c)) = mval_ext2c 24 := by
  decide +kernel

theorem mval_ext2c_25 : traceL 6 (prodL 6 ((words 25).map matL_ext2c)) = mval_ext2c 25 := by
  decide +kernel

theorem mval_ext2c_26 : traceL 6 (prodL 6 ((words 26).map matL_ext2c)) = mval_ext2c 26 := by
  decide +kernel

theorem mval_ext2c_27 : traceL 6 (prodL 6 ((words 27).map matL_ext2c)) = mval_ext2c 27 := by
  decide +kernel

theorem mval_ext2c_28 : traceL 6 (prodL 6 ((words 28).map matL_ext2c)) = mval_ext2c 28 := by
  decide +kernel

theorem mval_ext2c_29 : traceL 6 (prodL 6 ((words 29).map matL_ext2c)) = mval_ext2c 29 := by
  decide +kernel

theorem mval_ext2c_30 : traceL 6 (prodL 6 ((words 30).map matL_ext2c)) = mval_ext2c 30 := by
  decide +kernel

theorem mval_ext2c_31 : traceL 6 (prodL 6 ((words 31).map matL_ext2c)) = mval_ext2c 31 := by
  decide +kernel

theorem mval_ext2c_32 : traceL 6 (prodL 6 ((words 32).map matL_ext2c)) = mval_ext2c 32 := by
  decide +kernel

theorem mval_ext2c_33 : traceL 6 (prodL 6 ((words 33).map matL_ext2c)) = mval_ext2c 33 := by
  decide +kernel

theorem mval_ext2c_eq (c : Fin 34) : traceL 6 (prodL 6 ((words c).map matL_ext2c)) = mval_ext2c c := by
  fin_cases c
  · exact mval_ext2c_0
  · exact mval_ext2c_1
  · exact mval_ext2c_2
  · exact mval_ext2c_3
  · exact mval_ext2c_4
  · exact mval_ext2c_5
  · exact mval_ext2c_6
  · exact mval_ext2c_7
  · exact mval_ext2c_8
  · exact mval_ext2c_9
  · exact mval_ext2c_10
  · exact mval_ext2c_11
  · exact mval_ext2c_12
  · exact mval_ext2c_13
  · exact mval_ext2c_14
  · exact mval_ext2c_15
  · exact mval_ext2c_16
  · exact mval_ext2c_17
  · exact mval_ext2c_18
  · exact mval_ext2c_19
  · exact mval_ext2c_20
  · exact mval_ext2c_21
  · exact mval_ext2c_22
  · exact mval_ext2c_23
  · exact mval_ext2c_24
  · exact mval_ext2c_25
  · exact mval_ext2c_26
  · exact mval_ext2c_27
  · exact mval_ext2c_28
  · exact mval_ext2c_29
  · exact mval_ext2c_30
  · exact mval_ext2c_31
  · exact mval_ext2c_32
  · exact mval_ext2c_33

theorem msrc_ext2c_val (c : Fin 34) :
    (msrc_ext2c).character (rep c) = GoldenInt.toComplex (mval_ext2c c) :=
  matSource_character_eq_of_rows cs GoldenInt.toComplex matL_ext2c matL_ext2c_wf mat_ext2c_lift words
    mval_ext2c mval_ext2c_eq c

/-- The source 4: the matrices `ext2c`. -/
noncomputable def src4 : CharSource CoxeterGroupH4 := msrc_ext2c

/-- The values of the source 4. -/
def val4 : Fin 34 → GoldenInt := mval_ext2c

theorem src4_val (c : Fin 34) : (src4).character (rep c) = GoldenInt.toComplex (val4 c) :=
  msrc_ext2c_val c

/-- The matrices of the simple reflections in the source `ext2`, as lists of rows. -/
def matL_ext2 : Fin 4 → List (List GoldenInt) :=
  ![[[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0]],
    [[gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 1 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0]],
    [[gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 1, gi 1 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 1, gi 1 0, gi 1 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]],
    [[gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 1 0, gi 0 1, gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 0 1, gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 0 0], [gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0)]]]

theorem matL_ext2_wf : ∀ a, wfB 6 (matL_ext2 a) = true := by
  decide +kernel

theorem mat_ext2_lift : CoxeterMatrix.H₄.IsLiftable fun a => ofRows 6 (matL_ext2 a) :=
  isLiftable_of_rows matL_ext2 matL_ext2_wf (by decide +kernel)

/-- The matrix source `ext2`. -/
noncomputable def msrc_ext2 : CharSource CoxeterGroupH4 :=
  matSource cs GoldenInt.toComplex (fun a => ofRows 6 (matL_ext2 a)) mat_ext2_lift

/-- The values of the matrix source `ext2`. -/
def mval_ext2 : Fin 34 → GoldenInt := ![gi 6 0, gi 6 0, gi (-2) (0), gi 0 2, gi 0 2, gi (2) (-2), gi (2) (-2), gi 0 0, gi 0 0, gi 2 0, gi 3 1, gi 3 1, gi (4) (-1), gi (4) (-1), gi 3 0, gi 3 0, gi (-1) (1), gi (0) (-1), gi (-1) (0), gi 1 0, gi 1 0, gi 0 1, gi 0 1, gi (1) (-1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

theorem mval_ext2_0 : traceL 6 (prodL 6 ((words 0).map matL_ext2)) = mval_ext2 0 := by
  decide +kernel

theorem mval_ext2_1 : traceL 6 (prodL 6 ((words 1).map matL_ext2)) = mval_ext2 1 := by
  decide +kernel

theorem mval_ext2_2 : traceL 6 (prodL 6 ((words 2).map matL_ext2)) = mval_ext2 2 := by
  decide +kernel

theorem mval_ext2_3 : traceL 6 (prodL 6 ((words 3).map matL_ext2)) = mval_ext2 3 := by
  decide +kernel

theorem mval_ext2_4 : traceL 6 (prodL 6 ((words 4).map matL_ext2)) = mval_ext2 4 := by
  decide +kernel

theorem mval_ext2_5 : traceL 6 (prodL 6 ((words 5).map matL_ext2)) = mval_ext2 5 := by
  decide +kernel

theorem mval_ext2_6 : traceL 6 (prodL 6 ((words 6).map matL_ext2)) = mval_ext2 6 := by
  decide +kernel

theorem mval_ext2_7 : traceL 6 (prodL 6 ((words 7).map matL_ext2)) = mval_ext2 7 := by
  decide +kernel

theorem mval_ext2_8 : traceL 6 (prodL 6 ((words 8).map matL_ext2)) = mval_ext2 8 := by
  decide +kernel

theorem mval_ext2_9 : traceL 6 (prodL 6 ((words 9).map matL_ext2)) = mval_ext2 9 := by
  decide +kernel

theorem mval_ext2_10 : traceL 6 (prodL 6 ((words 10).map matL_ext2)) = mval_ext2 10 := by
  decide +kernel

theorem mval_ext2_11 : traceL 6 (prodL 6 ((words 11).map matL_ext2)) = mval_ext2 11 := by
  decide +kernel

theorem mval_ext2_12 : traceL 6 (prodL 6 ((words 12).map matL_ext2)) = mval_ext2 12 := by
  decide +kernel

theorem mval_ext2_13 : traceL 6 (prodL 6 ((words 13).map matL_ext2)) = mval_ext2 13 := by
  decide +kernel

theorem mval_ext2_14 : traceL 6 (prodL 6 ((words 14).map matL_ext2)) = mval_ext2 14 := by
  decide +kernel

theorem mval_ext2_15 : traceL 6 (prodL 6 ((words 15).map matL_ext2)) = mval_ext2 15 := by
  decide +kernel

theorem mval_ext2_16 : traceL 6 (prodL 6 ((words 16).map matL_ext2)) = mval_ext2 16 := by
  decide +kernel

theorem mval_ext2_17 : traceL 6 (prodL 6 ((words 17).map matL_ext2)) = mval_ext2 17 := by
  decide +kernel

theorem mval_ext2_18 : traceL 6 (prodL 6 ((words 18).map matL_ext2)) = mval_ext2 18 := by
  decide +kernel

theorem mval_ext2_19 : traceL 6 (prodL 6 ((words 19).map matL_ext2)) = mval_ext2 19 := by
  decide +kernel

theorem mval_ext2_20 : traceL 6 (prodL 6 ((words 20).map matL_ext2)) = mval_ext2 20 := by
  decide +kernel

theorem mval_ext2_21 : traceL 6 (prodL 6 ((words 21).map matL_ext2)) = mval_ext2 21 := by
  decide +kernel

theorem mval_ext2_22 : traceL 6 (prodL 6 ((words 22).map matL_ext2)) = mval_ext2 22 := by
  decide +kernel

theorem mval_ext2_23 : traceL 6 (prodL 6 ((words 23).map matL_ext2)) = mval_ext2 23 := by
  decide +kernel

theorem mval_ext2_24 : traceL 6 (prodL 6 ((words 24).map matL_ext2)) = mval_ext2 24 := by
  decide +kernel

theorem mval_ext2_25 : traceL 6 (prodL 6 ((words 25).map matL_ext2)) = mval_ext2 25 := by
  decide +kernel

theorem mval_ext2_26 : traceL 6 (prodL 6 ((words 26).map matL_ext2)) = mval_ext2 26 := by
  decide +kernel

theorem mval_ext2_27 : traceL 6 (prodL 6 ((words 27).map matL_ext2)) = mval_ext2 27 := by
  decide +kernel

theorem mval_ext2_28 : traceL 6 (prodL 6 ((words 28).map matL_ext2)) = mval_ext2 28 := by
  decide +kernel

theorem mval_ext2_29 : traceL 6 (prodL 6 ((words 29).map matL_ext2)) = mval_ext2 29 := by
  decide +kernel

theorem mval_ext2_30 : traceL 6 (prodL 6 ((words 30).map matL_ext2)) = mval_ext2 30 := by
  decide +kernel

theorem mval_ext2_31 : traceL 6 (prodL 6 ((words 31).map matL_ext2)) = mval_ext2 31 := by
  decide +kernel

theorem mval_ext2_32 : traceL 6 (prodL 6 ((words 32).map matL_ext2)) = mval_ext2 32 := by
  decide +kernel

theorem mval_ext2_33 : traceL 6 (prodL 6 ((words 33).map matL_ext2)) = mval_ext2 33 := by
  decide +kernel

theorem mval_ext2_eq (c : Fin 34) : traceL 6 (prodL 6 ((words c).map matL_ext2)) = mval_ext2 c := by
  fin_cases c
  · exact mval_ext2_0
  · exact mval_ext2_1
  · exact mval_ext2_2
  · exact mval_ext2_3
  · exact mval_ext2_4
  · exact mval_ext2_5
  · exact mval_ext2_6
  · exact mval_ext2_7
  · exact mval_ext2_8
  · exact mval_ext2_9
  · exact mval_ext2_10
  · exact mval_ext2_11
  · exact mval_ext2_12
  · exact mval_ext2_13
  · exact mval_ext2_14
  · exact mval_ext2_15
  · exact mval_ext2_16
  · exact mval_ext2_17
  · exact mval_ext2_18
  · exact mval_ext2_19
  · exact mval_ext2_20
  · exact mval_ext2_21
  · exact mval_ext2_22
  · exact mval_ext2_23
  · exact mval_ext2_24
  · exact mval_ext2_25
  · exact mval_ext2_26
  · exact mval_ext2_27
  · exact mval_ext2_28
  · exact mval_ext2_29
  · exact mval_ext2_30
  · exact mval_ext2_31
  · exact mval_ext2_32
  · exact mval_ext2_33

theorem msrc_ext2_val (c : Fin 34) :
    (msrc_ext2).character (rep c) = GoldenInt.toComplex (mval_ext2 c) :=
  matSource_character_eq_of_rows cs GoldenInt.toComplex matL_ext2 matL_ext2_wf mat_ext2_lift words
    mval_ext2 mval_ext2_eq c

/-- The source 5: the matrices `ext2`. -/
noncomputable def src5 : CharSource CoxeterGroupH4 := msrc_ext2

/-- The values of the source 5. -/
def val5 : Fin 34 → GoldenInt := mval_ext2

theorem src5_val (c : Fin 34) : (src5).character (rep c) = GoldenInt.toComplex (val5 c) :=
  msrc_ext2_val c

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm6 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm6_lift : CoxeterMatrix.H₄.IsLiftable perm6 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `2` points of the source 6. -/
def fix6 : Fin 34 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 6. -/
def val6 : Fin 34 → GoldenInt := ![gi 8 0, gi (-8) (0), gi 0 0, gi (-4) (2), gi (4) (-2), gi 2 2, gi (-2) (-2), gi 2 0, gi (-2) (0), gi 0 0, gi (-4) (4), gi (4) (-4), gi 0 4, gi (0) (-4), gi (-4) (0), gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi (-2) (2), gi (2) (-2), gi (0) (-2), gi 0 2, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 6: the product of the matrices `reflc` and the permutations on `2` points. -/
noncomputable def src6 : CharSource CoxeterGroupH4 := (msrc_reflc).kron (permSource cs perm6 perm6_lift)

theorem fix6_0 : (List.finRange 2).countP (fun x => decide (((words 0).map perm6).prod x = x)) =
    fix6 0 := by
  decide +kernel

theorem fix6_1 : (List.finRange 2).countP (fun x => decide (((words 1).map perm6).prod x = x)) =
    fix6 1 := by
  decide +kernel

theorem fix6_2 : (List.finRange 2).countP (fun x => decide (((words 2).map perm6).prod x = x)) =
    fix6 2 := by
  decide +kernel

theorem fix6_3 : (List.finRange 2).countP (fun x => decide (((words 3).map perm6).prod x = x)) =
    fix6 3 := by
  decide +kernel

theorem fix6_4 : (List.finRange 2).countP (fun x => decide (((words 4).map perm6).prod x = x)) =
    fix6 4 := by
  decide +kernel

theorem fix6_5 : (List.finRange 2).countP (fun x => decide (((words 5).map perm6).prod x = x)) =
    fix6 5 := by
  decide +kernel

theorem fix6_6 : (List.finRange 2).countP (fun x => decide (((words 6).map perm6).prod x = x)) =
    fix6 6 := by
  decide +kernel

theorem fix6_7 : (List.finRange 2).countP (fun x => decide (((words 7).map perm6).prod x = x)) =
    fix6 7 := by
  decide +kernel

theorem fix6_8 : (List.finRange 2).countP (fun x => decide (((words 8).map perm6).prod x = x)) =
    fix6 8 := by
  decide +kernel

theorem fix6_9 : (List.finRange 2).countP (fun x => decide (((words 9).map perm6).prod x = x)) =
    fix6 9 := by
  decide +kernel

theorem fix6_10 : (List.finRange 2).countP (fun x => decide (((words 10).map perm6).prod x = x)) =
    fix6 10 := by
  decide +kernel

theorem fix6_11 : (List.finRange 2).countP (fun x => decide (((words 11).map perm6).prod x = x)) =
    fix6 11 := by
  decide +kernel

theorem fix6_12 : (List.finRange 2).countP (fun x => decide (((words 12).map perm6).prod x = x)) =
    fix6 12 := by
  decide +kernel

theorem fix6_13 : (List.finRange 2).countP (fun x => decide (((words 13).map perm6).prod x = x)) =
    fix6 13 := by
  decide +kernel

theorem fix6_14 : (List.finRange 2).countP (fun x => decide (((words 14).map perm6).prod x = x)) =
    fix6 14 := by
  decide +kernel

theorem fix6_15 : (List.finRange 2).countP (fun x => decide (((words 15).map perm6).prod x = x)) =
    fix6 15 := by
  decide +kernel

theorem fix6_16 : (List.finRange 2).countP (fun x => decide (((words 16).map perm6).prod x = x)) =
    fix6 16 := by
  decide +kernel

theorem fix6_17 : (List.finRange 2).countP (fun x => decide (((words 17).map perm6).prod x = x)) =
    fix6 17 := by
  decide +kernel

theorem fix6_18 : (List.finRange 2).countP (fun x => decide (((words 18).map perm6).prod x = x)) =
    fix6 18 := by
  decide +kernel

theorem fix6_19 : (List.finRange 2).countP (fun x => decide (((words 19).map perm6).prod x = x)) =
    fix6 19 := by
  decide +kernel

theorem fix6_20 : (List.finRange 2).countP (fun x => decide (((words 20).map perm6).prod x = x)) =
    fix6 20 := by
  decide +kernel

theorem fix6_21 : (List.finRange 2).countP (fun x => decide (((words 21).map perm6).prod x = x)) =
    fix6 21 := by
  decide +kernel

theorem fix6_22 : (List.finRange 2).countP (fun x => decide (((words 22).map perm6).prod x = x)) =
    fix6 22 := by
  decide +kernel

theorem fix6_23 : (List.finRange 2).countP (fun x => decide (((words 23).map perm6).prod x = x)) =
    fix6 23 := by
  decide +kernel

theorem fix6_24 : (List.finRange 2).countP (fun x => decide (((words 24).map perm6).prod x = x)) =
    fix6 24 := by
  decide +kernel

theorem fix6_25 : (List.finRange 2).countP (fun x => decide (((words 25).map perm6).prod x = x)) =
    fix6 25 := by
  decide +kernel

theorem fix6_26 : (List.finRange 2).countP (fun x => decide (((words 26).map perm6).prod x = x)) =
    fix6 26 := by
  decide +kernel

theorem fix6_27 : (List.finRange 2).countP (fun x => decide (((words 27).map perm6).prod x = x)) =
    fix6 27 := by
  decide +kernel

theorem fix6_28 : (List.finRange 2).countP (fun x => decide (((words 28).map perm6).prod x = x)) =
    fix6 28 := by
  decide +kernel

theorem fix6_29 : (List.finRange 2).countP (fun x => decide (((words 29).map perm6).prod x = x)) =
    fix6 29 := by
  decide +kernel

theorem fix6_30 : (List.finRange 2).countP (fun x => decide (((words 30).map perm6).prod x = x)) =
    fix6 30 := by
  decide +kernel

theorem fix6_31 : (List.finRange 2).countP (fun x => decide (((words 31).map perm6).prod x = x)) =
    fix6 31 := by
  decide +kernel

theorem fix6_32 : (List.finRange 2).countP (fun x => decide (((words 32).map perm6).prod x = x)) =
    fix6 32 := by
  decide +kernel

theorem fix6_33 : (List.finRange 2).countP (fun x => decide (((words 33).map perm6).prod x = x)) =
    fix6 33 := by
  decide +kernel

theorem fix6_eq (c : Fin 34) :
    (List.finRange 2).countP (fun x => decide (((words c).map perm6).prod x = x)) = fix6 c := by
  fin_cases c
  · exact fix6_0
  · exact fix6_1
  · exact fix6_2
  · exact fix6_3
  · exact fix6_4
  · exact fix6_5
  · exact fix6_6
  · exact fix6_7
  · exact fix6_8
  · exact fix6_9
  · exact fix6_10
  · exact fix6_11
  · exact fix6_12
  · exact fix6_13
  · exact fix6_14
  · exact fix6_15
  · exact fix6_16
  · exact fix6_17
  · exact fix6_18
  · exact fix6_19
  · exact fix6_20
  · exact fix6_21
  · exact fix6_22
  · exact fix6_23
  · exact fix6_24
  · exact fix6_25
  · exact fix6_26
  · exact fix6_27
  · exact fix6_28
  · exact fix6_29
  · exact fix6_30
  · exact fix6_31
  · exact fix6_32
  · exact fix6_33

theorem src6_val (c : Fin 34) : (src6).character (rep c) = GoldenInt.toComplex (val6 c) := by
  rw [src6, CharSource.character_kron, msrc_reflc_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm6 perm6_lift words fix6 fix6_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm7 : Fin 4 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm7_lift : CoxeterMatrix.H₄.IsLiftable perm7 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `2` points of the source 7. -/
def fix7 : Fin 34 → ℕ := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 7. -/
def val7 : Fin 34 → GoldenInt := ![gi 8 0, gi (-8) (0), gi 0 0, gi (-2) (-2), gi 2 2, gi (4) (-2), gi (-4) (2), gi 2 0, gi (-2) (0), gi 0 0, gi (0) (-4), gi 0 4, gi (4) (-4), gi (-4) (4), gi (-4) (0), gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi (0) (-2), gi 0 2, gi (-2) (2), gi (2) (-2), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 7: the product of the matrices `refl` and the permutations on `2` points. -/
noncomputable def src7 : CharSource CoxeterGroupH4 := (msrc_refl).kron (permSource cs perm7 perm7_lift)

theorem fix7_0 : (List.finRange 2).countP (fun x => decide (((words 0).map perm7).prod x = x)) =
    fix7 0 := by
  decide +kernel

theorem fix7_1 : (List.finRange 2).countP (fun x => decide (((words 1).map perm7).prod x = x)) =
    fix7 1 := by
  decide +kernel

theorem fix7_2 : (List.finRange 2).countP (fun x => decide (((words 2).map perm7).prod x = x)) =
    fix7 2 := by
  decide +kernel

theorem fix7_3 : (List.finRange 2).countP (fun x => decide (((words 3).map perm7).prod x = x)) =
    fix7 3 := by
  decide +kernel

theorem fix7_4 : (List.finRange 2).countP (fun x => decide (((words 4).map perm7).prod x = x)) =
    fix7 4 := by
  decide +kernel

theorem fix7_5 : (List.finRange 2).countP (fun x => decide (((words 5).map perm7).prod x = x)) =
    fix7 5 := by
  decide +kernel

theorem fix7_6 : (List.finRange 2).countP (fun x => decide (((words 6).map perm7).prod x = x)) =
    fix7 6 := by
  decide +kernel

theorem fix7_7 : (List.finRange 2).countP (fun x => decide (((words 7).map perm7).prod x = x)) =
    fix7 7 := by
  decide +kernel

theorem fix7_8 : (List.finRange 2).countP (fun x => decide (((words 8).map perm7).prod x = x)) =
    fix7 8 := by
  decide +kernel

theorem fix7_9 : (List.finRange 2).countP (fun x => decide (((words 9).map perm7).prod x = x)) =
    fix7 9 := by
  decide +kernel

theorem fix7_10 : (List.finRange 2).countP (fun x => decide (((words 10).map perm7).prod x = x)) =
    fix7 10 := by
  decide +kernel

theorem fix7_11 : (List.finRange 2).countP (fun x => decide (((words 11).map perm7).prod x = x)) =
    fix7 11 := by
  decide +kernel

theorem fix7_12 : (List.finRange 2).countP (fun x => decide (((words 12).map perm7).prod x = x)) =
    fix7 12 := by
  decide +kernel

theorem fix7_13 : (List.finRange 2).countP (fun x => decide (((words 13).map perm7).prod x = x)) =
    fix7 13 := by
  decide +kernel

theorem fix7_14 : (List.finRange 2).countP (fun x => decide (((words 14).map perm7).prod x = x)) =
    fix7 14 := by
  decide +kernel

theorem fix7_15 : (List.finRange 2).countP (fun x => decide (((words 15).map perm7).prod x = x)) =
    fix7 15 := by
  decide +kernel

theorem fix7_16 : (List.finRange 2).countP (fun x => decide (((words 16).map perm7).prod x = x)) =
    fix7 16 := by
  decide +kernel

theorem fix7_17 : (List.finRange 2).countP (fun x => decide (((words 17).map perm7).prod x = x)) =
    fix7 17 := by
  decide +kernel

theorem fix7_18 : (List.finRange 2).countP (fun x => decide (((words 18).map perm7).prod x = x)) =
    fix7 18 := by
  decide +kernel

theorem fix7_19 : (List.finRange 2).countP (fun x => decide (((words 19).map perm7).prod x = x)) =
    fix7 19 := by
  decide +kernel

theorem fix7_20 : (List.finRange 2).countP (fun x => decide (((words 20).map perm7).prod x = x)) =
    fix7 20 := by
  decide +kernel

theorem fix7_21 : (List.finRange 2).countP (fun x => decide (((words 21).map perm7).prod x = x)) =
    fix7 21 := by
  decide +kernel

theorem fix7_22 : (List.finRange 2).countP (fun x => decide (((words 22).map perm7).prod x = x)) =
    fix7 22 := by
  decide +kernel

theorem fix7_23 : (List.finRange 2).countP (fun x => decide (((words 23).map perm7).prod x = x)) =
    fix7 23 := by
  decide +kernel

theorem fix7_24 : (List.finRange 2).countP (fun x => decide (((words 24).map perm7).prod x = x)) =
    fix7 24 := by
  decide +kernel

theorem fix7_25 : (List.finRange 2).countP (fun x => decide (((words 25).map perm7).prod x = x)) =
    fix7 25 := by
  decide +kernel

theorem fix7_26 : (List.finRange 2).countP (fun x => decide (((words 26).map perm7).prod x = x)) =
    fix7 26 := by
  decide +kernel

theorem fix7_27 : (List.finRange 2).countP (fun x => decide (((words 27).map perm7).prod x = x)) =
    fix7 27 := by
  decide +kernel

theorem fix7_28 : (List.finRange 2).countP (fun x => decide (((words 28).map perm7).prod x = x)) =
    fix7 28 := by
  decide +kernel

theorem fix7_29 : (List.finRange 2).countP (fun x => decide (((words 29).map perm7).prod x = x)) =
    fix7 29 := by
  decide +kernel

theorem fix7_30 : (List.finRange 2).countP (fun x => decide (((words 30).map perm7).prod x = x)) =
    fix7 30 := by
  decide +kernel

theorem fix7_31 : (List.finRange 2).countP (fun x => decide (((words 31).map perm7).prod x = x)) =
    fix7 31 := by
  decide +kernel

theorem fix7_32 : (List.finRange 2).countP (fun x => decide (((words 32).map perm7).prod x = x)) =
    fix7 32 := by
  decide +kernel

theorem fix7_33 : (List.finRange 2).countP (fun x => decide (((words 33).map perm7).prod x = x)) =
    fix7 33 := by
  decide +kernel

theorem fix7_eq (c : Fin 34) :
    (List.finRange 2).countP (fun x => decide (((words c).map perm7).prod x = x)) = fix7 c := by
  fin_cases c
  · exact fix7_0
  · exact fix7_1
  · exact fix7_2
  · exact fix7_3
  · exact fix7_4
  · exact fix7_5
  · exact fix7_6
  · exact fix7_7
  · exact fix7_8
  · exact fix7_9
  · exact fix7_10
  · exact fix7_11
  · exact fix7_12
  · exact fix7_13
  · exact fix7_14
  · exact fix7_15
  · exact fix7_16
  · exact fix7_17
  · exact fix7_18
  · exact fix7_19
  · exact fix7_20
  · exact fix7_21
  · exact fix7_22
  · exact fix7_23
  · exact fix7_24
  · exact fix7_25
  · exact fix7_26
  · exact fix7_27
  · exact fix7_28
  · exact fix7_29
  · exact fix7_30
  · exact fix7_31
  · exact fix7_32
  · exact fix7_33

theorem src7_val (c : Fin 34) : (src7).character (rep c) = GoldenInt.toComplex (val7 c) := by
  rw [src7, CharSource.character_kron, msrc_refl_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm7 perm7_lift words fix7 fix7_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm8 : Fin 4 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 211803083910 211803083910 (by decide +kernel),
    permOfCode 4 10 216165423105 216165423105 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm8_lift : CoxeterMatrix.H₄.IsLiftable perm8 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 8. -/
def val8 : Fin 34 → GoldenInt := ![gi 10 0, gi 10 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi 4 0, gi 6 0, gi 5 0, gi 5 0, gi 5 0, gi 5 0, gi 7 0, gi 7 0, gi 1 0, gi 1 0, gi 3 0, gi 0 0, gi 0 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 8. -/
def fix8 : Fin 34 → ℕ := ![10, 10, 2, 0, 0, 0, 0, 4, 4, 6, 5, 5, 5, 5, 7, 7, 1, 1, 3, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 8: the permutation representation on `10` points. -/
noncomputable def src8 : CharSource CoxeterGroupH4 := permSource cs perm8 perm8_lift

theorem fix8_0 : (List.finRange 10).countP (fun x => decide (((words 0).map perm8).prod x = x)) =
    fix8 0 := by
  decide +kernel

theorem fix8_1 : (List.finRange 10).countP (fun x => decide (((words 1).map perm8).prod x = x)) =
    fix8 1 := by
  decide +kernel

theorem fix8_2 : (List.finRange 10).countP (fun x => decide (((words 2).map perm8).prod x = x)) =
    fix8 2 := by
  decide +kernel

theorem fix8_3 : (List.finRange 10).countP (fun x => decide (((words 3).map perm8).prod x = x)) =
    fix8 3 := by
  decide +kernel

theorem fix8_4 : (List.finRange 10).countP (fun x => decide (((words 4).map perm8).prod x = x)) =
    fix8 4 := by
  decide +kernel

theorem fix8_5 : (List.finRange 10).countP (fun x => decide (((words 5).map perm8).prod x = x)) =
    fix8 5 := by
  decide +kernel

theorem fix8_6 : (List.finRange 10).countP (fun x => decide (((words 6).map perm8).prod x = x)) =
    fix8 6 := by
  decide +kernel

theorem fix8_7 : (List.finRange 10).countP (fun x => decide (((words 7).map perm8).prod x = x)) =
    fix8 7 := by
  decide +kernel

theorem fix8_8 : (List.finRange 10).countP (fun x => decide (((words 8).map perm8).prod x = x)) =
    fix8 8 := by
  decide +kernel

theorem fix8_9 : (List.finRange 10).countP (fun x => decide (((words 9).map perm8).prod x = x)) =
    fix8 9 := by
  decide +kernel

theorem fix8_10 : (List.finRange 10).countP (fun x => decide (((words 10).map perm8).prod x = x)) =
    fix8 10 := by
  decide +kernel

theorem fix8_11 : (List.finRange 10).countP (fun x => decide (((words 11).map perm8).prod x = x)) =
    fix8 11 := by
  decide +kernel

theorem fix8_12 : (List.finRange 10).countP (fun x => decide (((words 12).map perm8).prod x = x)) =
    fix8 12 := by
  decide +kernel

theorem fix8_13 : (List.finRange 10).countP (fun x => decide (((words 13).map perm8).prod x = x)) =
    fix8 13 := by
  decide +kernel

theorem fix8_14 : (List.finRange 10).countP (fun x => decide (((words 14).map perm8).prod x = x)) =
    fix8 14 := by
  decide +kernel

theorem fix8_15 : (List.finRange 10).countP (fun x => decide (((words 15).map perm8).prod x = x)) =
    fix8 15 := by
  decide +kernel

theorem fix8_16 : (List.finRange 10).countP (fun x => decide (((words 16).map perm8).prod x = x)) =
    fix8 16 := by
  decide +kernel

theorem fix8_17 : (List.finRange 10).countP (fun x => decide (((words 17).map perm8).prod x = x)) =
    fix8 17 := by
  decide +kernel

theorem fix8_18 : (List.finRange 10).countP (fun x => decide (((words 18).map perm8).prod x = x)) =
    fix8 18 := by
  decide +kernel

theorem fix8_19 : (List.finRange 10).countP (fun x => decide (((words 19).map perm8).prod x = x)) =
    fix8 19 := by
  decide +kernel

theorem fix8_20 : (List.finRange 10).countP (fun x => decide (((words 20).map perm8).prod x = x)) =
    fix8 20 := by
  decide +kernel

theorem fix8_21 : (List.finRange 10).countP (fun x => decide (((words 21).map perm8).prod x = x)) =
    fix8 21 := by
  decide +kernel

theorem fix8_22 : (List.finRange 10).countP (fun x => decide (((words 22).map perm8).prod x = x)) =
    fix8 22 := by
  decide +kernel

theorem fix8_23 : (List.finRange 10).countP (fun x => decide (((words 23).map perm8).prod x = x)) =
    fix8 23 := by
  decide +kernel

theorem fix8_24 : (List.finRange 10).countP (fun x => decide (((words 24).map perm8).prod x = x)) =
    fix8 24 := by
  decide +kernel

theorem fix8_25 : (List.finRange 10).countP (fun x => decide (((words 25).map perm8).prod x = x)) =
    fix8 25 := by
  decide +kernel

theorem fix8_26 : (List.finRange 10).countP (fun x => decide (((words 26).map perm8).prod x = x)) =
    fix8 26 := by
  decide +kernel

theorem fix8_27 : (List.finRange 10).countP (fun x => decide (((words 27).map perm8).prod x = x)) =
    fix8 27 := by
  decide +kernel

theorem fix8_28 : (List.finRange 10).countP (fun x => decide (((words 28).map perm8).prod x = x)) =
    fix8 28 := by
  decide +kernel

theorem fix8_29 : (List.finRange 10).countP (fun x => decide (((words 29).map perm8).prod x = x)) =
    fix8 29 := by
  decide +kernel

theorem fix8_30 : (List.finRange 10).countP (fun x => decide (((words 30).map perm8).prod x = x)) =
    fix8 30 := by
  decide +kernel

theorem fix8_31 : (List.finRange 10).countP (fun x => decide (((words 31).map perm8).prod x = x)) =
    fix8 31 := by
  decide +kernel

theorem fix8_32 : (List.finRange 10).countP (fun x => decide (((words 32).map perm8).prod x = x)) =
    fix8 32 := by
  decide +kernel

theorem fix8_33 : (List.finRange 10).countP (fun x => decide (((words 33).map perm8).prod x = x)) =
    fix8 33 := by
  decide +kernel

theorem fix8_eq (c : Fin 34) :
    (List.finRange 10).countP (fun x => decide (((words c).map perm8).prod x = x)) = fix8 c := by
  fin_cases c
  · exact fix8_0
  · exact fix8_1
  · exact fix8_2
  · exact fix8_3
  · exact fix8_4
  · exact fix8_5
  · exact fix8_6
  · exact fix8_7
  · exact fix8_8
  · exact fix8_9
  · exact fix8_10
  · exact fix8_11
  · exact fix8_12
  · exact fix8_13
  · exact fix8_14
  · exact fix8_15
  · exact fix8_16
  · exact fix8_17
  · exact fix8_18
  · exact fix8_19
  · exact fix8_20
  · exact fix8_21
  · exact fix8_22
  · exact fix8_23
  · exact fix8_24
  · exact fix8_25
  · exact fix8_26
  · exact fix8_27
  · exact fix8_28
  · exact fix8_29
  · exact fix8_30
  · exact fix8_31
  · exact fix8_32
  · exact fix8_33

theorem src8_val (c : Fin 34) : (src8).character (rep c) = GoldenInt.toComplex (val8 c) := by
  rw [src8, rep, permSource_character_eq cs GoldenInt.toComplex perm8 perm8_lift words fix8 fix8_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm9 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188025417390201 188025417390201 (by decide +kernel),
    permOfCode 4 12 166806388106241 166806388106241 (by decide +kernel),
    permOfCode 4 12 188606315892786 188606315892786 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel)]

theorem perm9_lift : CoxeterMatrix.H₄.IsLiftable perm9 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 9. -/
def val9 : Fin 34 → GoldenInt := ![gi 12 0, gi 12 0, gi 4 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 8 0, gi 7 0, gi 7 0, gi 7 0, gi 7 0, gi 6 0, gi 6 0, gi 3 0, gi 3 0, gi 2 0, gi 2 0, gi 2 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 9. -/
def fix9 : Fin 34 → ℕ := ![12, 12, 4, 2, 2, 2, 2, 0, 0, 8, 7, 7, 7, 7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 9: the permutation representation on `12` points. -/
noncomputable def src9 : CharSource CoxeterGroupH4 := permSource cs perm9 perm9_lift

theorem fix9_0 : (List.finRange 12).countP (fun x => decide (((words 0).map perm9).prod x = x)) =
    fix9 0 := by
  decide +kernel

theorem fix9_1 : (List.finRange 12).countP (fun x => decide (((words 1).map perm9).prod x = x)) =
    fix9 1 := by
  decide +kernel

theorem fix9_2 : (List.finRange 12).countP (fun x => decide (((words 2).map perm9).prod x = x)) =
    fix9 2 := by
  decide +kernel

theorem fix9_3 : (List.finRange 12).countP (fun x => decide (((words 3).map perm9).prod x = x)) =
    fix9 3 := by
  decide +kernel

theorem fix9_4 : (List.finRange 12).countP (fun x => decide (((words 4).map perm9).prod x = x)) =
    fix9 4 := by
  decide +kernel

theorem fix9_5 : (List.finRange 12).countP (fun x => decide (((words 5).map perm9).prod x = x)) =
    fix9 5 := by
  decide +kernel

theorem fix9_6 : (List.finRange 12).countP (fun x => decide (((words 6).map perm9).prod x = x)) =
    fix9 6 := by
  decide +kernel

theorem fix9_7 : (List.finRange 12).countP (fun x => decide (((words 7).map perm9).prod x = x)) =
    fix9 7 := by
  decide +kernel

theorem fix9_8 : (List.finRange 12).countP (fun x => decide (((words 8).map perm9).prod x = x)) =
    fix9 8 := by
  decide +kernel

theorem fix9_9 : (List.finRange 12).countP (fun x => decide (((words 9).map perm9).prod x = x)) =
    fix9 9 := by
  decide +kernel

theorem fix9_10 : (List.finRange 12).countP (fun x => decide (((words 10).map perm9).prod x = x)) =
    fix9 10 := by
  decide +kernel

theorem fix9_11 : (List.finRange 12).countP (fun x => decide (((words 11).map perm9).prod x = x)) =
    fix9 11 := by
  decide +kernel

theorem fix9_12 : (List.finRange 12).countP (fun x => decide (((words 12).map perm9).prod x = x)) =
    fix9 12 := by
  decide +kernel

theorem fix9_13 : (List.finRange 12).countP (fun x => decide (((words 13).map perm9).prod x = x)) =
    fix9 13 := by
  decide +kernel

theorem fix9_14 : (List.finRange 12).countP (fun x => decide (((words 14).map perm9).prod x = x)) =
    fix9 14 := by
  decide +kernel

theorem fix9_15 : (List.finRange 12).countP (fun x => decide (((words 15).map perm9).prod x = x)) =
    fix9 15 := by
  decide +kernel

theorem fix9_16 : (List.finRange 12).countP (fun x => decide (((words 16).map perm9).prod x = x)) =
    fix9 16 := by
  decide +kernel

theorem fix9_17 : (List.finRange 12).countP (fun x => decide (((words 17).map perm9).prod x = x)) =
    fix9 17 := by
  decide +kernel

theorem fix9_18 : (List.finRange 12).countP (fun x => decide (((words 18).map perm9).prod x = x)) =
    fix9 18 := by
  decide +kernel

theorem fix9_19 : (List.finRange 12).countP (fun x => decide (((words 19).map perm9).prod x = x)) =
    fix9 19 := by
  decide +kernel

theorem fix9_20 : (List.finRange 12).countP (fun x => decide (((words 20).map perm9).prod x = x)) =
    fix9 20 := by
  decide +kernel

theorem fix9_21 : (List.finRange 12).countP (fun x => decide (((words 21).map perm9).prod x = x)) =
    fix9 21 := by
  decide +kernel

theorem fix9_22 : (List.finRange 12).countP (fun x => decide (((words 22).map perm9).prod x = x)) =
    fix9 22 := by
  decide +kernel

theorem fix9_23 : (List.finRange 12).countP (fun x => decide (((words 23).map perm9).prod x = x)) =
    fix9 23 := by
  decide +kernel

theorem fix9_24 : (List.finRange 12).countP (fun x => decide (((words 24).map perm9).prod x = x)) =
    fix9 24 := by
  decide +kernel

theorem fix9_25 : (List.finRange 12).countP (fun x => decide (((words 25).map perm9).prod x = x)) =
    fix9 25 := by
  decide +kernel

theorem fix9_26 : (List.finRange 12).countP (fun x => decide (((words 26).map perm9).prod x = x)) =
    fix9 26 := by
  decide +kernel

theorem fix9_27 : (List.finRange 12).countP (fun x => decide (((words 27).map perm9).prod x = x)) =
    fix9 27 := by
  decide +kernel

theorem fix9_28 : (List.finRange 12).countP (fun x => decide (((words 28).map perm9).prod x = x)) =
    fix9 28 := by
  decide +kernel

theorem fix9_29 : (List.finRange 12).countP (fun x => decide (((words 29).map perm9).prod x = x)) =
    fix9 29 := by
  decide +kernel

theorem fix9_30 : (List.finRange 12).countP (fun x => decide (((words 30).map perm9).prod x = x)) =
    fix9 30 := by
  decide +kernel

theorem fix9_31 : (List.finRange 12).countP (fun x => decide (((words 31).map perm9).prod x = x)) =
    fix9 31 := by
  decide +kernel

theorem fix9_32 : (List.finRange 12).countP (fun x => decide (((words 32).map perm9).prod x = x)) =
    fix9 32 := by
  decide +kernel

theorem fix9_33 : (List.finRange 12).countP (fun x => decide (((words 33).map perm9).prod x = x)) =
    fix9 33 := by
  decide +kernel

theorem fix9_eq (c : Fin 34) :
    (List.finRange 12).countP (fun x => decide (((words c).map perm9).prod x = x)) = fix9 c := by
  fin_cases c
  · exact fix9_0
  · exact fix9_1
  · exact fix9_2
  · exact fix9_3
  · exact fix9_4
  · exact fix9_5
  · exact fix9_6
  · exact fix9_7
  · exact fix9_8
  · exact fix9_9
  · exact fix9_10
  · exact fix9_11
  · exact fix9_12
  · exact fix9_13
  · exact fix9_14
  · exact fix9_15
  · exact fix9_16
  · exact fix9_17
  · exact fix9_18
  · exact fix9_19
  · exact fix9_20
  · exact fix9_21
  · exact fix9_22
  · exact fix9_23
  · exact fix9_24
  · exact fix9_25
  · exact fix9_26
  · exact fix9_27
  · exact fix9_28
  · exact fix9_29
  · exact fix9_30
  · exact fix9_31
  · exact fix9_32
  · exact fix9_33

theorem src9_val (c : Fin 34) : (src9).character (rep c) = GoldenInt.toComplex (val9 c) := by
  rw [src9, rep, permSource_character_eq cs GoldenInt.toComplex perm9 perm9_lift words fix9 fix9_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `25` cosets of a subgroup. -/
def perm10 : Fin 4 → Equiv.Perm (Fin 25) :=
  ![permOfCode 5 25 32886282288404826196836818469157806081 32886282288404826196836818469157806081 (by decide +kernel),
    permOfCode 5 25 32878174646481746245513085148512485538 32878174646481746245513085148512485538 (by decide +kernel),
    permOfCode 5 25 32845803643294321786842408605742794947 32845803643294321786842408605742794947 (by decide +kernel),
    permOfCode 5 25 31589503849358624637097975503925880036 31589503849358624637097975503925880036 (by decide +kernel)]

theorem perm10_lift : CoxeterMatrix.H₄.IsLiftable perm10 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 10. -/
def val10 : Fin 34 → GoldenInt := ![gi 25 0, gi 25 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi 4 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 10 0, gi 10 0, gi 0 0, gi 0 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 5 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 2 0, gi 2 0]

/-- The fixed points of the class representatives in the source 10. -/
def fix10 : Fin 34 → ℕ := ![25, 25, 1, 0, 0, 0, 0, 4, 4, 5, 0, 0, 0, 0, 10, 10, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 1, 2, 2]

/-- The source 10: the permutation representation on `25` points. -/
noncomputable def src10 : CharSource CoxeterGroupH4 := permSource cs perm10 perm10_lift

theorem fix10_0 : (List.finRange 25).countP (fun x => decide (((words 0).map perm10).prod x = x)) =
    fix10 0 := by
  decide +kernel

theorem fix10_1 : (List.finRange 25).countP (fun x => decide (((words 1).map perm10).prod x = x)) =
    fix10 1 := by
  decide +kernel

theorem fix10_2 : (List.finRange 25).countP (fun x => decide (((words 2).map perm10).prod x = x)) =
    fix10 2 := by
  decide +kernel

theorem fix10_3 : (List.finRange 25).countP (fun x => decide (((words 3).map perm10).prod x = x)) =
    fix10 3 := by
  decide +kernel

theorem fix10_4 : (List.finRange 25).countP (fun x => decide (((words 4).map perm10).prod x = x)) =
    fix10 4 := by
  decide +kernel

theorem fix10_5 : (List.finRange 25).countP (fun x => decide (((words 5).map perm10).prod x = x)) =
    fix10 5 := by
  decide +kernel

theorem fix10_6 : (List.finRange 25).countP (fun x => decide (((words 6).map perm10).prod x = x)) =
    fix10 6 := by
  decide +kernel

theorem fix10_7 : (List.finRange 25).countP (fun x => decide (((words 7).map perm10).prod x = x)) =
    fix10 7 := by
  decide +kernel

theorem fix10_8 : (List.finRange 25).countP (fun x => decide (((words 8).map perm10).prod x = x)) =
    fix10 8 := by
  decide +kernel

theorem fix10_9 : (List.finRange 25).countP (fun x => decide (((words 9).map perm10).prod x = x)) =
    fix10 9 := by
  decide +kernel

theorem fix10_10 : (List.finRange 25).countP (fun x => decide (((words 10).map perm10).prod x = x)) =
    fix10 10 := by
  decide +kernel

theorem fix10_11 : (List.finRange 25).countP (fun x => decide (((words 11).map perm10).prod x = x)) =
    fix10 11 := by
  decide +kernel

theorem fix10_12 : (List.finRange 25).countP (fun x => decide (((words 12).map perm10).prod x = x)) =
    fix10 12 := by
  decide +kernel

theorem fix10_13 : (List.finRange 25).countP (fun x => decide (((words 13).map perm10).prod x = x)) =
    fix10 13 := by
  decide +kernel

theorem fix10_14 : (List.finRange 25).countP (fun x => decide (((words 14).map perm10).prod x = x)) =
    fix10 14 := by
  decide +kernel

theorem fix10_15 : (List.finRange 25).countP (fun x => decide (((words 15).map perm10).prod x = x)) =
    fix10 15 := by
  decide +kernel

theorem fix10_16 : (List.finRange 25).countP (fun x => decide (((words 16).map perm10).prod x = x)) =
    fix10 16 := by
  decide +kernel

theorem fix10_17 : (List.finRange 25).countP (fun x => decide (((words 17).map perm10).prod x = x)) =
    fix10 17 := by
  decide +kernel

theorem fix10_18 : (List.finRange 25).countP (fun x => decide (((words 18).map perm10).prod x = x)) =
    fix10 18 := by
  decide +kernel

theorem fix10_19 : (List.finRange 25).countP (fun x => decide (((words 19).map perm10).prod x = x)) =
    fix10 19 := by
  decide +kernel

theorem fix10_20 : (List.finRange 25).countP (fun x => decide (((words 20).map perm10).prod x = x)) =
    fix10 20 := by
  decide +kernel

theorem fix10_21 : (List.finRange 25).countP (fun x => decide (((words 21).map perm10).prod x = x)) =
    fix10 21 := by
  decide +kernel

theorem fix10_22 : (List.finRange 25).countP (fun x => decide (((words 22).map perm10).prod x = x)) =
    fix10 22 := by
  decide +kernel

theorem fix10_23 : (List.finRange 25).countP (fun x => decide (((words 23).map perm10).prod x = x)) =
    fix10 23 := by
  decide +kernel

theorem fix10_24 : (List.finRange 25).countP (fun x => decide (((words 24).map perm10).prod x = x)) =
    fix10 24 := by
  decide +kernel

theorem fix10_25 : (List.finRange 25).countP (fun x => decide (((words 25).map perm10).prod x = x)) =
    fix10 25 := by
  decide +kernel

theorem fix10_26 : (List.finRange 25).countP (fun x => decide (((words 26).map perm10).prod x = x)) =
    fix10 26 := by
  decide +kernel

theorem fix10_27 : (List.finRange 25).countP (fun x => decide (((words 27).map perm10).prod x = x)) =
    fix10 27 := by
  decide +kernel

theorem fix10_28 : (List.finRange 25).countP (fun x => decide (((words 28).map perm10).prod x = x)) =
    fix10 28 := by
  decide +kernel

theorem fix10_29 : (List.finRange 25).countP (fun x => decide (((words 29).map perm10).prod x = x)) =
    fix10 29 := by
  decide +kernel

theorem fix10_30 : (List.finRange 25).countP (fun x => decide (((words 30).map perm10).prod x = x)) =
    fix10 30 := by
  decide +kernel

theorem fix10_31 : (List.finRange 25).countP (fun x => decide (((words 31).map perm10).prod x = x)) =
    fix10 31 := by
  decide +kernel

theorem fix10_32 : (List.finRange 25).countP (fun x => decide (((words 32).map perm10).prod x = x)) =
    fix10 32 := by
  decide +kernel

theorem fix10_33 : (List.finRange 25).countP (fun x => decide (((words 33).map perm10).prod x = x)) =
    fix10 33 := by
  decide +kernel

theorem fix10_eq (c : Fin 34) :
    (List.finRange 25).countP (fun x => decide (((words c).map perm10).prod x = x)) = fix10 c := by
  fin_cases c
  · exact fix10_0
  · exact fix10_1
  · exact fix10_2
  · exact fix10_3
  · exact fix10_4
  · exact fix10_5
  · exact fix10_6
  · exact fix10_7
  · exact fix10_8
  · exact fix10_9
  · exact fix10_10
  · exact fix10_11
  · exact fix10_12
  · exact fix10_13
  · exact fix10_14
  · exact fix10_15
  · exact fix10_16
  · exact fix10_17
  · exact fix10_18
  · exact fix10_19
  · exact fix10_20
  · exact fix10_21
  · exact fix10_22
  · exact fix10_23
  · exact fix10_24
  · exact fix10_25
  · exact fix10_26
  · exact fix10_27
  · exact fix10_28
  · exact fix10_29
  · exact fix10_30
  · exact fix10_31
  · exact fix10_32
  · exact fix10_33

theorem src10_val (c : Fin 34) : (src10).character (rep c) = GoldenInt.toComplex (val10 c) := by
  rw [src10, rep, permSource_character_eq cs GoldenInt.toComplex perm10 perm10_lift words fix10 fix10_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `36` cosets of a subgroup. -/
def perm11 : Fin 4 → Equiv.Perm (Fin 36) :=
  ![permOfCode 6 36 50199755325085530550524727839319801721964046053280633568687046657 50199755325085530550524727839319801721964046053280633568687046657 (by decide +kernel),
    permOfCode 6 36 58454954033864886382015978273469358067126111486987921679437791426 58454954033864886382015978273469358067126111486987921679437791426 (by decide +kernel),
    permOfCode 6 36 51769326651664551454305780781574288341993295518617672053363068992 51769326651664551454305780781574288341993295518617672053363068992 (by decide +kernel),
    permOfCode 6 36 58401115928397985709920977964798250600367050228316507013318705410 58401115928397985709920977964798250600367050228316507013318705410 (by decide +kernel)]

theorem perm11_lift : CoxeterMatrix.H₄.IsLiftable perm11 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 11. -/
def val11 : Fin 34 → GoldenInt := ![gi 36 0, gi 36 0, gi 4 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 12 0, gi 6 0, gi 6 0, gi 6 0, gi 6 0, gi 0 0, gi 0 0, gi 2 0, gi 2 0, gi 0 0, gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi 6 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 2 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 11. -/
def fix11 : Fin 34 → ℕ := ![36, 36, 4, 1, 1, 1, 1, 0, 0, 12, 6, 6, 6, 6, 0, 0, 2, 2, 0, 1, 1, 0, 0, 0, 0, 6, 6, 1, 1, 1, 1, 2, 0, 0]

/-- The source 11: the permutation representation on `36` points. -/
noncomputable def src11 : CharSource CoxeterGroupH4 := permSource cs perm11 perm11_lift

theorem fix11_0 : (List.finRange 36).countP (fun x => decide (((words 0).map perm11).prod x = x)) =
    fix11 0 := by
  decide +kernel

theorem fix11_1 : (List.finRange 36).countP (fun x => decide (((words 1).map perm11).prod x = x)) =
    fix11 1 := by
  decide +kernel

theorem fix11_2 : (List.finRange 36).countP (fun x => decide (((words 2).map perm11).prod x = x)) =
    fix11 2 := by
  decide +kernel

theorem fix11_3 : (List.finRange 36).countP (fun x => decide (((words 3).map perm11).prod x = x)) =
    fix11 3 := by
  decide +kernel

theorem fix11_4 : (List.finRange 36).countP (fun x => decide (((words 4).map perm11).prod x = x)) =
    fix11 4 := by
  decide +kernel

theorem fix11_5 : (List.finRange 36).countP (fun x => decide (((words 5).map perm11).prod x = x)) =
    fix11 5 := by
  decide +kernel

theorem fix11_6 : (List.finRange 36).countP (fun x => decide (((words 6).map perm11).prod x = x)) =
    fix11 6 := by
  decide +kernel

theorem fix11_7 : (List.finRange 36).countP (fun x => decide (((words 7).map perm11).prod x = x)) =
    fix11 7 := by
  decide +kernel

theorem fix11_8 : (List.finRange 36).countP (fun x => decide (((words 8).map perm11).prod x = x)) =
    fix11 8 := by
  decide +kernel

theorem fix11_9 : (List.finRange 36).countP (fun x => decide (((words 9).map perm11).prod x = x)) =
    fix11 9 := by
  decide +kernel

theorem fix11_10 : (List.finRange 36).countP (fun x => decide (((words 10).map perm11).prod x = x)) =
    fix11 10 := by
  decide +kernel

theorem fix11_11 : (List.finRange 36).countP (fun x => decide (((words 11).map perm11).prod x = x)) =
    fix11 11 := by
  decide +kernel

theorem fix11_12 : (List.finRange 36).countP (fun x => decide (((words 12).map perm11).prod x = x)) =
    fix11 12 := by
  decide +kernel

theorem fix11_13 : (List.finRange 36).countP (fun x => decide (((words 13).map perm11).prod x = x)) =
    fix11 13 := by
  decide +kernel

theorem fix11_14 : (List.finRange 36).countP (fun x => decide (((words 14).map perm11).prod x = x)) =
    fix11 14 := by
  decide +kernel

theorem fix11_15 : (List.finRange 36).countP (fun x => decide (((words 15).map perm11).prod x = x)) =
    fix11 15 := by
  decide +kernel

theorem fix11_16 : (List.finRange 36).countP (fun x => decide (((words 16).map perm11).prod x = x)) =
    fix11 16 := by
  decide +kernel

theorem fix11_17 : (List.finRange 36).countP (fun x => decide (((words 17).map perm11).prod x = x)) =
    fix11 17 := by
  decide +kernel

theorem fix11_18 : (List.finRange 36).countP (fun x => decide (((words 18).map perm11).prod x = x)) =
    fix11 18 := by
  decide +kernel

theorem fix11_19 : (List.finRange 36).countP (fun x => decide (((words 19).map perm11).prod x = x)) =
    fix11 19 := by
  decide +kernel

theorem fix11_20 : (List.finRange 36).countP (fun x => decide (((words 20).map perm11).prod x = x)) =
    fix11 20 := by
  decide +kernel

theorem fix11_21 : (List.finRange 36).countP (fun x => decide (((words 21).map perm11).prod x = x)) =
    fix11 21 := by
  decide +kernel

theorem fix11_22 : (List.finRange 36).countP (fun x => decide (((words 22).map perm11).prod x = x)) =
    fix11 22 := by
  decide +kernel

theorem fix11_23 : (List.finRange 36).countP (fun x => decide (((words 23).map perm11).prod x = x)) =
    fix11 23 := by
  decide +kernel

theorem fix11_24 : (List.finRange 36).countP (fun x => decide (((words 24).map perm11).prod x = x)) =
    fix11 24 := by
  decide +kernel

theorem fix11_25 : (List.finRange 36).countP (fun x => decide (((words 25).map perm11).prod x = x)) =
    fix11 25 := by
  decide +kernel

theorem fix11_26 : (List.finRange 36).countP (fun x => decide (((words 26).map perm11).prod x = x)) =
    fix11 26 := by
  decide +kernel

theorem fix11_27 : (List.finRange 36).countP (fun x => decide (((words 27).map perm11).prod x = x)) =
    fix11 27 := by
  decide +kernel

theorem fix11_28 : (List.finRange 36).countP (fun x => decide (((words 28).map perm11).prod x = x)) =
    fix11 28 := by
  decide +kernel

theorem fix11_29 : (List.finRange 36).countP (fun x => decide (((words 29).map perm11).prod x = x)) =
    fix11 29 := by
  decide +kernel

theorem fix11_30 : (List.finRange 36).countP (fun x => decide (((words 30).map perm11).prod x = x)) =
    fix11 30 := by
  decide +kernel

theorem fix11_31 : (List.finRange 36).countP (fun x => decide (((words 31).map perm11).prod x = x)) =
    fix11 31 := by
  decide +kernel

theorem fix11_32 : (List.finRange 36).countP (fun x => decide (((words 32).map perm11).prod x = x)) =
    fix11 32 := by
  decide +kernel

theorem fix11_33 : (List.finRange 36).countP (fun x => decide (((words 33).map perm11).prod x = x)) =
    fix11 33 := by
  decide +kernel

theorem fix11_eq (c : Fin 34) :
    (List.finRange 36).countP (fun x => decide (((words c).map perm11).prod x = x)) = fix11 c := by
  fin_cases c
  · exact fix11_0
  · exact fix11_1
  · exact fix11_2
  · exact fix11_3
  · exact fix11_4
  · exact fix11_5
  · exact fix11_6
  · exact fix11_7
  · exact fix11_8
  · exact fix11_9
  · exact fix11_10
  · exact fix11_11
  · exact fix11_12
  · exact fix11_13
  · exact fix11_14
  · exact fix11_15
  · exact fix11_16
  · exact fix11_17
  · exact fix11_18
  · exact fix11_19
  · exact fix11_20
  · exact fix11_21
  · exact fix11_22
  · exact fix11_23
  · exact fix11_24
  · exact fix11_25
  · exact fix11_26
  · exact fix11_27
  · exact fix11_28
  · exact fix11_29
  · exact fix11_30
  · exact fix11_31
  · exact fix11_32
  · exact fix11_33

theorem src11_val (c : Fin 34) : (src11).character (rep c) = GoldenInt.toComplex (val11 c) := by
  rw [src11, rep, permSource_character_eq cs GoldenInt.toComplex perm11 perm11_lift words fix11 fix11_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm12 : Fin 4 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 211803083910 211803083910 (by decide +kernel),
    permOfCode 4 10 216165423105 216165423105 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm12_lift : CoxeterMatrix.H₄.IsLiftable perm12 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `10` points of the source 12. -/
def fix12 : Fin 34 → ℕ := ![10, 10, 2, 0, 0, 0, 0, 4, 4, 6, 5, 5, 5, 5, 7, 7, 1, 1, 3, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 12. -/
def val12 : Fin 34 → GoldenInt := ![gi 40 0, gi (-40) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi (-4) (0), gi 0 0, gi (-10) (10), gi (10) (-10), gi 0 10, gi (0) (-10), gi (-14) (0), gi 14 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (2), gi (2) (-2), gi (0) (-2), gi 0 2, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 12: the product of the matrices `reflc` and the permutations on `10` points. -/
noncomputable def src12 : CharSource CoxeterGroupH4 := (msrc_reflc).kron (permSource cs perm12 perm12_lift)

theorem fix12_0 : (List.finRange 10).countP (fun x => decide (((words 0).map perm12).prod x = x)) =
    fix12 0 := by
  decide +kernel

theorem fix12_1 : (List.finRange 10).countP (fun x => decide (((words 1).map perm12).prod x = x)) =
    fix12 1 := by
  decide +kernel

theorem fix12_2 : (List.finRange 10).countP (fun x => decide (((words 2).map perm12).prod x = x)) =
    fix12 2 := by
  decide +kernel

theorem fix12_3 : (List.finRange 10).countP (fun x => decide (((words 3).map perm12).prod x = x)) =
    fix12 3 := by
  decide +kernel

theorem fix12_4 : (List.finRange 10).countP (fun x => decide (((words 4).map perm12).prod x = x)) =
    fix12 4 := by
  decide +kernel

theorem fix12_5 : (List.finRange 10).countP (fun x => decide (((words 5).map perm12).prod x = x)) =
    fix12 5 := by
  decide +kernel

theorem fix12_6 : (List.finRange 10).countP (fun x => decide (((words 6).map perm12).prod x = x)) =
    fix12 6 := by
  decide +kernel

theorem fix12_7 : (List.finRange 10).countP (fun x => decide (((words 7).map perm12).prod x = x)) =
    fix12 7 := by
  decide +kernel

theorem fix12_8 : (List.finRange 10).countP (fun x => decide (((words 8).map perm12).prod x = x)) =
    fix12 8 := by
  decide +kernel

theorem fix12_9 : (List.finRange 10).countP (fun x => decide (((words 9).map perm12).prod x = x)) =
    fix12 9 := by
  decide +kernel

theorem fix12_10 : (List.finRange 10).countP (fun x => decide (((words 10).map perm12).prod x = x)) =
    fix12 10 := by
  decide +kernel

theorem fix12_11 : (List.finRange 10).countP (fun x => decide (((words 11).map perm12).prod x = x)) =
    fix12 11 := by
  decide +kernel

theorem fix12_12 : (List.finRange 10).countP (fun x => decide (((words 12).map perm12).prod x = x)) =
    fix12 12 := by
  decide +kernel

theorem fix12_13 : (List.finRange 10).countP (fun x => decide (((words 13).map perm12).prod x = x)) =
    fix12 13 := by
  decide +kernel

theorem fix12_14 : (List.finRange 10).countP (fun x => decide (((words 14).map perm12).prod x = x)) =
    fix12 14 := by
  decide +kernel

theorem fix12_15 : (List.finRange 10).countP (fun x => decide (((words 15).map perm12).prod x = x)) =
    fix12 15 := by
  decide +kernel

theorem fix12_16 : (List.finRange 10).countP (fun x => decide (((words 16).map perm12).prod x = x)) =
    fix12 16 := by
  decide +kernel

theorem fix12_17 : (List.finRange 10).countP (fun x => decide (((words 17).map perm12).prod x = x)) =
    fix12 17 := by
  decide +kernel

theorem fix12_18 : (List.finRange 10).countP (fun x => decide (((words 18).map perm12).prod x = x)) =
    fix12 18 := by
  decide +kernel

theorem fix12_19 : (List.finRange 10).countP (fun x => decide (((words 19).map perm12).prod x = x)) =
    fix12 19 := by
  decide +kernel

theorem fix12_20 : (List.finRange 10).countP (fun x => decide (((words 20).map perm12).prod x = x)) =
    fix12 20 := by
  decide +kernel

theorem fix12_21 : (List.finRange 10).countP (fun x => decide (((words 21).map perm12).prod x = x)) =
    fix12 21 := by
  decide +kernel

theorem fix12_22 : (List.finRange 10).countP (fun x => decide (((words 22).map perm12).prod x = x)) =
    fix12 22 := by
  decide +kernel

theorem fix12_23 : (List.finRange 10).countP (fun x => decide (((words 23).map perm12).prod x = x)) =
    fix12 23 := by
  decide +kernel

theorem fix12_24 : (List.finRange 10).countP (fun x => decide (((words 24).map perm12).prod x = x)) =
    fix12 24 := by
  decide +kernel

theorem fix12_25 : (List.finRange 10).countP (fun x => decide (((words 25).map perm12).prod x = x)) =
    fix12 25 := by
  decide +kernel

theorem fix12_26 : (List.finRange 10).countP (fun x => decide (((words 26).map perm12).prod x = x)) =
    fix12 26 := by
  decide +kernel

theorem fix12_27 : (List.finRange 10).countP (fun x => decide (((words 27).map perm12).prod x = x)) =
    fix12 27 := by
  decide +kernel

theorem fix12_28 : (List.finRange 10).countP (fun x => decide (((words 28).map perm12).prod x = x)) =
    fix12 28 := by
  decide +kernel

theorem fix12_29 : (List.finRange 10).countP (fun x => decide (((words 29).map perm12).prod x = x)) =
    fix12 29 := by
  decide +kernel

theorem fix12_30 : (List.finRange 10).countP (fun x => decide (((words 30).map perm12).prod x = x)) =
    fix12 30 := by
  decide +kernel

theorem fix12_31 : (List.finRange 10).countP (fun x => decide (((words 31).map perm12).prod x = x)) =
    fix12 31 := by
  decide +kernel

theorem fix12_32 : (List.finRange 10).countP (fun x => decide (((words 32).map perm12).prod x = x)) =
    fix12 32 := by
  decide +kernel

theorem fix12_33 : (List.finRange 10).countP (fun x => decide (((words 33).map perm12).prod x = x)) =
    fix12 33 := by
  decide +kernel

theorem fix12_eq (c : Fin 34) :
    (List.finRange 10).countP (fun x => decide (((words c).map perm12).prod x = x)) = fix12 c := by
  fin_cases c
  · exact fix12_0
  · exact fix12_1
  · exact fix12_2
  · exact fix12_3
  · exact fix12_4
  · exact fix12_5
  · exact fix12_6
  · exact fix12_7
  · exact fix12_8
  · exact fix12_9
  · exact fix12_10
  · exact fix12_11
  · exact fix12_12
  · exact fix12_13
  · exact fix12_14
  · exact fix12_15
  · exact fix12_16
  · exact fix12_17
  · exact fix12_18
  · exact fix12_19
  · exact fix12_20
  · exact fix12_21
  · exact fix12_22
  · exact fix12_23
  · exact fix12_24
  · exact fix12_25
  · exact fix12_26
  · exact fix12_27
  · exact fix12_28
  · exact fix12_29
  · exact fix12_30
  · exact fix12_31
  · exact fix12_32
  · exact fix12_33

theorem src12_val (c : Fin 34) : (src12).character (rep c) = GoldenInt.toComplex (val12 c) := by
  rw [src12, CharSource.character_kron, msrc_reflc_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm12 perm12_lift words fix12 fix12_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm13 : Fin 4 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 211803083910 211803083910 (by decide +kernel),
    permOfCode 4 10 216165423105 216165423105 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm13_lift : CoxeterMatrix.H₄.IsLiftable perm13 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `10` points of the source 13. -/
def fix13 : Fin 34 → ℕ := ![10, 10, 2, 0, 0, 0, 0, 4, 4, 6, 5, 5, 5, 5, 7, 7, 1, 1, 3, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 13. -/
def val13 : Fin 34 → GoldenInt := ![gi 40 0, gi (-40) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi (-4) (0), gi 0 0, gi (0) (-10), gi 0 10, gi (10) (-10), gi (-10) (10), gi (-14) (0), gi 14 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (0) (-2), gi 0 2, gi (-2) (2), gi (2) (-2), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 13: the product of the matrices `refl` and the permutations on `10` points. -/
noncomputable def src13 : CharSource CoxeterGroupH4 := (msrc_refl).kron (permSource cs perm13 perm13_lift)

theorem fix13_0 : (List.finRange 10).countP (fun x => decide (((words 0).map perm13).prod x = x)) =
    fix13 0 := by
  decide +kernel

theorem fix13_1 : (List.finRange 10).countP (fun x => decide (((words 1).map perm13).prod x = x)) =
    fix13 1 := by
  decide +kernel

theorem fix13_2 : (List.finRange 10).countP (fun x => decide (((words 2).map perm13).prod x = x)) =
    fix13 2 := by
  decide +kernel

theorem fix13_3 : (List.finRange 10).countP (fun x => decide (((words 3).map perm13).prod x = x)) =
    fix13 3 := by
  decide +kernel

theorem fix13_4 : (List.finRange 10).countP (fun x => decide (((words 4).map perm13).prod x = x)) =
    fix13 4 := by
  decide +kernel

theorem fix13_5 : (List.finRange 10).countP (fun x => decide (((words 5).map perm13).prod x = x)) =
    fix13 5 := by
  decide +kernel

theorem fix13_6 : (List.finRange 10).countP (fun x => decide (((words 6).map perm13).prod x = x)) =
    fix13 6 := by
  decide +kernel

theorem fix13_7 : (List.finRange 10).countP (fun x => decide (((words 7).map perm13).prod x = x)) =
    fix13 7 := by
  decide +kernel

theorem fix13_8 : (List.finRange 10).countP (fun x => decide (((words 8).map perm13).prod x = x)) =
    fix13 8 := by
  decide +kernel

theorem fix13_9 : (List.finRange 10).countP (fun x => decide (((words 9).map perm13).prod x = x)) =
    fix13 9 := by
  decide +kernel

theorem fix13_10 : (List.finRange 10).countP (fun x => decide (((words 10).map perm13).prod x = x)) =
    fix13 10 := by
  decide +kernel

theorem fix13_11 : (List.finRange 10).countP (fun x => decide (((words 11).map perm13).prod x = x)) =
    fix13 11 := by
  decide +kernel

theorem fix13_12 : (List.finRange 10).countP (fun x => decide (((words 12).map perm13).prod x = x)) =
    fix13 12 := by
  decide +kernel

theorem fix13_13 : (List.finRange 10).countP (fun x => decide (((words 13).map perm13).prod x = x)) =
    fix13 13 := by
  decide +kernel

theorem fix13_14 : (List.finRange 10).countP (fun x => decide (((words 14).map perm13).prod x = x)) =
    fix13 14 := by
  decide +kernel

theorem fix13_15 : (List.finRange 10).countP (fun x => decide (((words 15).map perm13).prod x = x)) =
    fix13 15 := by
  decide +kernel

theorem fix13_16 : (List.finRange 10).countP (fun x => decide (((words 16).map perm13).prod x = x)) =
    fix13 16 := by
  decide +kernel

theorem fix13_17 : (List.finRange 10).countP (fun x => decide (((words 17).map perm13).prod x = x)) =
    fix13 17 := by
  decide +kernel

theorem fix13_18 : (List.finRange 10).countP (fun x => decide (((words 18).map perm13).prod x = x)) =
    fix13 18 := by
  decide +kernel

theorem fix13_19 : (List.finRange 10).countP (fun x => decide (((words 19).map perm13).prod x = x)) =
    fix13 19 := by
  decide +kernel

theorem fix13_20 : (List.finRange 10).countP (fun x => decide (((words 20).map perm13).prod x = x)) =
    fix13 20 := by
  decide +kernel

theorem fix13_21 : (List.finRange 10).countP (fun x => decide (((words 21).map perm13).prod x = x)) =
    fix13 21 := by
  decide +kernel

theorem fix13_22 : (List.finRange 10).countP (fun x => decide (((words 22).map perm13).prod x = x)) =
    fix13 22 := by
  decide +kernel

theorem fix13_23 : (List.finRange 10).countP (fun x => decide (((words 23).map perm13).prod x = x)) =
    fix13 23 := by
  decide +kernel

theorem fix13_24 : (List.finRange 10).countP (fun x => decide (((words 24).map perm13).prod x = x)) =
    fix13 24 := by
  decide +kernel

theorem fix13_25 : (List.finRange 10).countP (fun x => decide (((words 25).map perm13).prod x = x)) =
    fix13 25 := by
  decide +kernel

theorem fix13_26 : (List.finRange 10).countP (fun x => decide (((words 26).map perm13).prod x = x)) =
    fix13 26 := by
  decide +kernel

theorem fix13_27 : (List.finRange 10).countP (fun x => decide (((words 27).map perm13).prod x = x)) =
    fix13 27 := by
  decide +kernel

theorem fix13_28 : (List.finRange 10).countP (fun x => decide (((words 28).map perm13).prod x = x)) =
    fix13 28 := by
  decide +kernel

theorem fix13_29 : (List.finRange 10).countP (fun x => decide (((words 29).map perm13).prod x = x)) =
    fix13 29 := by
  decide +kernel

theorem fix13_30 : (List.finRange 10).countP (fun x => decide (((words 30).map perm13).prod x = x)) =
    fix13 30 := by
  decide +kernel

theorem fix13_31 : (List.finRange 10).countP (fun x => decide (((words 31).map perm13).prod x = x)) =
    fix13 31 := by
  decide +kernel

theorem fix13_32 : (List.finRange 10).countP (fun x => decide (((words 32).map perm13).prod x = x)) =
    fix13 32 := by
  decide +kernel

theorem fix13_33 : (List.finRange 10).countP (fun x => decide (((words 33).map perm13).prod x = x)) =
    fix13 33 := by
  decide +kernel

theorem fix13_eq (c : Fin 34) :
    (List.finRange 10).countP (fun x => decide (((words c).map perm13).prod x = x)) = fix13 c := by
  fin_cases c
  · exact fix13_0
  · exact fix13_1
  · exact fix13_2
  · exact fix13_3
  · exact fix13_4
  · exact fix13_5
  · exact fix13_6
  · exact fix13_7
  · exact fix13_8
  · exact fix13_9
  · exact fix13_10
  · exact fix13_11
  · exact fix13_12
  · exact fix13_13
  · exact fix13_14
  · exact fix13_15
  · exact fix13_16
  · exact fix13_17
  · exact fix13_18
  · exact fix13_19
  · exact fix13_20
  · exact fix13_21
  · exact fix13_22
  · exact fix13_23
  · exact fix13_24
  · exact fix13_25
  · exact fix13_26
  · exact fix13_27
  · exact fix13_28
  · exact fix13_29
  · exact fix13_30
  · exact fix13_31
  · exact fix13_32
  · exact fix13_33

theorem src13_val (c : Fin 34) : (src13).character (rep c) = GoldenInt.toComplex (val13 c) := by
  rw [src13, CharSource.character_kron, msrc_refl_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm13 perm13_lift words fix13 fix13_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm14 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188025417390201 188025417390201 (by decide +kernel),
    permOfCode 4 12 166806388106241 166806388106241 (by decide +kernel),
    permOfCode 4 12 188606315892786 188606315892786 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel)]

theorem perm14_lift : CoxeterMatrix.H₄.IsLiftable perm14 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `12` points of the source 14. -/
def fix14 : Fin 34 → ℕ := ![12, 12, 4, 2, 2, 2, 2, 0, 0, 8, 7, 7, 7, 7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 14. -/
def val14 : Fin 34 → GoldenInt := ![gi 48 0, gi (-48) (0), gi 0 0, gi (-2) (-2), gi 2 2, gi (4) (-2), gi (-4) (2), gi 0 0, gi 0 0, gi 0 0, gi (0) (-14), gi 0 14, gi (14) (-14), gi (-14) (14), gi (-12) (0), gi 12 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 14: the product of the matrices `refl` and the permutations on `12` points. -/
noncomputable def src14 : CharSource CoxeterGroupH4 := (msrc_refl).kron (permSource cs perm14 perm14_lift)

theorem fix14_0 : (List.finRange 12).countP (fun x => decide (((words 0).map perm14).prod x = x)) =
    fix14 0 := by
  decide +kernel

theorem fix14_1 : (List.finRange 12).countP (fun x => decide (((words 1).map perm14).prod x = x)) =
    fix14 1 := by
  decide +kernel

theorem fix14_2 : (List.finRange 12).countP (fun x => decide (((words 2).map perm14).prod x = x)) =
    fix14 2 := by
  decide +kernel

theorem fix14_3 : (List.finRange 12).countP (fun x => decide (((words 3).map perm14).prod x = x)) =
    fix14 3 := by
  decide +kernel

theorem fix14_4 : (List.finRange 12).countP (fun x => decide (((words 4).map perm14).prod x = x)) =
    fix14 4 := by
  decide +kernel

theorem fix14_5 : (List.finRange 12).countP (fun x => decide (((words 5).map perm14).prod x = x)) =
    fix14 5 := by
  decide +kernel

theorem fix14_6 : (List.finRange 12).countP (fun x => decide (((words 6).map perm14).prod x = x)) =
    fix14 6 := by
  decide +kernel

theorem fix14_7 : (List.finRange 12).countP (fun x => decide (((words 7).map perm14).prod x = x)) =
    fix14 7 := by
  decide +kernel

theorem fix14_8 : (List.finRange 12).countP (fun x => decide (((words 8).map perm14).prod x = x)) =
    fix14 8 := by
  decide +kernel

theorem fix14_9 : (List.finRange 12).countP (fun x => decide (((words 9).map perm14).prod x = x)) =
    fix14 9 := by
  decide +kernel

theorem fix14_10 : (List.finRange 12).countP (fun x => decide (((words 10).map perm14).prod x = x)) =
    fix14 10 := by
  decide +kernel

theorem fix14_11 : (List.finRange 12).countP (fun x => decide (((words 11).map perm14).prod x = x)) =
    fix14 11 := by
  decide +kernel

theorem fix14_12 : (List.finRange 12).countP (fun x => decide (((words 12).map perm14).prod x = x)) =
    fix14 12 := by
  decide +kernel

theorem fix14_13 : (List.finRange 12).countP (fun x => decide (((words 13).map perm14).prod x = x)) =
    fix14 13 := by
  decide +kernel

theorem fix14_14 : (List.finRange 12).countP (fun x => decide (((words 14).map perm14).prod x = x)) =
    fix14 14 := by
  decide +kernel

theorem fix14_15 : (List.finRange 12).countP (fun x => decide (((words 15).map perm14).prod x = x)) =
    fix14 15 := by
  decide +kernel

theorem fix14_16 : (List.finRange 12).countP (fun x => decide (((words 16).map perm14).prod x = x)) =
    fix14 16 := by
  decide +kernel

theorem fix14_17 : (List.finRange 12).countP (fun x => decide (((words 17).map perm14).prod x = x)) =
    fix14 17 := by
  decide +kernel

theorem fix14_18 : (List.finRange 12).countP (fun x => decide (((words 18).map perm14).prod x = x)) =
    fix14 18 := by
  decide +kernel

theorem fix14_19 : (List.finRange 12).countP (fun x => decide (((words 19).map perm14).prod x = x)) =
    fix14 19 := by
  decide +kernel

theorem fix14_20 : (List.finRange 12).countP (fun x => decide (((words 20).map perm14).prod x = x)) =
    fix14 20 := by
  decide +kernel

theorem fix14_21 : (List.finRange 12).countP (fun x => decide (((words 21).map perm14).prod x = x)) =
    fix14 21 := by
  decide +kernel

theorem fix14_22 : (List.finRange 12).countP (fun x => decide (((words 22).map perm14).prod x = x)) =
    fix14 22 := by
  decide +kernel

theorem fix14_23 : (List.finRange 12).countP (fun x => decide (((words 23).map perm14).prod x = x)) =
    fix14 23 := by
  decide +kernel

theorem fix14_24 : (List.finRange 12).countP (fun x => decide (((words 24).map perm14).prod x = x)) =
    fix14 24 := by
  decide +kernel

theorem fix14_25 : (List.finRange 12).countP (fun x => decide (((words 25).map perm14).prod x = x)) =
    fix14 25 := by
  decide +kernel

theorem fix14_26 : (List.finRange 12).countP (fun x => decide (((words 26).map perm14).prod x = x)) =
    fix14 26 := by
  decide +kernel

theorem fix14_27 : (List.finRange 12).countP (fun x => decide (((words 27).map perm14).prod x = x)) =
    fix14 27 := by
  decide +kernel

theorem fix14_28 : (List.finRange 12).countP (fun x => decide (((words 28).map perm14).prod x = x)) =
    fix14 28 := by
  decide +kernel

theorem fix14_29 : (List.finRange 12).countP (fun x => decide (((words 29).map perm14).prod x = x)) =
    fix14 29 := by
  decide +kernel

theorem fix14_30 : (List.finRange 12).countP (fun x => decide (((words 30).map perm14).prod x = x)) =
    fix14 30 := by
  decide +kernel

theorem fix14_31 : (List.finRange 12).countP (fun x => decide (((words 31).map perm14).prod x = x)) =
    fix14 31 := by
  decide +kernel

theorem fix14_32 : (List.finRange 12).countP (fun x => decide (((words 32).map perm14).prod x = x)) =
    fix14 32 := by
  decide +kernel

theorem fix14_33 : (List.finRange 12).countP (fun x => decide (((words 33).map perm14).prod x = x)) =
    fix14 33 := by
  decide +kernel

theorem fix14_eq (c : Fin 34) :
    (List.finRange 12).countP (fun x => decide (((words c).map perm14).prod x = x)) = fix14 c := by
  fin_cases c
  · exact fix14_0
  · exact fix14_1
  · exact fix14_2
  · exact fix14_3
  · exact fix14_4
  · exact fix14_5
  · exact fix14_6
  · exact fix14_7
  · exact fix14_8
  · exact fix14_9
  · exact fix14_10
  · exact fix14_11
  · exact fix14_12
  · exact fix14_13
  · exact fix14_14
  · exact fix14_15
  · exact fix14_16
  · exact fix14_17
  · exact fix14_18
  · exact fix14_19
  · exact fix14_20
  · exact fix14_21
  · exact fix14_22
  · exact fix14_23
  · exact fix14_24
  · exact fix14_25
  · exact fix14_26
  · exact fix14_27
  · exact fix14_28
  · exact fix14_29
  · exact fix14_30
  · exact fix14_31
  · exact fix14_32
  · exact fix14_33

theorem src14_val (c : Fin 34) : (src14).character (rep c) = GoldenInt.toComplex (val14 c) := by
  rw [src14, CharSource.character_kron, msrc_refl_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm14 perm14_lift words fix14 fix14_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm15 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188025417390201 188025417390201 (by decide +kernel),
    permOfCode 4 12 166806388106241 166806388106241 (by decide +kernel),
    permOfCode 4 12 188606315892786 188606315892786 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel)]

theorem perm15_lift : CoxeterMatrix.H₄.IsLiftable perm15 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `12` points of the source 15. -/
def fix15 : Fin 34 → ℕ := ![12, 12, 4, 2, 2, 2, 2, 0, 0, 8, 7, 7, 7, 7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 15. -/
def val15 : Fin 34 → GoldenInt := ![gi 48 0, gi (-48) (0), gi 0 0, gi (-4) (2), gi (4) (-2), gi 2 2, gi (-2) (-2), gi 0 0, gi 0 0, gi 0 0, gi (-14) (14), gi (14) (-14), gi 0 14, gi (0) (-14), gi (-12) (0), gi 12 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 15: the product of the matrices `reflc` and the permutations on `12` points. -/
noncomputable def src15 : CharSource CoxeterGroupH4 := (msrc_reflc).kron (permSource cs perm15 perm15_lift)

theorem fix15_0 : (List.finRange 12).countP (fun x => decide (((words 0).map perm15).prod x = x)) =
    fix15 0 := by
  decide +kernel

theorem fix15_1 : (List.finRange 12).countP (fun x => decide (((words 1).map perm15).prod x = x)) =
    fix15 1 := by
  decide +kernel

theorem fix15_2 : (List.finRange 12).countP (fun x => decide (((words 2).map perm15).prod x = x)) =
    fix15 2 := by
  decide +kernel

theorem fix15_3 : (List.finRange 12).countP (fun x => decide (((words 3).map perm15).prod x = x)) =
    fix15 3 := by
  decide +kernel

theorem fix15_4 : (List.finRange 12).countP (fun x => decide (((words 4).map perm15).prod x = x)) =
    fix15 4 := by
  decide +kernel

theorem fix15_5 : (List.finRange 12).countP (fun x => decide (((words 5).map perm15).prod x = x)) =
    fix15 5 := by
  decide +kernel

theorem fix15_6 : (List.finRange 12).countP (fun x => decide (((words 6).map perm15).prod x = x)) =
    fix15 6 := by
  decide +kernel

theorem fix15_7 : (List.finRange 12).countP (fun x => decide (((words 7).map perm15).prod x = x)) =
    fix15 7 := by
  decide +kernel

theorem fix15_8 : (List.finRange 12).countP (fun x => decide (((words 8).map perm15).prod x = x)) =
    fix15 8 := by
  decide +kernel

theorem fix15_9 : (List.finRange 12).countP (fun x => decide (((words 9).map perm15).prod x = x)) =
    fix15 9 := by
  decide +kernel

theorem fix15_10 : (List.finRange 12).countP (fun x => decide (((words 10).map perm15).prod x = x)) =
    fix15 10 := by
  decide +kernel

theorem fix15_11 : (List.finRange 12).countP (fun x => decide (((words 11).map perm15).prod x = x)) =
    fix15 11 := by
  decide +kernel

theorem fix15_12 : (List.finRange 12).countP (fun x => decide (((words 12).map perm15).prod x = x)) =
    fix15 12 := by
  decide +kernel

theorem fix15_13 : (List.finRange 12).countP (fun x => decide (((words 13).map perm15).prod x = x)) =
    fix15 13 := by
  decide +kernel

theorem fix15_14 : (List.finRange 12).countP (fun x => decide (((words 14).map perm15).prod x = x)) =
    fix15 14 := by
  decide +kernel

theorem fix15_15 : (List.finRange 12).countP (fun x => decide (((words 15).map perm15).prod x = x)) =
    fix15 15 := by
  decide +kernel

theorem fix15_16 : (List.finRange 12).countP (fun x => decide (((words 16).map perm15).prod x = x)) =
    fix15 16 := by
  decide +kernel

theorem fix15_17 : (List.finRange 12).countP (fun x => decide (((words 17).map perm15).prod x = x)) =
    fix15 17 := by
  decide +kernel

theorem fix15_18 : (List.finRange 12).countP (fun x => decide (((words 18).map perm15).prod x = x)) =
    fix15 18 := by
  decide +kernel

theorem fix15_19 : (List.finRange 12).countP (fun x => decide (((words 19).map perm15).prod x = x)) =
    fix15 19 := by
  decide +kernel

theorem fix15_20 : (List.finRange 12).countP (fun x => decide (((words 20).map perm15).prod x = x)) =
    fix15 20 := by
  decide +kernel

theorem fix15_21 : (List.finRange 12).countP (fun x => decide (((words 21).map perm15).prod x = x)) =
    fix15 21 := by
  decide +kernel

theorem fix15_22 : (List.finRange 12).countP (fun x => decide (((words 22).map perm15).prod x = x)) =
    fix15 22 := by
  decide +kernel

theorem fix15_23 : (List.finRange 12).countP (fun x => decide (((words 23).map perm15).prod x = x)) =
    fix15 23 := by
  decide +kernel

theorem fix15_24 : (List.finRange 12).countP (fun x => decide (((words 24).map perm15).prod x = x)) =
    fix15 24 := by
  decide +kernel

theorem fix15_25 : (List.finRange 12).countP (fun x => decide (((words 25).map perm15).prod x = x)) =
    fix15 25 := by
  decide +kernel

theorem fix15_26 : (List.finRange 12).countP (fun x => decide (((words 26).map perm15).prod x = x)) =
    fix15 26 := by
  decide +kernel

theorem fix15_27 : (List.finRange 12).countP (fun x => decide (((words 27).map perm15).prod x = x)) =
    fix15 27 := by
  decide +kernel

theorem fix15_28 : (List.finRange 12).countP (fun x => decide (((words 28).map perm15).prod x = x)) =
    fix15 28 := by
  decide +kernel

theorem fix15_29 : (List.finRange 12).countP (fun x => decide (((words 29).map perm15).prod x = x)) =
    fix15 29 := by
  decide +kernel

theorem fix15_30 : (List.finRange 12).countP (fun x => decide (((words 30).map perm15).prod x = x)) =
    fix15 30 := by
  decide +kernel

theorem fix15_31 : (List.finRange 12).countP (fun x => decide (((words 31).map perm15).prod x = x)) =
    fix15 31 := by
  decide +kernel

theorem fix15_32 : (List.finRange 12).countP (fun x => decide (((words 32).map perm15).prod x = x)) =
    fix15 32 := by
  decide +kernel

theorem fix15_33 : (List.finRange 12).countP (fun x => decide (((words 33).map perm15).prod x = x)) =
    fix15 33 := by
  decide +kernel

theorem fix15_eq (c : Fin 34) :
    (List.finRange 12).countP (fun x => decide (((words c).map perm15).prod x = x)) = fix15 c := by
  fin_cases c
  · exact fix15_0
  · exact fix15_1
  · exact fix15_2
  · exact fix15_3
  · exact fix15_4
  · exact fix15_5
  · exact fix15_6
  · exact fix15_7
  · exact fix15_8
  · exact fix15_9
  · exact fix15_10
  · exact fix15_11
  · exact fix15_12
  · exact fix15_13
  · exact fix15_14
  · exact fix15_15
  · exact fix15_16
  · exact fix15_17
  · exact fix15_18
  · exact fix15_19
  · exact fix15_20
  · exact fix15_21
  · exact fix15_22
  · exact fix15_23
  · exact fix15_24
  · exact fix15_25
  · exact fix15_26
  · exact fix15_27
  · exact fix15_28
  · exact fix15_29
  · exact fix15_30
  · exact fix15_31
  · exact fix15_32
  · exact fix15_33

theorem src15_val (c : Fin 34) : (src15).character (rep c) = GoldenInt.toComplex (val15 c) := by
  rw [src15, CharSource.character_kron, msrc_reflc_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm15 perm15_lift words fix15 fix15_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `50` cosets of a subgroup. -/
def perm16 : Fin 4 → Equiv.Perm (Fin 50) :=
  ![permOfCode 6 50 1552509063328730979961619978364685449474102411362559091142209987816498275558682330107478210 1552509063328730979961619978364685449474102411362559091142209987816498275558682330107478210 (by decide +kernel),
    permOfCode 6 50 1552509042067791780894612845306612347305784123058033573201760557117802715916550766597022020 1552509042067791780894612845306612347305784123058033573201760557117802715916550766597022020 (by decide +kernel),
    permOfCode 6 50 1552500934118612315464054433502368612919023571259488172426640856119835211077683139298247110 1552500934118612315464054433502368612919023571259488172426640856119835211077683139298247110 (by decide +kernel),
    permOfCode 6 50 1519211814825356995217416041283595867338403915016083004566613204977236922096324499226813000 1519211814825356995217416041283595867338403915016083004566613204977236922096324499226813000 (by decide +kernel)]

theorem perm16_lift : CoxeterMatrix.H₄.IsLiftable perm16 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 16. -/
def val16 : Fin 34 → GoldenInt := ![gi 50 0, gi 50 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 8 0, gi 8 0, gi 10 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 20 0, gi 20 0, gi 0 0, gi 0 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 16. -/
def fix16 : Fin 34 → ℕ := ![50, 50, 2, 0, 0, 0, 0, 8, 8, 10, 0, 0, 0, 0, 20, 20, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 16: the permutation representation on `50` points. -/
noncomputable def src16 : CharSource CoxeterGroupH4 := permSource cs perm16 perm16_lift

theorem fix16_0 : (List.finRange 50).countP (fun x => decide (((words 0).map perm16).prod x = x)) =
    fix16 0 := by
  decide +kernel

theorem fix16_1 : (List.finRange 50).countP (fun x => decide (((words 1).map perm16).prod x = x)) =
    fix16 1 := by
  decide +kernel

theorem fix16_2 : (List.finRange 50).countP (fun x => decide (((words 2).map perm16).prod x = x)) =
    fix16 2 := by
  decide +kernel

theorem fix16_3 : (List.finRange 50).countP (fun x => decide (((words 3).map perm16).prod x = x)) =
    fix16 3 := by
  decide +kernel

theorem fix16_4 : (List.finRange 50).countP (fun x => decide (((words 4).map perm16).prod x = x)) =
    fix16 4 := by
  decide +kernel

theorem fix16_5 : (List.finRange 50).countP (fun x => decide (((words 5).map perm16).prod x = x)) =
    fix16 5 := by
  decide +kernel

theorem fix16_6 : (List.finRange 50).countP (fun x => decide (((words 6).map perm16).prod x = x)) =
    fix16 6 := by
  decide +kernel

theorem fix16_7 : (List.finRange 50).countP (fun x => decide (((words 7).map perm16).prod x = x)) =
    fix16 7 := by
  decide +kernel

theorem fix16_8 : (List.finRange 50).countP (fun x => decide (((words 8).map perm16).prod x = x)) =
    fix16 8 := by
  decide +kernel

theorem fix16_9 : (List.finRange 50).countP (fun x => decide (((words 9).map perm16).prod x = x)) =
    fix16 9 := by
  decide +kernel

theorem fix16_10 : (List.finRange 50).countP (fun x => decide (((words 10).map perm16).prod x = x)) =
    fix16 10 := by
  decide +kernel

theorem fix16_11 : (List.finRange 50).countP (fun x => decide (((words 11).map perm16).prod x = x)) =
    fix16 11 := by
  decide +kernel

theorem fix16_12 : (List.finRange 50).countP (fun x => decide (((words 12).map perm16).prod x = x)) =
    fix16 12 := by
  decide +kernel

theorem fix16_13 : (List.finRange 50).countP (fun x => decide (((words 13).map perm16).prod x = x)) =
    fix16 13 := by
  decide +kernel

theorem fix16_14 : (List.finRange 50).countP (fun x => decide (((words 14).map perm16).prod x = x)) =
    fix16 14 := by
  decide +kernel

theorem fix16_15 : (List.finRange 50).countP (fun x => decide (((words 15).map perm16).prod x = x)) =
    fix16 15 := by
  decide +kernel

theorem fix16_16 : (List.finRange 50).countP (fun x => decide (((words 16).map perm16).prod x = x)) =
    fix16 16 := by
  decide +kernel

theorem fix16_17 : (List.finRange 50).countP (fun x => decide (((words 17).map perm16).prod x = x)) =
    fix16 17 := by
  decide +kernel

theorem fix16_18 : (List.finRange 50).countP (fun x => decide (((words 18).map perm16).prod x = x)) =
    fix16 18 := by
  decide +kernel

theorem fix16_19 : (List.finRange 50).countP (fun x => decide (((words 19).map perm16).prod x = x)) =
    fix16 19 := by
  decide +kernel

theorem fix16_20 : (List.finRange 50).countP (fun x => decide (((words 20).map perm16).prod x = x)) =
    fix16 20 := by
  decide +kernel

theorem fix16_21 : (List.finRange 50).countP (fun x => decide (((words 21).map perm16).prod x = x)) =
    fix16 21 := by
  decide +kernel

theorem fix16_22 : (List.finRange 50).countP (fun x => decide (((words 22).map perm16).prod x = x)) =
    fix16 22 := by
  decide +kernel

theorem fix16_23 : (List.finRange 50).countP (fun x => decide (((words 23).map perm16).prod x = x)) =
    fix16 23 := by
  decide +kernel

theorem fix16_24 : (List.finRange 50).countP (fun x => decide (((words 24).map perm16).prod x = x)) =
    fix16 24 := by
  decide +kernel

theorem fix16_25 : (List.finRange 50).countP (fun x => decide (((words 25).map perm16).prod x = x)) =
    fix16 25 := by
  decide +kernel

theorem fix16_26 : (List.finRange 50).countP (fun x => decide (((words 26).map perm16).prod x = x)) =
    fix16 26 := by
  decide +kernel

theorem fix16_27 : (List.finRange 50).countP (fun x => decide (((words 27).map perm16).prod x = x)) =
    fix16 27 := by
  decide +kernel

theorem fix16_28 : (List.finRange 50).countP (fun x => decide (((words 28).map perm16).prod x = x)) =
    fix16 28 := by
  decide +kernel

theorem fix16_29 : (List.finRange 50).countP (fun x => decide (((words 29).map perm16).prod x = x)) =
    fix16 29 := by
  decide +kernel

theorem fix16_30 : (List.finRange 50).countP (fun x => decide (((words 30).map perm16).prod x = x)) =
    fix16 30 := by
  decide +kernel

theorem fix16_31 : (List.finRange 50).countP (fun x => decide (((words 31).map perm16).prod x = x)) =
    fix16 31 := by
  decide +kernel

theorem fix16_32 : (List.finRange 50).countP (fun x => decide (((words 32).map perm16).prod x = x)) =
    fix16 32 := by
  decide +kernel

theorem fix16_33 : (List.finRange 50).countP (fun x => decide (((words 33).map perm16).prod x = x)) =
    fix16 33 := by
  decide +kernel

theorem fix16_eq (c : Fin 34) :
    (List.finRange 50).countP (fun x => decide (((words c).map perm16).prod x = x)) = fix16 c := by
  fin_cases c
  · exact fix16_0
  · exact fix16_1
  · exact fix16_2
  · exact fix16_3
  · exact fix16_4
  · exact fix16_5
  · exact fix16_6
  · exact fix16_7
  · exact fix16_8
  · exact fix16_9
  · exact fix16_10
  · exact fix16_11
  · exact fix16_12
  · exact fix16_13
  · exact fix16_14
  · exact fix16_15
  · exact fix16_16
  · exact fix16_17
  · exact fix16_18
  · exact fix16_19
  · exact fix16_20
  · exact fix16_21
  · exact fix16_22
  · exact fix16_23
  · exact fix16_24
  · exact fix16_25
  · exact fix16_26
  · exact fix16_27
  · exact fix16_28
  · exact fix16_29
  · exact fix16_30
  · exact fix16_31
  · exact fix16_32
  · exact fix16_33

theorem src16_val (c : Fin 34) : (src16).character (rep c) = GoldenInt.toComplex (val16 c) := by
  rw [src16, rep, permSource_character_eq cs GoldenInt.toComplex perm16 perm16_lift words fix16 fix16_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `60` cosets of a subgroup. -/
def perm17 : Fin 4 → Equiv.Perm (Fin 60) :=
  ![permOfCode 6 60 2198836908708883456383432548690619779673790565789178692620914343150335849069642342486834887846324976089047041 2198836908708883456383432548690619779673790565789178692620914343150335849069642342486834887846324976089047041 (by decide +kernel),
    permOfCode 6 60 2198819132787157741955524565748428425579227365596536780742016379047817438327207681709269439057973943096311874 2198819132787157741955524565748428425579227365596536780742016379047817438327207681709269439057973943096311874 (by decide +kernel),
    permOfCode 6 60 2198272630727631026123039090500596326013761997679269984815330456334123146087811783520375221073435868545175616 2198272630727631026123039090500596326013761997679269984815330456334123146087811783520375221073435868545175616 (by decide +kernel),
    permOfCode 6 60 2162687135584259594124304316541901410204193025874797826198863220849200819054029488353099810045208147248832771 2162687135584259594124304316541901410204193025874797826198863220849200819054029488353099810045208147248832771 (by decide +kernel)]

theorem perm17_lift : CoxeterMatrix.H₄.IsLiftable perm17 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 17. -/
def val17 : Fin 34 → GoldenInt := ![gi 60 0, gi 60 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 3 0, gi 3 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 5 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 10 0, gi 10 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi 1 0, gi 1 0]

/-- The fixed points of the class representatives in the source 17. -/
def fix17 : Fin 34 → ℕ := ![60, 60, 4, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 10, 10, 0, 0, 0, 0, 2, 1, 1]

/-- The source 17: the permutation representation on `60` points. -/
noncomputable def src17 : CharSource CoxeterGroupH4 := permSource cs perm17 perm17_lift

theorem fix17_0 : (List.finRange 60).countP (fun x => decide (((words 0).map perm17).prod x = x)) =
    fix17 0 := by
  decide +kernel

theorem fix17_1 : (List.finRange 60).countP (fun x => decide (((words 1).map perm17).prod x = x)) =
    fix17 1 := by
  decide +kernel

theorem fix17_2 : (List.finRange 60).countP (fun x => decide (((words 2).map perm17).prod x = x)) =
    fix17 2 := by
  decide +kernel

theorem fix17_3 : (List.finRange 60).countP (fun x => decide (((words 3).map perm17).prod x = x)) =
    fix17 3 := by
  decide +kernel

theorem fix17_4 : (List.finRange 60).countP (fun x => decide (((words 4).map perm17).prod x = x)) =
    fix17 4 := by
  decide +kernel

theorem fix17_5 : (List.finRange 60).countP (fun x => decide (((words 5).map perm17).prod x = x)) =
    fix17 5 := by
  decide +kernel

theorem fix17_6 : (List.finRange 60).countP (fun x => decide (((words 6).map perm17).prod x = x)) =
    fix17 6 := by
  decide +kernel

theorem fix17_7 : (List.finRange 60).countP (fun x => decide (((words 7).map perm17).prod x = x)) =
    fix17 7 := by
  decide +kernel

theorem fix17_8 : (List.finRange 60).countP (fun x => decide (((words 8).map perm17).prod x = x)) =
    fix17 8 := by
  decide +kernel

theorem fix17_9 : (List.finRange 60).countP (fun x => decide (((words 9).map perm17).prod x = x)) =
    fix17 9 := by
  decide +kernel

theorem fix17_10 : (List.finRange 60).countP (fun x => decide (((words 10).map perm17).prod x = x)) =
    fix17 10 := by
  decide +kernel

theorem fix17_11 : (List.finRange 60).countP (fun x => decide (((words 11).map perm17).prod x = x)) =
    fix17 11 := by
  decide +kernel

theorem fix17_12 : (List.finRange 60).countP (fun x => decide (((words 12).map perm17).prod x = x)) =
    fix17 12 := by
  decide +kernel

theorem fix17_13 : (List.finRange 60).countP (fun x => decide (((words 13).map perm17).prod x = x)) =
    fix17 13 := by
  decide +kernel

theorem fix17_14 : (List.finRange 60).countP (fun x => decide (((words 14).map perm17).prod x = x)) =
    fix17 14 := by
  decide +kernel

theorem fix17_15 : (List.finRange 60).countP (fun x => decide (((words 15).map perm17).prod x = x)) =
    fix17 15 := by
  decide +kernel

theorem fix17_16 : (List.finRange 60).countP (fun x => decide (((words 16).map perm17).prod x = x)) =
    fix17 16 := by
  decide +kernel

theorem fix17_17 : (List.finRange 60).countP (fun x => decide (((words 17).map perm17).prod x = x)) =
    fix17 17 := by
  decide +kernel

theorem fix17_18 : (List.finRange 60).countP (fun x => decide (((words 18).map perm17).prod x = x)) =
    fix17 18 := by
  decide +kernel

theorem fix17_19 : (List.finRange 60).countP (fun x => decide (((words 19).map perm17).prod x = x)) =
    fix17 19 := by
  decide +kernel

theorem fix17_20 : (List.finRange 60).countP (fun x => decide (((words 20).map perm17).prod x = x)) =
    fix17 20 := by
  decide +kernel

theorem fix17_21 : (List.finRange 60).countP (fun x => decide (((words 21).map perm17).prod x = x)) =
    fix17 21 := by
  decide +kernel

theorem fix17_22 : (List.finRange 60).countP (fun x => decide (((words 22).map perm17).prod x = x)) =
    fix17 22 := by
  decide +kernel

theorem fix17_23 : (List.finRange 60).countP (fun x => decide (((words 23).map perm17).prod x = x)) =
    fix17 23 := by
  decide +kernel

theorem fix17_24 : (List.finRange 60).countP (fun x => decide (((words 24).map perm17).prod x = x)) =
    fix17 24 := by
  decide +kernel

theorem fix17_25 : (List.finRange 60).countP (fun x => decide (((words 25).map perm17).prod x = x)) =
    fix17 25 := by
  decide +kernel

theorem fix17_26 : (List.finRange 60).countP (fun x => decide (((words 26).map perm17).prod x = x)) =
    fix17 26 := by
  decide +kernel

theorem fix17_27 : (List.finRange 60).countP (fun x => decide (((words 27).map perm17).prod x = x)) =
    fix17 27 := by
  decide +kernel

theorem fix17_28 : (List.finRange 60).countP (fun x => decide (((words 28).map perm17).prod x = x)) =
    fix17 28 := by
  decide +kernel

theorem fix17_29 : (List.finRange 60).countP (fun x => decide (((words 29).map perm17).prod x = x)) =
    fix17 29 := by
  decide +kernel

theorem fix17_30 : (List.finRange 60).countP (fun x => decide (((words 30).map perm17).prod x = x)) =
    fix17 30 := by
  decide +kernel

theorem fix17_31 : (List.finRange 60).countP (fun x => decide (((words 31).map perm17).prod x = x)) =
    fix17 31 := by
  decide +kernel

theorem fix17_32 : (List.finRange 60).countP (fun x => decide (((words 32).map perm17).prod x = x)) =
    fix17 32 := by
  decide +kernel

theorem fix17_33 : (List.finRange 60).countP (fun x => decide (((words 33).map perm17).prod x = x)) =
    fix17 33 := by
  decide +kernel

theorem fix17_eq (c : Fin 34) :
    (List.finRange 60).countP (fun x => decide (((words c).map perm17).prod x = x)) = fix17 c := by
  fin_cases c
  · exact fix17_0
  · exact fix17_1
  · exact fix17_2
  · exact fix17_3
  · exact fix17_4
  · exact fix17_5
  · exact fix17_6
  · exact fix17_7
  · exact fix17_8
  · exact fix17_9
  · exact fix17_10
  · exact fix17_11
  · exact fix17_12
  · exact fix17_13
  · exact fix17_14
  · exact fix17_15
  · exact fix17_16
  · exact fix17_17
  · exact fix17_18
  · exact fix17_19
  · exact fix17_20
  · exact fix17_21
  · exact fix17_22
  · exact fix17_23
  · exact fix17_24
  · exact fix17_25
  · exact fix17_26
  · exact fix17_27
  · exact fix17_28
  · exact fix17_29
  · exact fix17_30
  · exact fix17_31
  · exact fix17_32
  · exact fix17_33

theorem src17_val (c : Fin 34) : (src17).character (rep c) = GoldenInt.toComplex (val17 c) := by
  rw [src17, rep, permSource_character_eq cs GoldenInt.toComplex perm17 perm17_lift words fix17 fix17_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `60` cosets of a subgroup. -/
def perm18 : Fin 4 → Equiv.Perm (Fin 60) :=
  ![permOfCode 6 60 2162714443304411459477811923532894324124806182922871561486790580399465355210766621065348352079786595171966977 2162714443304411459477811923532894324124806182922871561486790580399465355210766621065348352079786595171966977 (by decide +kernel),
    permOfCode 6 60 2198272630798635534767243098738885206405225074925662637866000691966599641830541679384395503247609893043568706 2198272630798635534767243098738885206405225074925662637866000691966599641830541679384395503247609893043568706 (by decide +kernel),
    permOfCode 6 60 2198828225359325559119659357137326844696713583205194643691994214100532851216682952806313352897431591255298112 2198828225359325559119659357137326844696713583205194643691994214100532851216682952806313352897431591255298112 (by decide +kernel),
    permOfCode 6 60 2198836908640590016644419338875060696018092429098887668935762002101495689385053694766717975039990854001385731 2198836908640590016644419338875060696018092429098887668935762002101495689385053694766717975039990854001385731 (by decide +kernel)]

theorem perm18_lift : CoxeterMatrix.H₄.IsLiftable perm18 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 18. -/
def val18 : Fin 34 → GoldenInt := ![gi 60 0, gi 60 0, gi 4 0, gi 5 0, gi 5 0, gi 5 0, gi 5 0, gi 3 0, gi 3 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 16 0, gi 16 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi 1 0, gi 1 0]

/-- The fixed points of the class representatives in the source 18. -/
def fix18 : Fin 34 → ℕ := ![60, 60, 4, 5, 5, 5, 5, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 1, 1, 1, 1, 0, 1, 1]

/-- The source 18: the permutation representation on `60` points. -/
noncomputable def src18 : CharSource CoxeterGroupH4 := permSource cs perm18 perm18_lift

theorem fix18_0 : (List.finRange 60).countP (fun x => decide (((words 0).map perm18).prod x = x)) =
    fix18 0 := by
  decide +kernel

theorem fix18_1 : (List.finRange 60).countP (fun x => decide (((words 1).map perm18).prod x = x)) =
    fix18 1 := by
  decide +kernel

theorem fix18_2 : (List.finRange 60).countP (fun x => decide (((words 2).map perm18).prod x = x)) =
    fix18 2 := by
  decide +kernel

theorem fix18_3 : (List.finRange 60).countP (fun x => decide (((words 3).map perm18).prod x = x)) =
    fix18 3 := by
  decide +kernel

theorem fix18_4 : (List.finRange 60).countP (fun x => decide (((words 4).map perm18).prod x = x)) =
    fix18 4 := by
  decide +kernel

theorem fix18_5 : (List.finRange 60).countP (fun x => decide (((words 5).map perm18).prod x = x)) =
    fix18 5 := by
  decide +kernel

theorem fix18_6 : (List.finRange 60).countP (fun x => decide (((words 6).map perm18).prod x = x)) =
    fix18 6 := by
  decide +kernel

theorem fix18_7 : (List.finRange 60).countP (fun x => decide (((words 7).map perm18).prod x = x)) =
    fix18 7 := by
  decide +kernel

theorem fix18_8 : (List.finRange 60).countP (fun x => decide (((words 8).map perm18).prod x = x)) =
    fix18 8 := by
  decide +kernel

theorem fix18_9 : (List.finRange 60).countP (fun x => decide (((words 9).map perm18).prod x = x)) =
    fix18 9 := by
  decide +kernel

theorem fix18_10 : (List.finRange 60).countP (fun x => decide (((words 10).map perm18).prod x = x)) =
    fix18 10 := by
  decide +kernel

theorem fix18_11 : (List.finRange 60).countP (fun x => decide (((words 11).map perm18).prod x = x)) =
    fix18 11 := by
  decide +kernel

theorem fix18_12 : (List.finRange 60).countP (fun x => decide (((words 12).map perm18).prod x = x)) =
    fix18 12 := by
  decide +kernel

theorem fix18_13 : (List.finRange 60).countP (fun x => decide (((words 13).map perm18).prod x = x)) =
    fix18 13 := by
  decide +kernel

theorem fix18_14 : (List.finRange 60).countP (fun x => decide (((words 14).map perm18).prod x = x)) =
    fix18 14 := by
  decide +kernel

theorem fix18_15 : (List.finRange 60).countP (fun x => decide (((words 15).map perm18).prod x = x)) =
    fix18 15 := by
  decide +kernel

theorem fix18_16 : (List.finRange 60).countP (fun x => decide (((words 16).map perm18).prod x = x)) =
    fix18 16 := by
  decide +kernel

theorem fix18_17 : (List.finRange 60).countP (fun x => decide (((words 17).map perm18).prod x = x)) =
    fix18 17 := by
  decide +kernel

theorem fix18_18 : (List.finRange 60).countP (fun x => decide (((words 18).map perm18).prod x = x)) =
    fix18 18 := by
  decide +kernel

theorem fix18_19 : (List.finRange 60).countP (fun x => decide (((words 19).map perm18).prod x = x)) =
    fix18 19 := by
  decide +kernel

theorem fix18_20 : (List.finRange 60).countP (fun x => decide (((words 20).map perm18).prod x = x)) =
    fix18 20 := by
  decide +kernel

theorem fix18_21 : (List.finRange 60).countP (fun x => decide (((words 21).map perm18).prod x = x)) =
    fix18 21 := by
  decide +kernel

theorem fix18_22 : (List.finRange 60).countP (fun x => decide (((words 22).map perm18).prod x = x)) =
    fix18 22 := by
  decide +kernel

theorem fix18_23 : (List.finRange 60).countP (fun x => decide (((words 23).map perm18).prod x = x)) =
    fix18 23 := by
  decide +kernel

theorem fix18_24 : (List.finRange 60).countP (fun x => decide (((words 24).map perm18).prod x = x)) =
    fix18 24 := by
  decide +kernel

theorem fix18_25 : (List.finRange 60).countP (fun x => decide (((words 25).map perm18).prod x = x)) =
    fix18 25 := by
  decide +kernel

theorem fix18_26 : (List.finRange 60).countP (fun x => decide (((words 26).map perm18).prod x = x)) =
    fix18 26 := by
  decide +kernel

theorem fix18_27 : (List.finRange 60).countP (fun x => decide (((words 27).map perm18).prod x = x)) =
    fix18 27 := by
  decide +kernel

theorem fix18_28 : (List.finRange 60).countP (fun x => decide (((words 28).map perm18).prod x = x)) =
    fix18 28 := by
  decide +kernel

theorem fix18_29 : (List.finRange 60).countP (fun x => decide (((words 29).map perm18).prod x = x)) =
    fix18 29 := by
  decide +kernel

theorem fix18_30 : (List.finRange 60).countP (fun x => decide (((words 30).map perm18).prod x = x)) =
    fix18 30 := by
  decide +kernel

theorem fix18_31 : (List.finRange 60).countP (fun x => decide (((words 31).map perm18).prod x = x)) =
    fix18 31 := by
  decide +kernel

theorem fix18_32 : (List.finRange 60).countP (fun x => decide (((words 32).map perm18).prod x = x)) =
    fix18 32 := by
  decide +kernel

theorem fix18_33 : (List.finRange 60).countP (fun x => decide (((words 33).map perm18).prod x = x)) =
    fix18 33 := by
  decide +kernel

theorem fix18_eq (c : Fin 34) :
    (List.finRange 60).countP (fun x => decide (((words c).map perm18).prod x = x)) = fix18 c := by
  fin_cases c
  · exact fix18_0
  · exact fix18_1
  · exact fix18_2
  · exact fix18_3
  · exact fix18_4
  · exact fix18_5
  · exact fix18_6
  · exact fix18_7
  · exact fix18_8
  · exact fix18_9
  · exact fix18_10
  · exact fix18_11
  · exact fix18_12
  · exact fix18_13
  · exact fix18_14
  · exact fix18_15
  · exact fix18_16
  · exact fix18_17
  · exact fix18_18
  · exact fix18_19
  · exact fix18_20
  · exact fix18_21
  · exact fix18_22
  · exact fix18_23
  · exact fix18_24
  · exact fix18_25
  · exact fix18_26
  · exact fix18_27
  · exact fix18_28
  · exact fix18_29
  · exact fix18_30
  · exact fix18_31
  · exact fix18_32
  · exact fix18_33

theorem src18_val (c : Fin 34) : (src18).character (rep c) = GoldenInt.toComplex (val18 c) := by
  rw [src18, rep, permSource_character_eq cs GoldenInt.toComplex perm18 perm18_lift words fix18 fix18_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `60` cosets of a subgroup. -/
def perm19 : Fin 4 → Equiv.Perm (Fin 60) :=
  ![permOfCode 6 60 38744466098529802549328731991218735671513890220409651344418029379388645836846348256689821019024382459776746 38744466098529802549328731991218735671513890220409651344418029379388645836846348256689821019024382459776746 (by decide +kernel),
    permOfCode 6 60 1826052509559095324725019514203413084897598860480663177617877011759069644315415453019971803511417789511680714 1826052509559095324725019514203413084897598860480663177617877011759069644315415453019971803511417789511680714 (by decide +kernel),
    permOfCode 6 60 2162696249821217617891806227531762210810924088337236884251460067121386853816338342257617096197967723024875714 2162696249821217617891806227531762210810924088337236884251460067121386853816338342257617096197967723024875714 (by decide +kernel),
    permOfCode 6 60 1566824444487195477973122425732465982268755450651722721099535665455983282010349915665673570317983685218156545 1566824444487195477973122425732465982268755450651722721099535665455983282010349915665673570317983685218156545 (by decide +kernel)]

theorem perm19_lift : CoxeterMatrix.H₄.IsLiftable perm19 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 19. -/
def val19 : Fin 34 → GoldenInt := ![gi 60 0, gi 60 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 16 0, gi 5 0, gi 5 0, gi 5 0, gi 5 0, gi 12 0, gi 12 0, gi 1 0, gi 1 0, gi 4 0, gi 0 0, gi 0 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 19. -/
def fix19 : Fin 34 → ℕ := ![60, 60, 4, 0, 0, 0, 0, 0, 0, 16, 5, 5, 5, 5, 12, 12, 1, 1, 4, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 19: the permutation representation on `60` points. -/
noncomputable def src19 : CharSource CoxeterGroupH4 := permSource cs perm19 perm19_lift

theorem fix19_0 : (List.finRange 60).countP (fun x => decide (((words 0).map perm19).prod x = x)) =
    fix19 0 := by
  decide +kernel

theorem fix19_1 : (List.finRange 60).countP (fun x => decide (((words 1).map perm19).prod x = x)) =
    fix19 1 := by
  decide +kernel

theorem fix19_2 : (List.finRange 60).countP (fun x => decide (((words 2).map perm19).prod x = x)) =
    fix19 2 := by
  decide +kernel

theorem fix19_3 : (List.finRange 60).countP (fun x => decide (((words 3).map perm19).prod x = x)) =
    fix19 3 := by
  decide +kernel

theorem fix19_4 : (List.finRange 60).countP (fun x => decide (((words 4).map perm19).prod x = x)) =
    fix19 4 := by
  decide +kernel

theorem fix19_5 : (List.finRange 60).countP (fun x => decide (((words 5).map perm19).prod x = x)) =
    fix19 5 := by
  decide +kernel

theorem fix19_6 : (List.finRange 60).countP (fun x => decide (((words 6).map perm19).prod x = x)) =
    fix19 6 := by
  decide +kernel

theorem fix19_7 : (List.finRange 60).countP (fun x => decide (((words 7).map perm19).prod x = x)) =
    fix19 7 := by
  decide +kernel

theorem fix19_8 : (List.finRange 60).countP (fun x => decide (((words 8).map perm19).prod x = x)) =
    fix19 8 := by
  decide +kernel

theorem fix19_9 : (List.finRange 60).countP (fun x => decide (((words 9).map perm19).prod x = x)) =
    fix19 9 := by
  decide +kernel

theorem fix19_10 : (List.finRange 60).countP (fun x => decide (((words 10).map perm19).prod x = x)) =
    fix19 10 := by
  decide +kernel

theorem fix19_11 : (List.finRange 60).countP (fun x => decide (((words 11).map perm19).prod x = x)) =
    fix19 11 := by
  decide +kernel

theorem fix19_12 : (List.finRange 60).countP (fun x => decide (((words 12).map perm19).prod x = x)) =
    fix19 12 := by
  decide +kernel

theorem fix19_13 : (List.finRange 60).countP (fun x => decide (((words 13).map perm19).prod x = x)) =
    fix19 13 := by
  decide +kernel

theorem fix19_14 : (List.finRange 60).countP (fun x => decide (((words 14).map perm19).prod x = x)) =
    fix19 14 := by
  decide +kernel

theorem fix19_15 : (List.finRange 60).countP (fun x => decide (((words 15).map perm19).prod x = x)) =
    fix19 15 := by
  decide +kernel

theorem fix19_16 : (List.finRange 60).countP (fun x => decide (((words 16).map perm19).prod x = x)) =
    fix19 16 := by
  decide +kernel

theorem fix19_17 : (List.finRange 60).countP (fun x => decide (((words 17).map perm19).prod x = x)) =
    fix19 17 := by
  decide +kernel

theorem fix19_18 : (List.finRange 60).countP (fun x => decide (((words 18).map perm19).prod x = x)) =
    fix19 18 := by
  decide +kernel

theorem fix19_19 : (List.finRange 60).countP (fun x => decide (((words 19).map perm19).prod x = x)) =
    fix19 19 := by
  decide +kernel

theorem fix19_20 : (List.finRange 60).countP (fun x => decide (((words 20).map perm19).prod x = x)) =
    fix19 20 := by
  decide +kernel

theorem fix19_21 : (List.finRange 60).countP (fun x => decide (((words 21).map perm19).prod x = x)) =
    fix19 21 := by
  decide +kernel

theorem fix19_22 : (List.finRange 60).countP (fun x => decide (((words 22).map perm19).prod x = x)) =
    fix19 22 := by
  decide +kernel

theorem fix19_23 : (List.finRange 60).countP (fun x => decide (((words 23).map perm19).prod x = x)) =
    fix19 23 := by
  decide +kernel

theorem fix19_24 : (List.finRange 60).countP (fun x => decide (((words 24).map perm19).prod x = x)) =
    fix19 24 := by
  decide +kernel

theorem fix19_25 : (List.finRange 60).countP (fun x => decide (((words 25).map perm19).prod x = x)) =
    fix19 25 := by
  decide +kernel

theorem fix19_26 : (List.finRange 60).countP (fun x => decide (((words 26).map perm19).prod x = x)) =
    fix19 26 := by
  decide +kernel

theorem fix19_27 : (List.finRange 60).countP (fun x => decide (((words 27).map perm19).prod x = x)) =
    fix19 27 := by
  decide +kernel

theorem fix19_28 : (List.finRange 60).countP (fun x => decide (((words 28).map perm19).prod x = x)) =
    fix19 28 := by
  decide +kernel

theorem fix19_29 : (List.finRange 60).countP (fun x => decide (((words 29).map perm19).prod x = x)) =
    fix19 29 := by
  decide +kernel

theorem fix19_30 : (List.finRange 60).countP (fun x => decide (((words 30).map perm19).prod x = x)) =
    fix19 30 := by
  decide +kernel

theorem fix19_31 : (List.finRange 60).countP (fun x => decide (((words 31).map perm19).prod x = x)) =
    fix19 31 := by
  decide +kernel

theorem fix19_32 : (List.finRange 60).countP (fun x => decide (((words 32).map perm19).prod x = x)) =
    fix19 32 := by
  decide +kernel

theorem fix19_33 : (List.finRange 60).countP (fun x => decide (((words 33).map perm19).prod x = x)) =
    fix19 33 := by
  decide +kernel

theorem fix19_eq (c : Fin 34) :
    (List.finRange 60).countP (fun x => decide (((words c).map perm19).prod x = x)) = fix19 c := by
  fin_cases c
  · exact fix19_0
  · exact fix19_1
  · exact fix19_2
  · exact fix19_3
  · exact fix19_4
  · exact fix19_5
  · exact fix19_6
  · exact fix19_7
  · exact fix19_8
  · exact fix19_9
  · exact fix19_10
  · exact fix19_11
  · exact fix19_12
  · exact fix19_13
  · exact fix19_14
  · exact fix19_15
  · exact fix19_16
  · exact fix19_17
  · exact fix19_18
  · exact fix19_19
  · exact fix19_20
  · exact fix19_21
  · exact fix19_22
  · exact fix19_23
  · exact fix19_24
  · exact fix19_25
  · exact fix19_26
  · exact fix19_27
  · exact fix19_28
  · exact fix19_29
  · exact fix19_30
  · exact fix19_31
  · exact fix19_32
  · exact fix19_33

theorem src19_val (c : Fin 34) : (src19).character (rep c) = GoldenInt.toComplex (val19 c) := by
  rw [src19, rep, permSource_character_eq cs GoldenInt.toComplex perm19 perm19_lift words fix19 fix19_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm20 : Fin 4 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 211803083910 211803083910 (by decide +kernel),
    permOfCode 4 10 216165423105 216165423105 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm20_lift : CoxeterMatrix.H₄.IsLiftable perm20 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `10` points of the source 20. -/
def fix20 : Fin 34 → ℕ := ![10, 10, 2, 0, 0, 0, 0, 4, 4, 6, 5, 5, 5, 5, 7, 7, 1, 1, 3, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 20. -/
def val20 : Fin 34 → GoldenInt := ![gi 60 0, gi 60 0, gi (-4) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 12 0, gi (20) (-5), gi (20) (-5), gi 15 5, gi 15 5, gi 21 0, gi 21 0, gi (0) (-1), gi (-1) (1), gi (-3) (0), gi 0 0, gi 0 0, gi (2) (-2), gi (2) (-2), gi 0 2, gi 0 2, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 20: the product of the matrices `ext2c` and the permutations on `10` points. -/
noncomputable def src20 : CharSource CoxeterGroupH4 := (msrc_ext2c).kron (permSource cs perm20 perm20_lift)

theorem fix20_0 : (List.finRange 10).countP (fun x => decide (((words 0).map perm20).prod x = x)) =
    fix20 0 := by
  decide +kernel

theorem fix20_1 : (List.finRange 10).countP (fun x => decide (((words 1).map perm20).prod x = x)) =
    fix20 1 := by
  decide +kernel

theorem fix20_2 : (List.finRange 10).countP (fun x => decide (((words 2).map perm20).prod x = x)) =
    fix20 2 := by
  decide +kernel

theorem fix20_3 : (List.finRange 10).countP (fun x => decide (((words 3).map perm20).prod x = x)) =
    fix20 3 := by
  decide +kernel

theorem fix20_4 : (List.finRange 10).countP (fun x => decide (((words 4).map perm20).prod x = x)) =
    fix20 4 := by
  decide +kernel

theorem fix20_5 : (List.finRange 10).countP (fun x => decide (((words 5).map perm20).prod x = x)) =
    fix20 5 := by
  decide +kernel

theorem fix20_6 : (List.finRange 10).countP (fun x => decide (((words 6).map perm20).prod x = x)) =
    fix20 6 := by
  decide +kernel

theorem fix20_7 : (List.finRange 10).countP (fun x => decide (((words 7).map perm20).prod x = x)) =
    fix20 7 := by
  decide +kernel

theorem fix20_8 : (List.finRange 10).countP (fun x => decide (((words 8).map perm20).prod x = x)) =
    fix20 8 := by
  decide +kernel

theorem fix20_9 : (List.finRange 10).countP (fun x => decide (((words 9).map perm20).prod x = x)) =
    fix20 9 := by
  decide +kernel

theorem fix20_10 : (List.finRange 10).countP (fun x => decide (((words 10).map perm20).prod x = x)) =
    fix20 10 := by
  decide +kernel

theorem fix20_11 : (List.finRange 10).countP (fun x => decide (((words 11).map perm20).prod x = x)) =
    fix20 11 := by
  decide +kernel

theorem fix20_12 : (List.finRange 10).countP (fun x => decide (((words 12).map perm20).prod x = x)) =
    fix20 12 := by
  decide +kernel

theorem fix20_13 : (List.finRange 10).countP (fun x => decide (((words 13).map perm20).prod x = x)) =
    fix20 13 := by
  decide +kernel

theorem fix20_14 : (List.finRange 10).countP (fun x => decide (((words 14).map perm20).prod x = x)) =
    fix20 14 := by
  decide +kernel

theorem fix20_15 : (List.finRange 10).countP (fun x => decide (((words 15).map perm20).prod x = x)) =
    fix20 15 := by
  decide +kernel

theorem fix20_16 : (List.finRange 10).countP (fun x => decide (((words 16).map perm20).prod x = x)) =
    fix20 16 := by
  decide +kernel

theorem fix20_17 : (List.finRange 10).countP (fun x => decide (((words 17).map perm20).prod x = x)) =
    fix20 17 := by
  decide +kernel

theorem fix20_18 : (List.finRange 10).countP (fun x => decide (((words 18).map perm20).prod x = x)) =
    fix20 18 := by
  decide +kernel

theorem fix20_19 : (List.finRange 10).countP (fun x => decide (((words 19).map perm20).prod x = x)) =
    fix20 19 := by
  decide +kernel

theorem fix20_20 : (List.finRange 10).countP (fun x => decide (((words 20).map perm20).prod x = x)) =
    fix20 20 := by
  decide +kernel

theorem fix20_21 : (List.finRange 10).countP (fun x => decide (((words 21).map perm20).prod x = x)) =
    fix20 21 := by
  decide +kernel

theorem fix20_22 : (List.finRange 10).countP (fun x => decide (((words 22).map perm20).prod x = x)) =
    fix20 22 := by
  decide +kernel

theorem fix20_23 : (List.finRange 10).countP (fun x => decide (((words 23).map perm20).prod x = x)) =
    fix20 23 := by
  decide +kernel

theorem fix20_24 : (List.finRange 10).countP (fun x => decide (((words 24).map perm20).prod x = x)) =
    fix20 24 := by
  decide +kernel

theorem fix20_25 : (List.finRange 10).countP (fun x => decide (((words 25).map perm20).prod x = x)) =
    fix20 25 := by
  decide +kernel

theorem fix20_26 : (List.finRange 10).countP (fun x => decide (((words 26).map perm20).prod x = x)) =
    fix20 26 := by
  decide +kernel

theorem fix20_27 : (List.finRange 10).countP (fun x => decide (((words 27).map perm20).prod x = x)) =
    fix20 27 := by
  decide +kernel

theorem fix20_28 : (List.finRange 10).countP (fun x => decide (((words 28).map perm20).prod x = x)) =
    fix20 28 := by
  decide +kernel

theorem fix20_29 : (List.finRange 10).countP (fun x => decide (((words 29).map perm20).prod x = x)) =
    fix20 29 := by
  decide +kernel

theorem fix20_30 : (List.finRange 10).countP (fun x => decide (((words 30).map perm20).prod x = x)) =
    fix20 30 := by
  decide +kernel

theorem fix20_31 : (List.finRange 10).countP (fun x => decide (((words 31).map perm20).prod x = x)) =
    fix20 31 := by
  decide +kernel

theorem fix20_32 : (List.finRange 10).countP (fun x => decide (((words 32).map perm20).prod x = x)) =
    fix20 32 := by
  decide +kernel

theorem fix20_33 : (List.finRange 10).countP (fun x => decide (((words 33).map perm20).prod x = x)) =
    fix20 33 := by
  decide +kernel

theorem fix20_eq (c : Fin 34) :
    (List.finRange 10).countP (fun x => decide (((words c).map perm20).prod x = x)) = fix20 c := by
  fin_cases c
  · exact fix20_0
  · exact fix20_1
  · exact fix20_2
  · exact fix20_3
  · exact fix20_4
  · exact fix20_5
  · exact fix20_6
  · exact fix20_7
  · exact fix20_8
  · exact fix20_9
  · exact fix20_10
  · exact fix20_11
  · exact fix20_12
  · exact fix20_13
  · exact fix20_14
  · exact fix20_15
  · exact fix20_16
  · exact fix20_17
  · exact fix20_18
  · exact fix20_19
  · exact fix20_20
  · exact fix20_21
  · exact fix20_22
  · exact fix20_23
  · exact fix20_24
  · exact fix20_25
  · exact fix20_26
  · exact fix20_27
  · exact fix20_28
  · exact fix20_29
  · exact fix20_30
  · exact fix20_31
  · exact fix20_32
  · exact fix20_33

theorem src20_val (c : Fin 34) : (src20).character (rep c) = GoldenInt.toComplex (val20 c) := by
  rw [src20, CharSource.character_kron, msrc_ext2c_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm20 perm20_lift words fix20 fix20_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm21 : Fin 4 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 211803083910 211803083910 (by decide +kernel),
    permOfCode 4 10 216165423105 216165423105 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm21_lift : CoxeterMatrix.H₄.IsLiftable perm21 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `10` points of the source 21. -/
def fix21 : Fin 34 → ℕ := ![10, 10, 2, 0, 0, 0, 0, 4, 4, 6, 5, 5, 5, 5, 7, 7, 1, 1, 3, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 21. -/
def val21 : Fin 34 → GoldenInt := ![gi 60 0, gi 60 0, gi (-4) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 12 0, gi 15 5, gi 15 5, gi (20) (-5), gi (20) (-5), gi 21 0, gi 21 0, gi (-1) (1), gi (0) (-1), gi (-3) (0), gi 0 0, gi 0 0, gi 0 2, gi 0 2, gi (2) (-2), gi (2) (-2), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 21: the product of the matrices `ext2` and the permutations on `10` points. -/
noncomputable def src21 : CharSource CoxeterGroupH4 := (msrc_ext2).kron (permSource cs perm21 perm21_lift)

theorem fix21_0 : (List.finRange 10).countP (fun x => decide (((words 0).map perm21).prod x = x)) =
    fix21 0 := by
  decide +kernel

theorem fix21_1 : (List.finRange 10).countP (fun x => decide (((words 1).map perm21).prod x = x)) =
    fix21 1 := by
  decide +kernel

theorem fix21_2 : (List.finRange 10).countP (fun x => decide (((words 2).map perm21).prod x = x)) =
    fix21 2 := by
  decide +kernel

theorem fix21_3 : (List.finRange 10).countP (fun x => decide (((words 3).map perm21).prod x = x)) =
    fix21 3 := by
  decide +kernel

theorem fix21_4 : (List.finRange 10).countP (fun x => decide (((words 4).map perm21).prod x = x)) =
    fix21 4 := by
  decide +kernel

theorem fix21_5 : (List.finRange 10).countP (fun x => decide (((words 5).map perm21).prod x = x)) =
    fix21 5 := by
  decide +kernel

theorem fix21_6 : (List.finRange 10).countP (fun x => decide (((words 6).map perm21).prod x = x)) =
    fix21 6 := by
  decide +kernel

theorem fix21_7 : (List.finRange 10).countP (fun x => decide (((words 7).map perm21).prod x = x)) =
    fix21 7 := by
  decide +kernel

theorem fix21_8 : (List.finRange 10).countP (fun x => decide (((words 8).map perm21).prod x = x)) =
    fix21 8 := by
  decide +kernel

theorem fix21_9 : (List.finRange 10).countP (fun x => decide (((words 9).map perm21).prod x = x)) =
    fix21 9 := by
  decide +kernel

theorem fix21_10 : (List.finRange 10).countP (fun x => decide (((words 10).map perm21).prod x = x)) =
    fix21 10 := by
  decide +kernel

theorem fix21_11 : (List.finRange 10).countP (fun x => decide (((words 11).map perm21).prod x = x)) =
    fix21 11 := by
  decide +kernel

theorem fix21_12 : (List.finRange 10).countP (fun x => decide (((words 12).map perm21).prod x = x)) =
    fix21 12 := by
  decide +kernel

theorem fix21_13 : (List.finRange 10).countP (fun x => decide (((words 13).map perm21).prod x = x)) =
    fix21 13 := by
  decide +kernel

theorem fix21_14 : (List.finRange 10).countP (fun x => decide (((words 14).map perm21).prod x = x)) =
    fix21 14 := by
  decide +kernel

theorem fix21_15 : (List.finRange 10).countP (fun x => decide (((words 15).map perm21).prod x = x)) =
    fix21 15 := by
  decide +kernel

theorem fix21_16 : (List.finRange 10).countP (fun x => decide (((words 16).map perm21).prod x = x)) =
    fix21 16 := by
  decide +kernel

theorem fix21_17 : (List.finRange 10).countP (fun x => decide (((words 17).map perm21).prod x = x)) =
    fix21 17 := by
  decide +kernel

theorem fix21_18 : (List.finRange 10).countP (fun x => decide (((words 18).map perm21).prod x = x)) =
    fix21 18 := by
  decide +kernel

theorem fix21_19 : (List.finRange 10).countP (fun x => decide (((words 19).map perm21).prod x = x)) =
    fix21 19 := by
  decide +kernel

theorem fix21_20 : (List.finRange 10).countP (fun x => decide (((words 20).map perm21).prod x = x)) =
    fix21 20 := by
  decide +kernel

theorem fix21_21 : (List.finRange 10).countP (fun x => decide (((words 21).map perm21).prod x = x)) =
    fix21 21 := by
  decide +kernel

theorem fix21_22 : (List.finRange 10).countP (fun x => decide (((words 22).map perm21).prod x = x)) =
    fix21 22 := by
  decide +kernel

theorem fix21_23 : (List.finRange 10).countP (fun x => decide (((words 23).map perm21).prod x = x)) =
    fix21 23 := by
  decide +kernel

theorem fix21_24 : (List.finRange 10).countP (fun x => decide (((words 24).map perm21).prod x = x)) =
    fix21 24 := by
  decide +kernel

theorem fix21_25 : (List.finRange 10).countP (fun x => decide (((words 25).map perm21).prod x = x)) =
    fix21 25 := by
  decide +kernel

theorem fix21_26 : (List.finRange 10).countP (fun x => decide (((words 26).map perm21).prod x = x)) =
    fix21 26 := by
  decide +kernel

theorem fix21_27 : (List.finRange 10).countP (fun x => decide (((words 27).map perm21).prod x = x)) =
    fix21 27 := by
  decide +kernel

theorem fix21_28 : (List.finRange 10).countP (fun x => decide (((words 28).map perm21).prod x = x)) =
    fix21 28 := by
  decide +kernel

theorem fix21_29 : (List.finRange 10).countP (fun x => decide (((words 29).map perm21).prod x = x)) =
    fix21 29 := by
  decide +kernel

theorem fix21_30 : (List.finRange 10).countP (fun x => decide (((words 30).map perm21).prod x = x)) =
    fix21 30 := by
  decide +kernel

theorem fix21_31 : (List.finRange 10).countP (fun x => decide (((words 31).map perm21).prod x = x)) =
    fix21 31 := by
  decide +kernel

theorem fix21_32 : (List.finRange 10).countP (fun x => decide (((words 32).map perm21).prod x = x)) =
    fix21 32 := by
  decide +kernel

theorem fix21_33 : (List.finRange 10).countP (fun x => decide (((words 33).map perm21).prod x = x)) =
    fix21 33 := by
  decide +kernel

theorem fix21_eq (c : Fin 34) :
    (List.finRange 10).countP (fun x => decide (((words c).map perm21).prod x = x)) = fix21 c := by
  fin_cases c
  · exact fix21_0
  · exact fix21_1
  · exact fix21_2
  · exact fix21_3
  · exact fix21_4
  · exact fix21_5
  · exact fix21_6
  · exact fix21_7
  · exact fix21_8
  · exact fix21_9
  · exact fix21_10
  · exact fix21_11
  · exact fix21_12
  · exact fix21_13
  · exact fix21_14
  · exact fix21_15
  · exact fix21_16
  · exact fix21_17
  · exact fix21_18
  · exact fix21_19
  · exact fix21_20
  · exact fix21_21
  · exact fix21_22
  · exact fix21_23
  · exact fix21_24
  · exact fix21_25
  · exact fix21_26
  · exact fix21_27
  · exact fix21_28
  · exact fix21_29
  · exact fix21_30
  · exact fix21_31
  · exact fix21_32
  · exact fix21_33

theorem src21_val (c : Fin 34) : (src21).character (rep c) = GoldenInt.toComplex (val21 c) := by
  rw [src21, CharSource.character_kron, msrc_ext2_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm21 perm21_lift words fix21 fix21_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `72` cosets of a subgroup. -/
def perm22 : Fin 4 → Equiv.Perm (Fin 72) :=
  ![permOfCode 7 72 25153039503010211333329139777441270313268843105597045089806992092916045873473161149423392297288620092893928099067258825208482481560209979702722774958466 25153039503010211333329139777441270313268843105597045089806992092916045873473161149423392297288620092893928099067258825208482481560209979702722774958466 (by decide +kernel),
    permOfCode 7 72 28870817666120189571039486493019277280969396958513715838676499654221050073922395960328288641740328794573161896266570434144254003574853366525718746464900 28870817666120189571039486493019277280969396958513715838676499654221050073922395960328288641740328794573161896266570434144254003574853366525718746464900 (by decide +kernel),
    permOfCode 7 72 25977629490646183855368221465055483327361657080682114964324833884720462211824830772214777086433833221398698380506267503974499411031341328260594478923777 25977629490646183855368221465055483327361657080682114964324833884720462211824830772214777086433833221398698380506267503974499411031341328260594478923777 (by decide +kernel),
    permOfCode 7 72 28870716971294856704661710488937238446612139537198080972749319479579477627422914097030805365091852814750490886383484443853068016798751837077542665323140 28870716971294856704661710488937238446612139537198080972749319479579477627422914097030805365091852814750490886383484443853068016798751837077542665323140 (by decide +kernel)]

theorem perm22_lift : CoxeterMatrix.H₄.IsLiftable perm22 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 22. -/
def val22 : Fin 34 → GoldenInt := ![gi 72 0, gi 72 0, gi 8 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 12 0, gi 12 0, gi 12 0, gi 12 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 22. -/
def fix22 : Fin 34 → ℕ := ![72, 72, 8, 2, 2, 2, 2, 0, 0, 0, 12, 12, 12, 12, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]

/-- The source 22: the permutation representation on `72` points. -/
noncomputable def src22 : CharSource CoxeterGroupH4 := permSource cs perm22 perm22_lift

theorem fix22_0 : (List.finRange 72).countP (fun x => decide (((words 0).map perm22).prod x = x)) =
    fix22 0 := by
  decide +kernel

theorem fix22_1 : (List.finRange 72).countP (fun x => decide (((words 1).map perm22).prod x = x)) =
    fix22 1 := by
  decide +kernel

theorem fix22_2 : (List.finRange 72).countP (fun x => decide (((words 2).map perm22).prod x = x)) =
    fix22 2 := by
  decide +kernel

theorem fix22_3 : (List.finRange 72).countP (fun x => decide (((words 3).map perm22).prod x = x)) =
    fix22 3 := by
  decide +kernel

theorem fix22_4 : (List.finRange 72).countP (fun x => decide (((words 4).map perm22).prod x = x)) =
    fix22 4 := by
  decide +kernel

theorem fix22_5 : (List.finRange 72).countP (fun x => decide (((words 5).map perm22).prod x = x)) =
    fix22 5 := by
  decide +kernel

theorem fix22_6 : (List.finRange 72).countP (fun x => decide (((words 6).map perm22).prod x = x)) =
    fix22 6 := by
  decide +kernel

theorem fix22_7 : (List.finRange 72).countP (fun x => decide (((words 7).map perm22).prod x = x)) =
    fix22 7 := by
  decide +kernel

theorem fix22_8 : (List.finRange 72).countP (fun x => decide (((words 8).map perm22).prod x = x)) =
    fix22 8 := by
  decide +kernel

theorem fix22_9 : (List.finRange 72).countP (fun x => decide (((words 9).map perm22).prod x = x)) =
    fix22 9 := by
  decide +kernel

theorem fix22_10 : (List.finRange 72).countP (fun x => decide (((words 10).map perm22).prod x = x)) =
    fix22 10 := by
  decide +kernel

theorem fix22_11 : (List.finRange 72).countP (fun x => decide (((words 11).map perm22).prod x = x)) =
    fix22 11 := by
  decide +kernel

theorem fix22_12 : (List.finRange 72).countP (fun x => decide (((words 12).map perm22).prod x = x)) =
    fix22 12 := by
  decide +kernel

theorem fix22_13 : (List.finRange 72).countP (fun x => decide (((words 13).map perm22).prod x = x)) =
    fix22 13 := by
  decide +kernel

theorem fix22_14 : (List.finRange 72).countP (fun x => decide (((words 14).map perm22).prod x = x)) =
    fix22 14 := by
  decide +kernel

theorem fix22_15 : (List.finRange 72).countP (fun x => decide (((words 15).map perm22).prod x = x)) =
    fix22 15 := by
  decide +kernel

theorem fix22_16 : (List.finRange 72).countP (fun x => decide (((words 16).map perm22).prod x = x)) =
    fix22 16 := by
  decide +kernel

theorem fix22_17 : (List.finRange 72).countP (fun x => decide (((words 17).map perm22).prod x = x)) =
    fix22 17 := by
  decide +kernel

theorem fix22_18 : (List.finRange 72).countP (fun x => decide (((words 18).map perm22).prod x = x)) =
    fix22 18 := by
  decide +kernel

theorem fix22_19 : (List.finRange 72).countP (fun x => decide (((words 19).map perm22).prod x = x)) =
    fix22 19 := by
  decide +kernel

theorem fix22_20 : (List.finRange 72).countP (fun x => decide (((words 20).map perm22).prod x = x)) =
    fix22 20 := by
  decide +kernel

theorem fix22_21 : (List.finRange 72).countP (fun x => decide (((words 21).map perm22).prod x = x)) =
    fix22 21 := by
  decide +kernel

theorem fix22_22 : (List.finRange 72).countP (fun x => decide (((words 22).map perm22).prod x = x)) =
    fix22 22 := by
  decide +kernel

theorem fix22_23 : (List.finRange 72).countP (fun x => decide (((words 23).map perm22).prod x = x)) =
    fix22 23 := by
  decide +kernel

theorem fix22_24 : (List.finRange 72).countP (fun x => decide (((words 24).map perm22).prod x = x)) =
    fix22 24 := by
  decide +kernel

theorem fix22_25 : (List.finRange 72).countP (fun x => decide (((words 25).map perm22).prod x = x)) =
    fix22 25 := by
  decide +kernel

theorem fix22_26 : (List.finRange 72).countP (fun x => decide (((words 26).map perm22).prod x = x)) =
    fix22 26 := by
  decide +kernel

theorem fix22_27 : (List.finRange 72).countP (fun x => decide (((words 27).map perm22).prod x = x)) =
    fix22 27 := by
  decide +kernel

theorem fix22_28 : (List.finRange 72).countP (fun x => decide (((words 28).map perm22).prod x = x)) =
    fix22 28 := by
  decide +kernel

theorem fix22_29 : (List.finRange 72).countP (fun x => decide (((words 29).map perm22).prod x = x)) =
    fix22 29 := by
  decide +kernel

theorem fix22_30 : (List.finRange 72).countP (fun x => decide (((words 30).map perm22).prod x = x)) =
    fix22 30 := by
  decide +kernel

theorem fix22_31 : (List.finRange 72).countP (fun x => decide (((words 31).map perm22).prod x = x)) =
    fix22 31 := by
  decide +kernel

theorem fix22_32 : (List.finRange 72).countP (fun x => decide (((words 32).map perm22).prod x = x)) =
    fix22 32 := by
  decide +kernel

theorem fix22_33 : (List.finRange 72).countP (fun x => decide (((words 33).map perm22).prod x = x)) =
    fix22 33 := by
  decide +kernel

theorem fix22_eq (c : Fin 34) :
    (List.finRange 72).countP (fun x => decide (((words c).map perm22).prod x = x)) = fix22 c := by
  fin_cases c
  · exact fix22_0
  · exact fix22_1
  · exact fix22_2
  · exact fix22_3
  · exact fix22_4
  · exact fix22_5
  · exact fix22_6
  · exact fix22_7
  · exact fix22_8
  · exact fix22_9
  · exact fix22_10
  · exact fix22_11
  · exact fix22_12
  · exact fix22_13
  · exact fix22_14
  · exact fix22_15
  · exact fix22_16
  · exact fix22_17
  · exact fix22_18
  · exact fix22_19
  · exact fix22_20
  · exact fix22_21
  · exact fix22_22
  · exact fix22_23
  · exact fix22_24
  · exact fix22_25
  · exact fix22_26
  · exact fix22_27
  · exact fix22_28
  · exact fix22_29
  · exact fix22_30
  · exact fix22_31
  · exact fix22_32
  · exact fix22_33

theorem src22_val (c : Fin 34) : (src22).character (rep c) = GoldenInt.toComplex (val22 c) := by
  rw [src22, rep, permSource_character_eq cs GoldenInt.toComplex perm22 perm22_lift words fix22 fix22_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `72` cosets of a subgroup. -/
def perm23 : Fin 4 → Equiv.Perm (Fin 72) :=
  ![permOfCode 7 72 25153014724131000891622817643938159065887689449523424774145674858964023097829688326344192190822664600162966369968166832203169253137305466457551322218882 25153014724131000891622817643938159065887689449523424774145674858964023097829688326344192190822664600162966369968166832203169253137305466457551322218882 (by decide +kernel),
    permOfCode 7 72 28870792885728688679176028543156730396620337660078000808673360284006887248765518628189540166687043827894064428355567947421557508430141486213384867250820 28870792885728688679176028543156730396620337660078000808673360284006887248765518628189540166687043827894064428355567947421557508430141486213384867250820 (by decide +kernel),
    permOfCode 7 72 25977629489133708788175114564545848162146547885168294425077397169671010663800834380776047914773978894923681345748704576576628152700338843404618384326657 25977629489133708788175114564545848162146547885168294425077397169671010663800834380776047914773978894923681345748704576576628152700338843404618384326657 (by decide +kernel),
    permOfCode 7 72 28870692192415738565839309079055731168691250035521577484157969397857451320288322707332285162701128482265741812053607044994099843506872824770302557946500 28870692192415738565839309079055731168691250035521577484157969397857451320288322707332285162701128482265741812053607044994099843506872824770302557946500 (by decide +kernel)]

theorem perm23_lift : CoxeterMatrix.H₄.IsLiftable perm23 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 23. -/
def val23 : Fin 34 → GoldenInt := ![gi 72 0, gi 72 0, gi 8 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 24 0, gi 12 0, gi 12 0, gi 12 0, gi 12 0, gi 0 0, gi 0 0, gi 4 0, gi 4 0, gi 0 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 23. -/
def fix23 : Fin 34 → ℕ := ![72, 72, 8, 2, 2, 2, 2, 0, 0, 24, 12, 12, 12, 12, 0, 0, 4, 4, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The source 23: the permutation representation on `72` points. -/
noncomputable def src23 : CharSource CoxeterGroupH4 := permSource cs perm23 perm23_lift

theorem fix23_0 : (List.finRange 72).countP (fun x => decide (((words 0).map perm23).prod x = x)) =
    fix23 0 := by
  decide +kernel

theorem fix23_1 : (List.finRange 72).countP (fun x => decide (((words 1).map perm23).prod x = x)) =
    fix23 1 := by
  decide +kernel

theorem fix23_2 : (List.finRange 72).countP (fun x => decide (((words 2).map perm23).prod x = x)) =
    fix23 2 := by
  decide +kernel

theorem fix23_3 : (List.finRange 72).countP (fun x => decide (((words 3).map perm23).prod x = x)) =
    fix23 3 := by
  decide +kernel

theorem fix23_4 : (List.finRange 72).countP (fun x => decide (((words 4).map perm23).prod x = x)) =
    fix23 4 := by
  decide +kernel

theorem fix23_5 : (List.finRange 72).countP (fun x => decide (((words 5).map perm23).prod x = x)) =
    fix23 5 := by
  decide +kernel

theorem fix23_6 : (List.finRange 72).countP (fun x => decide (((words 6).map perm23).prod x = x)) =
    fix23 6 := by
  decide +kernel

theorem fix23_7 : (List.finRange 72).countP (fun x => decide (((words 7).map perm23).prod x = x)) =
    fix23 7 := by
  decide +kernel

theorem fix23_8 : (List.finRange 72).countP (fun x => decide (((words 8).map perm23).prod x = x)) =
    fix23 8 := by
  decide +kernel

theorem fix23_9 : (List.finRange 72).countP (fun x => decide (((words 9).map perm23).prod x = x)) =
    fix23 9 := by
  decide +kernel

theorem fix23_10 : (List.finRange 72).countP (fun x => decide (((words 10).map perm23).prod x = x)) =
    fix23 10 := by
  decide +kernel

theorem fix23_11 : (List.finRange 72).countP (fun x => decide (((words 11).map perm23).prod x = x)) =
    fix23 11 := by
  decide +kernel

theorem fix23_12 : (List.finRange 72).countP (fun x => decide (((words 12).map perm23).prod x = x)) =
    fix23 12 := by
  decide +kernel

theorem fix23_13 : (List.finRange 72).countP (fun x => decide (((words 13).map perm23).prod x = x)) =
    fix23 13 := by
  decide +kernel

theorem fix23_14 : (List.finRange 72).countP (fun x => decide (((words 14).map perm23).prod x = x)) =
    fix23 14 := by
  decide +kernel

theorem fix23_15 : (List.finRange 72).countP (fun x => decide (((words 15).map perm23).prod x = x)) =
    fix23 15 := by
  decide +kernel

theorem fix23_16 : (List.finRange 72).countP (fun x => decide (((words 16).map perm23).prod x = x)) =
    fix23 16 := by
  decide +kernel

theorem fix23_17 : (List.finRange 72).countP (fun x => decide (((words 17).map perm23).prod x = x)) =
    fix23 17 := by
  decide +kernel

theorem fix23_18 : (List.finRange 72).countP (fun x => decide (((words 18).map perm23).prod x = x)) =
    fix23 18 := by
  decide +kernel

theorem fix23_19 : (List.finRange 72).countP (fun x => decide (((words 19).map perm23).prod x = x)) =
    fix23 19 := by
  decide +kernel

theorem fix23_20 : (List.finRange 72).countP (fun x => decide (((words 20).map perm23).prod x = x)) =
    fix23 20 := by
  decide +kernel

theorem fix23_21 : (List.finRange 72).countP (fun x => decide (((words 21).map perm23).prod x = x)) =
    fix23 21 := by
  decide +kernel

theorem fix23_22 : (List.finRange 72).countP (fun x => decide (((words 22).map perm23).prod x = x)) =
    fix23 22 := by
  decide +kernel

theorem fix23_23 : (List.finRange 72).countP (fun x => decide (((words 23).map perm23).prod x = x)) =
    fix23 23 := by
  decide +kernel

theorem fix23_24 : (List.finRange 72).countP (fun x => decide (((words 24).map perm23).prod x = x)) =
    fix23 24 := by
  decide +kernel

theorem fix23_25 : (List.finRange 72).countP (fun x => decide (((words 25).map perm23).prod x = x)) =
    fix23 25 := by
  decide +kernel

theorem fix23_26 : (List.finRange 72).countP (fun x => decide (((words 26).map perm23).prod x = x)) =
    fix23 26 := by
  decide +kernel

theorem fix23_27 : (List.finRange 72).countP (fun x => decide (((words 27).map perm23).prod x = x)) =
    fix23 27 := by
  decide +kernel

theorem fix23_28 : (List.finRange 72).countP (fun x => decide (((words 28).map perm23).prod x = x)) =
    fix23 28 := by
  decide +kernel

theorem fix23_29 : (List.finRange 72).countP (fun x => decide (((words 29).map perm23).prod x = x)) =
    fix23 29 := by
  decide +kernel

theorem fix23_30 : (List.finRange 72).countP (fun x => decide (((words 30).map perm23).prod x = x)) =
    fix23 30 := by
  decide +kernel

theorem fix23_31 : (List.finRange 72).countP (fun x => decide (((words 31).map perm23).prod x = x)) =
    fix23 31 := by
  decide +kernel

theorem fix23_32 : (List.finRange 72).countP (fun x => decide (((words 32).map perm23).prod x = x)) =
    fix23 32 := by
  decide +kernel

theorem fix23_33 : (List.finRange 72).countP (fun x => decide (((words 33).map perm23).prod x = x)) =
    fix23 33 := by
  decide +kernel

theorem fix23_eq (c : Fin 34) :
    (List.finRange 72).countP (fun x => decide (((words c).map perm23).prod x = x)) = fix23 c := by
  fin_cases c
  · exact fix23_0
  · exact fix23_1
  · exact fix23_2
  · exact fix23_3
  · exact fix23_4
  · exact fix23_5
  · exact fix23_6
  · exact fix23_7
  · exact fix23_8
  · exact fix23_9
  · exact fix23_10
  · exact fix23_11
  · exact fix23_12
  · exact fix23_13
  · exact fix23_14
  · exact fix23_15
  · exact fix23_16
  · exact fix23_17
  · exact fix23_18
  · exact fix23_19
  · exact fix23_20
  · exact fix23_21
  · exact fix23_22
  · exact fix23_23
  · exact fix23_24
  · exact fix23_25
  · exact fix23_26
  · exact fix23_27
  · exact fix23_28
  · exact fix23_29
  · exact fix23_30
  · exact fix23_31
  · exact fix23_32
  · exact fix23_33

theorem src23_val (c : Fin 34) : (src23).character (rep c) = GoldenInt.toComplex (val23 c) := by
  rw [src23, rep, permSource_character_eq cs GoldenInt.toComplex perm23 perm23_lift words fix23 fix23_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm24 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188025417390201 188025417390201 (by decide +kernel),
    permOfCode 4 12 166806388106241 166806388106241 (by decide +kernel),
    permOfCode 4 12 188606315892786 188606315892786 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel)]

theorem perm24_lift : CoxeterMatrix.H₄.IsLiftable perm24 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `12` points of the source 24. -/
def fix24 : Fin 34 → ℕ := ![12, 12, 4, 2, 2, 2, 2, 0, 0, 8, 7, 7, 7, 7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 24. -/
def val24 : Fin 34 → GoldenInt := ![gi 72 0, gi 72 0, gi (-8) (0), gi (4) (-4), gi (4) (-4), gi 0 4, gi 0 4, gi 0 0, gi 0 0, gi 16 0, gi (28) (-7), gi (28) (-7), gi 21 7, gi 21 7, gi 18 0, gi 18 0, gi (0) (-3), gi (-3) (3), gi (-2) (0), gi 2 0, gi 2 0, gi (1) (-1), gi (1) (-1), gi 0 1, gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 24: the product of the matrices `ext2c` and the permutations on `12` points. -/
noncomputable def src24 : CharSource CoxeterGroupH4 := (msrc_ext2c).kron (permSource cs perm24 perm24_lift)

theorem fix24_0 : (List.finRange 12).countP (fun x => decide (((words 0).map perm24).prod x = x)) =
    fix24 0 := by
  decide +kernel

theorem fix24_1 : (List.finRange 12).countP (fun x => decide (((words 1).map perm24).prod x = x)) =
    fix24 1 := by
  decide +kernel

theorem fix24_2 : (List.finRange 12).countP (fun x => decide (((words 2).map perm24).prod x = x)) =
    fix24 2 := by
  decide +kernel

theorem fix24_3 : (List.finRange 12).countP (fun x => decide (((words 3).map perm24).prod x = x)) =
    fix24 3 := by
  decide +kernel

theorem fix24_4 : (List.finRange 12).countP (fun x => decide (((words 4).map perm24).prod x = x)) =
    fix24 4 := by
  decide +kernel

theorem fix24_5 : (List.finRange 12).countP (fun x => decide (((words 5).map perm24).prod x = x)) =
    fix24 5 := by
  decide +kernel

theorem fix24_6 : (List.finRange 12).countP (fun x => decide (((words 6).map perm24).prod x = x)) =
    fix24 6 := by
  decide +kernel

theorem fix24_7 : (List.finRange 12).countP (fun x => decide (((words 7).map perm24).prod x = x)) =
    fix24 7 := by
  decide +kernel

theorem fix24_8 : (List.finRange 12).countP (fun x => decide (((words 8).map perm24).prod x = x)) =
    fix24 8 := by
  decide +kernel

theorem fix24_9 : (List.finRange 12).countP (fun x => decide (((words 9).map perm24).prod x = x)) =
    fix24 9 := by
  decide +kernel

theorem fix24_10 : (List.finRange 12).countP (fun x => decide (((words 10).map perm24).prod x = x)) =
    fix24 10 := by
  decide +kernel

theorem fix24_11 : (List.finRange 12).countP (fun x => decide (((words 11).map perm24).prod x = x)) =
    fix24 11 := by
  decide +kernel

theorem fix24_12 : (List.finRange 12).countP (fun x => decide (((words 12).map perm24).prod x = x)) =
    fix24 12 := by
  decide +kernel

theorem fix24_13 : (List.finRange 12).countP (fun x => decide (((words 13).map perm24).prod x = x)) =
    fix24 13 := by
  decide +kernel

theorem fix24_14 : (List.finRange 12).countP (fun x => decide (((words 14).map perm24).prod x = x)) =
    fix24 14 := by
  decide +kernel

theorem fix24_15 : (List.finRange 12).countP (fun x => decide (((words 15).map perm24).prod x = x)) =
    fix24 15 := by
  decide +kernel

theorem fix24_16 : (List.finRange 12).countP (fun x => decide (((words 16).map perm24).prod x = x)) =
    fix24 16 := by
  decide +kernel

theorem fix24_17 : (List.finRange 12).countP (fun x => decide (((words 17).map perm24).prod x = x)) =
    fix24 17 := by
  decide +kernel

theorem fix24_18 : (List.finRange 12).countP (fun x => decide (((words 18).map perm24).prod x = x)) =
    fix24 18 := by
  decide +kernel

theorem fix24_19 : (List.finRange 12).countP (fun x => decide (((words 19).map perm24).prod x = x)) =
    fix24 19 := by
  decide +kernel

theorem fix24_20 : (List.finRange 12).countP (fun x => decide (((words 20).map perm24).prod x = x)) =
    fix24 20 := by
  decide +kernel

theorem fix24_21 : (List.finRange 12).countP (fun x => decide (((words 21).map perm24).prod x = x)) =
    fix24 21 := by
  decide +kernel

theorem fix24_22 : (List.finRange 12).countP (fun x => decide (((words 22).map perm24).prod x = x)) =
    fix24 22 := by
  decide +kernel

theorem fix24_23 : (List.finRange 12).countP (fun x => decide (((words 23).map perm24).prod x = x)) =
    fix24 23 := by
  decide +kernel

theorem fix24_24 : (List.finRange 12).countP (fun x => decide (((words 24).map perm24).prod x = x)) =
    fix24 24 := by
  decide +kernel

theorem fix24_25 : (List.finRange 12).countP (fun x => decide (((words 25).map perm24).prod x = x)) =
    fix24 25 := by
  decide +kernel

theorem fix24_26 : (List.finRange 12).countP (fun x => decide (((words 26).map perm24).prod x = x)) =
    fix24 26 := by
  decide +kernel

theorem fix24_27 : (List.finRange 12).countP (fun x => decide (((words 27).map perm24).prod x = x)) =
    fix24 27 := by
  decide +kernel

theorem fix24_28 : (List.finRange 12).countP (fun x => decide (((words 28).map perm24).prod x = x)) =
    fix24 28 := by
  decide +kernel

theorem fix24_29 : (List.finRange 12).countP (fun x => decide (((words 29).map perm24).prod x = x)) =
    fix24 29 := by
  decide +kernel

theorem fix24_30 : (List.finRange 12).countP (fun x => decide (((words 30).map perm24).prod x = x)) =
    fix24 30 := by
  decide +kernel

theorem fix24_31 : (List.finRange 12).countP (fun x => decide (((words 31).map perm24).prod x = x)) =
    fix24 31 := by
  decide +kernel

theorem fix24_32 : (List.finRange 12).countP (fun x => decide (((words 32).map perm24).prod x = x)) =
    fix24 32 := by
  decide +kernel

theorem fix24_33 : (List.finRange 12).countP (fun x => decide (((words 33).map perm24).prod x = x)) =
    fix24 33 := by
  decide +kernel

theorem fix24_eq (c : Fin 34) :
    (List.finRange 12).countP (fun x => decide (((words c).map perm24).prod x = x)) = fix24 c := by
  fin_cases c
  · exact fix24_0
  · exact fix24_1
  · exact fix24_2
  · exact fix24_3
  · exact fix24_4
  · exact fix24_5
  · exact fix24_6
  · exact fix24_7
  · exact fix24_8
  · exact fix24_9
  · exact fix24_10
  · exact fix24_11
  · exact fix24_12
  · exact fix24_13
  · exact fix24_14
  · exact fix24_15
  · exact fix24_16
  · exact fix24_17
  · exact fix24_18
  · exact fix24_19
  · exact fix24_20
  · exact fix24_21
  · exact fix24_22
  · exact fix24_23
  · exact fix24_24
  · exact fix24_25
  · exact fix24_26
  · exact fix24_27
  · exact fix24_28
  · exact fix24_29
  · exact fix24_30
  · exact fix24_31
  · exact fix24_32
  · exact fix24_33

theorem src24_val (c : Fin 34) : (src24).character (rep c) = GoldenInt.toComplex (val24 c) := by
  rw [src24, CharSource.character_kron, msrc_ext2c_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm24 perm24_lift words fix24 fix24_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm25 : Fin 4 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 188025417390201 188025417390201 (by decide +kernel),
    permOfCode 4 12 166806388106241 166806388106241 (by decide +kernel),
    permOfCode 4 12 188606315892786 188606315892786 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel)]

theorem perm25_lift : CoxeterMatrix.H₄.IsLiftable perm25 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `12` points of the source 25. -/
def fix25 : Fin 34 → ℕ := ![12, 12, 4, 2, 2, 2, 2, 0, 0, 8, 7, 7, 7, 7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 25. -/
def val25 : Fin 34 → GoldenInt := ![gi 72 0, gi 72 0, gi (-8) (0), gi 0 4, gi 0 4, gi (4) (-4), gi (4) (-4), gi 0 0, gi 0 0, gi 16 0, gi 21 7, gi 21 7, gi (28) (-7), gi (28) (-7), gi 18 0, gi 18 0, gi (-3) (3), gi (0) (-3), gi (-2) (0), gi 2 0, gi 2 0, gi 0 1, gi 0 1, gi (1) (-1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 25: the product of the matrices `ext2` and the permutations on `12` points. -/
noncomputable def src25 : CharSource CoxeterGroupH4 := (msrc_ext2).kron (permSource cs perm25 perm25_lift)

theorem fix25_0 : (List.finRange 12).countP (fun x => decide (((words 0).map perm25).prod x = x)) =
    fix25 0 := by
  decide +kernel

theorem fix25_1 : (List.finRange 12).countP (fun x => decide (((words 1).map perm25).prod x = x)) =
    fix25 1 := by
  decide +kernel

theorem fix25_2 : (List.finRange 12).countP (fun x => decide (((words 2).map perm25).prod x = x)) =
    fix25 2 := by
  decide +kernel

theorem fix25_3 : (List.finRange 12).countP (fun x => decide (((words 3).map perm25).prod x = x)) =
    fix25 3 := by
  decide +kernel

theorem fix25_4 : (List.finRange 12).countP (fun x => decide (((words 4).map perm25).prod x = x)) =
    fix25 4 := by
  decide +kernel

theorem fix25_5 : (List.finRange 12).countP (fun x => decide (((words 5).map perm25).prod x = x)) =
    fix25 5 := by
  decide +kernel

theorem fix25_6 : (List.finRange 12).countP (fun x => decide (((words 6).map perm25).prod x = x)) =
    fix25 6 := by
  decide +kernel

theorem fix25_7 : (List.finRange 12).countP (fun x => decide (((words 7).map perm25).prod x = x)) =
    fix25 7 := by
  decide +kernel

theorem fix25_8 : (List.finRange 12).countP (fun x => decide (((words 8).map perm25).prod x = x)) =
    fix25 8 := by
  decide +kernel

theorem fix25_9 : (List.finRange 12).countP (fun x => decide (((words 9).map perm25).prod x = x)) =
    fix25 9 := by
  decide +kernel

theorem fix25_10 : (List.finRange 12).countP (fun x => decide (((words 10).map perm25).prod x = x)) =
    fix25 10 := by
  decide +kernel

theorem fix25_11 : (List.finRange 12).countP (fun x => decide (((words 11).map perm25).prod x = x)) =
    fix25 11 := by
  decide +kernel

theorem fix25_12 : (List.finRange 12).countP (fun x => decide (((words 12).map perm25).prod x = x)) =
    fix25 12 := by
  decide +kernel

theorem fix25_13 : (List.finRange 12).countP (fun x => decide (((words 13).map perm25).prod x = x)) =
    fix25 13 := by
  decide +kernel

theorem fix25_14 : (List.finRange 12).countP (fun x => decide (((words 14).map perm25).prod x = x)) =
    fix25 14 := by
  decide +kernel

theorem fix25_15 : (List.finRange 12).countP (fun x => decide (((words 15).map perm25).prod x = x)) =
    fix25 15 := by
  decide +kernel

theorem fix25_16 : (List.finRange 12).countP (fun x => decide (((words 16).map perm25).prod x = x)) =
    fix25 16 := by
  decide +kernel

theorem fix25_17 : (List.finRange 12).countP (fun x => decide (((words 17).map perm25).prod x = x)) =
    fix25 17 := by
  decide +kernel

theorem fix25_18 : (List.finRange 12).countP (fun x => decide (((words 18).map perm25).prod x = x)) =
    fix25 18 := by
  decide +kernel

theorem fix25_19 : (List.finRange 12).countP (fun x => decide (((words 19).map perm25).prod x = x)) =
    fix25 19 := by
  decide +kernel

theorem fix25_20 : (List.finRange 12).countP (fun x => decide (((words 20).map perm25).prod x = x)) =
    fix25 20 := by
  decide +kernel

theorem fix25_21 : (List.finRange 12).countP (fun x => decide (((words 21).map perm25).prod x = x)) =
    fix25 21 := by
  decide +kernel

theorem fix25_22 : (List.finRange 12).countP (fun x => decide (((words 22).map perm25).prod x = x)) =
    fix25 22 := by
  decide +kernel

theorem fix25_23 : (List.finRange 12).countP (fun x => decide (((words 23).map perm25).prod x = x)) =
    fix25 23 := by
  decide +kernel

theorem fix25_24 : (List.finRange 12).countP (fun x => decide (((words 24).map perm25).prod x = x)) =
    fix25 24 := by
  decide +kernel

theorem fix25_25 : (List.finRange 12).countP (fun x => decide (((words 25).map perm25).prod x = x)) =
    fix25 25 := by
  decide +kernel

theorem fix25_26 : (List.finRange 12).countP (fun x => decide (((words 26).map perm25).prod x = x)) =
    fix25 26 := by
  decide +kernel

theorem fix25_27 : (List.finRange 12).countP (fun x => decide (((words 27).map perm25).prod x = x)) =
    fix25 27 := by
  decide +kernel

theorem fix25_28 : (List.finRange 12).countP (fun x => decide (((words 28).map perm25).prod x = x)) =
    fix25 28 := by
  decide +kernel

theorem fix25_29 : (List.finRange 12).countP (fun x => decide (((words 29).map perm25).prod x = x)) =
    fix25 29 := by
  decide +kernel

theorem fix25_30 : (List.finRange 12).countP (fun x => decide (((words 30).map perm25).prod x = x)) =
    fix25 30 := by
  decide +kernel

theorem fix25_31 : (List.finRange 12).countP (fun x => decide (((words 31).map perm25).prod x = x)) =
    fix25 31 := by
  decide +kernel

theorem fix25_32 : (List.finRange 12).countP (fun x => decide (((words 32).map perm25).prod x = x)) =
    fix25 32 := by
  decide +kernel

theorem fix25_33 : (List.finRange 12).countP (fun x => decide (((words 33).map perm25).prod x = x)) =
    fix25 33 := by
  decide +kernel

theorem fix25_eq (c : Fin 34) :
    (List.finRange 12).countP (fun x => decide (((words c).map perm25).prod x = x)) = fix25 c := by
  fin_cases c
  · exact fix25_0
  · exact fix25_1
  · exact fix25_2
  · exact fix25_3
  · exact fix25_4
  · exact fix25_5
  · exact fix25_6
  · exact fix25_7
  · exact fix25_8
  · exact fix25_9
  · exact fix25_10
  · exact fix25_11
  · exact fix25_12
  · exact fix25_13
  · exact fix25_14
  · exact fix25_15
  · exact fix25_16
  · exact fix25_17
  · exact fix25_18
  · exact fix25_19
  · exact fix25_20
  · exact fix25_21
  · exact fix25_22
  · exact fix25_23
  · exact fix25_24
  · exact fix25_25
  · exact fix25_26
  · exact fix25_27
  · exact fix25_28
  · exact fix25_29
  · exact fix25_30
  · exact fix25_31
  · exact fix25_32
  · exact fix25_33

theorem src25_val (c : Fin 34) : (src25).character (rep c) = GoldenInt.toComplex (val25 c) := by
  rw [src25, CharSource.character_kron, msrc_ext2_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm25 perm25_lift words fix25 fix25_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `25` cosets of a subgroup. -/
def perm26 : Fin 4 → Equiv.Perm (Fin 25) :=
  ![permOfCode 5 25 32886282288404826196836818469157806081 32886282288404826196836818469157806081 (by decide +kernel),
    permOfCode 5 25 32878174646481746245513085148512485538 32878174646481746245513085148512485538 (by decide +kernel),
    permOfCode 5 25 32845803643294321786842408605742794947 32845803643294321786842408605742794947 (by decide +kernel),
    permOfCode 5 25 31589503849358624637097975503925880036 31589503849358624637097975503925880036 (by decide +kernel)]

theorem perm26_lift : CoxeterMatrix.H₄.IsLiftable perm26 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `25` points of the source 26. -/
def fix26 : Fin 34 → ℕ := ![25, 25, 1, 0, 0, 0, 0, 4, 4, 5, 0, 0, 0, 0, 10, 10, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 1, 2, 2]

/-- The values of the source 26. -/
def val26 : Fin 34 → GoldenInt := ![gi 100 0, gi (-100) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi (-4) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-20) (0), gi 20 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 10 0, gi (-10) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi (-2) (0)]

/-- The source 26: the product of the matrices `reflc` and the permutations on `25` points. -/
noncomputable def src26 : CharSource CoxeterGroupH4 := (msrc_reflc).kron (permSource cs perm26 perm26_lift)

theorem fix26_0 : (List.finRange 25).countP (fun x => decide (((words 0).map perm26).prod x = x)) =
    fix26 0 := by
  decide +kernel

theorem fix26_1 : (List.finRange 25).countP (fun x => decide (((words 1).map perm26).prod x = x)) =
    fix26 1 := by
  decide +kernel

theorem fix26_2 : (List.finRange 25).countP (fun x => decide (((words 2).map perm26).prod x = x)) =
    fix26 2 := by
  decide +kernel

theorem fix26_3 : (List.finRange 25).countP (fun x => decide (((words 3).map perm26).prod x = x)) =
    fix26 3 := by
  decide +kernel

theorem fix26_4 : (List.finRange 25).countP (fun x => decide (((words 4).map perm26).prod x = x)) =
    fix26 4 := by
  decide +kernel

theorem fix26_5 : (List.finRange 25).countP (fun x => decide (((words 5).map perm26).prod x = x)) =
    fix26 5 := by
  decide +kernel

theorem fix26_6 : (List.finRange 25).countP (fun x => decide (((words 6).map perm26).prod x = x)) =
    fix26 6 := by
  decide +kernel

theorem fix26_7 : (List.finRange 25).countP (fun x => decide (((words 7).map perm26).prod x = x)) =
    fix26 7 := by
  decide +kernel

theorem fix26_8 : (List.finRange 25).countP (fun x => decide (((words 8).map perm26).prod x = x)) =
    fix26 8 := by
  decide +kernel

theorem fix26_9 : (List.finRange 25).countP (fun x => decide (((words 9).map perm26).prod x = x)) =
    fix26 9 := by
  decide +kernel

theorem fix26_10 : (List.finRange 25).countP (fun x => decide (((words 10).map perm26).prod x = x)) =
    fix26 10 := by
  decide +kernel

theorem fix26_11 : (List.finRange 25).countP (fun x => decide (((words 11).map perm26).prod x = x)) =
    fix26 11 := by
  decide +kernel

theorem fix26_12 : (List.finRange 25).countP (fun x => decide (((words 12).map perm26).prod x = x)) =
    fix26 12 := by
  decide +kernel

theorem fix26_13 : (List.finRange 25).countP (fun x => decide (((words 13).map perm26).prod x = x)) =
    fix26 13 := by
  decide +kernel

theorem fix26_14 : (List.finRange 25).countP (fun x => decide (((words 14).map perm26).prod x = x)) =
    fix26 14 := by
  decide +kernel

theorem fix26_15 : (List.finRange 25).countP (fun x => decide (((words 15).map perm26).prod x = x)) =
    fix26 15 := by
  decide +kernel

theorem fix26_16 : (List.finRange 25).countP (fun x => decide (((words 16).map perm26).prod x = x)) =
    fix26 16 := by
  decide +kernel

theorem fix26_17 : (List.finRange 25).countP (fun x => decide (((words 17).map perm26).prod x = x)) =
    fix26 17 := by
  decide +kernel

theorem fix26_18 : (List.finRange 25).countP (fun x => decide (((words 18).map perm26).prod x = x)) =
    fix26 18 := by
  decide +kernel

theorem fix26_19 : (List.finRange 25).countP (fun x => decide (((words 19).map perm26).prod x = x)) =
    fix26 19 := by
  decide +kernel

theorem fix26_20 : (List.finRange 25).countP (fun x => decide (((words 20).map perm26).prod x = x)) =
    fix26 20 := by
  decide +kernel

theorem fix26_21 : (List.finRange 25).countP (fun x => decide (((words 21).map perm26).prod x = x)) =
    fix26 21 := by
  decide +kernel

theorem fix26_22 : (List.finRange 25).countP (fun x => decide (((words 22).map perm26).prod x = x)) =
    fix26 22 := by
  decide +kernel

theorem fix26_23 : (List.finRange 25).countP (fun x => decide (((words 23).map perm26).prod x = x)) =
    fix26 23 := by
  decide +kernel

theorem fix26_24 : (List.finRange 25).countP (fun x => decide (((words 24).map perm26).prod x = x)) =
    fix26 24 := by
  decide +kernel

theorem fix26_25 : (List.finRange 25).countP (fun x => decide (((words 25).map perm26).prod x = x)) =
    fix26 25 := by
  decide +kernel

theorem fix26_26 : (List.finRange 25).countP (fun x => decide (((words 26).map perm26).prod x = x)) =
    fix26 26 := by
  decide +kernel

theorem fix26_27 : (List.finRange 25).countP (fun x => decide (((words 27).map perm26).prod x = x)) =
    fix26 27 := by
  decide +kernel

theorem fix26_28 : (List.finRange 25).countP (fun x => decide (((words 28).map perm26).prod x = x)) =
    fix26 28 := by
  decide +kernel

theorem fix26_29 : (List.finRange 25).countP (fun x => decide (((words 29).map perm26).prod x = x)) =
    fix26 29 := by
  decide +kernel

theorem fix26_30 : (List.finRange 25).countP (fun x => decide (((words 30).map perm26).prod x = x)) =
    fix26 30 := by
  decide +kernel

theorem fix26_31 : (List.finRange 25).countP (fun x => decide (((words 31).map perm26).prod x = x)) =
    fix26 31 := by
  decide +kernel

theorem fix26_32 : (List.finRange 25).countP (fun x => decide (((words 32).map perm26).prod x = x)) =
    fix26 32 := by
  decide +kernel

theorem fix26_33 : (List.finRange 25).countP (fun x => decide (((words 33).map perm26).prod x = x)) =
    fix26 33 := by
  decide +kernel

theorem fix26_eq (c : Fin 34) :
    (List.finRange 25).countP (fun x => decide (((words c).map perm26).prod x = x)) = fix26 c := by
  fin_cases c
  · exact fix26_0
  · exact fix26_1
  · exact fix26_2
  · exact fix26_3
  · exact fix26_4
  · exact fix26_5
  · exact fix26_6
  · exact fix26_7
  · exact fix26_8
  · exact fix26_9
  · exact fix26_10
  · exact fix26_11
  · exact fix26_12
  · exact fix26_13
  · exact fix26_14
  · exact fix26_15
  · exact fix26_16
  · exact fix26_17
  · exact fix26_18
  · exact fix26_19
  · exact fix26_20
  · exact fix26_21
  · exact fix26_22
  · exact fix26_23
  · exact fix26_24
  · exact fix26_25
  · exact fix26_26
  · exact fix26_27
  · exact fix26_28
  · exact fix26_29
  · exact fix26_30
  · exact fix26_31
  · exact fix26_32
  · exact fix26_33

theorem src26_val (c : Fin 34) : (src26).character (rep c) = GoldenInt.toComplex (val26 c) := by
  rw [src26, CharSource.character_kron, msrc_reflc_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm26 perm26_lift words fix26 fix26_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `120` cosets of a subgroup. -/
def perm27 : Fin 4 → Equiv.Perm (Fin 120) :=
  ![permOfCode 7 120 6812444006991251419255819752104896850966110552731792831317164155215046791412280173503601139814850255052989180644282949941045230170952245839187709374243042285438826613270895291966505035570876573811195015216492786645187074003176172036850053597312088834049 6812444006991251419255819752104896850966110552731792831317164155215046791412280173503601139814850255052989180644282949941045230170952245839187709374243042285438826613270895291966505035570876573811195015216492786645187074003176172036850053597312088834049 (by decide +kernel),
    permOfCode 7 120 6868830345037405554327741226548156268084431624647013805948987161810071969543722261305407702817229767322247947180185724608965337453426232175659508822304045759339342334725803428935173429453496264153401192545544947869545280553536386605150442660006740361346 6868830345037405554327741226548156268084431624647013805948987161810071969543722261305407702817229767322247947180185724608965337453426232175659508822304045759339342334725803428935173429453496264153401192545544947869545280553536386605150442660006740361346 (by decide +kernel),
    permOfCode 7 120 6869270863095041219130516953869061814629882407946028508504201975460176812642166538266073470689785832629611431764233445751523834417395328642619644343806607325931894172562518518679848543704587332445030730062561995795537179035366550168051103819992691458176 6869270863095041219130516953869061814629882407946028508504201975460176812642166538266073470689785832629611431764233445751523834417395328642619644343806607325931894172562518518679848543704587332445030730062561995795537179035366550168051103819992691458176 (by decide +kernel),
    permOfCode 7 120 6869274304850702475364441324027427857699149933377399284400242354327430320021485164858181368006957782721238088660207063472095812947158992902535227562344134730264436708703077973136737274194262055232058439382327866807676025647257801222389084790248953709059 6869274304850702475364441324027427857699149933377399284400242354327430320021485164858181368006957782721238088660207063472095812947158992902535227562344134730264436708703077973136737274194262055232058439382327866807676025647257801222389084790248953709059 (by decide +kernel)]

theorem perm27_lift : CoxeterMatrix.H₄.IsLiftable perm27 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 27. -/
def val27 : Fin 34 → GoldenInt := ![gi 120 0, gi 0 0, gi 4 0, gi 0 0, gi 10 0, gi 10 0, gi 0 0, gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 30 0, gi 2 0, gi 2 0, gi 0 0, gi 2 0, gi 0 0, gi 0 0, gi 2 0, gi 0 0]

/-- The fixed points of the class representatives in the source 27. -/
def fix27 : Fin 34 → ℕ := ![120, 0, 4, 0, 10, 10, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 2, 2, 0, 2, 0, 0, 2, 0]

/-- The source 27: the permutation representation on `120` points. -/
noncomputable def src27 : CharSource CoxeterGroupH4 := permSource cs perm27 perm27_lift

theorem fix27_0 : (List.finRange 120).countP (fun x => decide (((words 0).map perm27).prod x = x)) =
    fix27 0 := by
  decide +kernel

theorem fix27_1 : (List.finRange 120).countP (fun x => decide (((words 1).map perm27).prod x = x)) =
    fix27 1 := by
  decide +kernel

theorem fix27_2 : (List.finRange 120).countP (fun x => decide (((words 2).map perm27).prod x = x)) =
    fix27 2 := by
  decide +kernel

theorem fix27_3 : (List.finRange 120).countP (fun x => decide (((words 3).map perm27).prod x = x)) =
    fix27 3 := by
  decide +kernel

theorem fix27_4 : (List.finRange 120).countP (fun x => decide (((words 4).map perm27).prod x = x)) =
    fix27 4 := by
  decide +kernel

theorem fix27_5 : (List.finRange 120).countP (fun x => decide (((words 5).map perm27).prod x = x)) =
    fix27 5 := by
  decide +kernel

theorem fix27_6 : (List.finRange 120).countP (fun x => decide (((words 6).map perm27).prod x = x)) =
    fix27 6 := by
  decide +kernel

theorem fix27_7 : (List.finRange 120).countP (fun x => decide (((words 7).map perm27).prod x = x)) =
    fix27 7 := by
  decide +kernel

theorem fix27_8 : (List.finRange 120).countP (fun x => decide (((words 8).map perm27).prod x = x)) =
    fix27 8 := by
  decide +kernel

theorem fix27_9 : (List.finRange 120).countP (fun x => decide (((words 9).map perm27).prod x = x)) =
    fix27 9 := by
  decide +kernel

theorem fix27_10 : (List.finRange 120).countP (fun x => decide (((words 10).map perm27).prod x = x)) =
    fix27 10 := by
  decide +kernel

theorem fix27_11 : (List.finRange 120).countP (fun x => decide (((words 11).map perm27).prod x = x)) =
    fix27 11 := by
  decide +kernel

theorem fix27_12 : (List.finRange 120).countP (fun x => decide (((words 12).map perm27).prod x = x)) =
    fix27 12 := by
  decide +kernel

theorem fix27_13 : (List.finRange 120).countP (fun x => decide (((words 13).map perm27).prod x = x)) =
    fix27 13 := by
  decide +kernel

theorem fix27_14 : (List.finRange 120).countP (fun x => decide (((words 14).map perm27).prod x = x)) =
    fix27 14 := by
  decide +kernel

theorem fix27_15 : (List.finRange 120).countP (fun x => decide (((words 15).map perm27).prod x = x)) =
    fix27 15 := by
  decide +kernel

theorem fix27_16 : (List.finRange 120).countP (fun x => decide (((words 16).map perm27).prod x = x)) =
    fix27 16 := by
  decide +kernel

theorem fix27_17 : (List.finRange 120).countP (fun x => decide (((words 17).map perm27).prod x = x)) =
    fix27 17 := by
  decide +kernel

theorem fix27_18 : (List.finRange 120).countP (fun x => decide (((words 18).map perm27).prod x = x)) =
    fix27 18 := by
  decide +kernel

theorem fix27_19 : (List.finRange 120).countP (fun x => decide (((words 19).map perm27).prod x = x)) =
    fix27 19 := by
  decide +kernel

theorem fix27_20 : (List.finRange 120).countP (fun x => decide (((words 20).map perm27).prod x = x)) =
    fix27 20 := by
  decide +kernel

theorem fix27_21 : (List.finRange 120).countP (fun x => decide (((words 21).map perm27).prod x = x)) =
    fix27 21 := by
  decide +kernel

theorem fix27_22 : (List.finRange 120).countP (fun x => decide (((words 22).map perm27).prod x = x)) =
    fix27 22 := by
  decide +kernel

theorem fix27_23 : (List.finRange 120).countP (fun x => decide (((words 23).map perm27).prod x = x)) =
    fix27 23 := by
  decide +kernel

theorem fix27_24 : (List.finRange 120).countP (fun x => decide (((words 24).map perm27).prod x = x)) =
    fix27 24 := by
  decide +kernel

theorem fix27_25 : (List.finRange 120).countP (fun x => decide (((words 25).map perm27).prod x = x)) =
    fix27 25 := by
  decide +kernel

theorem fix27_26 : (List.finRange 120).countP (fun x => decide (((words 26).map perm27).prod x = x)) =
    fix27 26 := by
  decide +kernel

theorem fix27_27 : (List.finRange 120).countP (fun x => decide (((words 27).map perm27).prod x = x)) =
    fix27 27 := by
  decide +kernel

theorem fix27_28 : (List.finRange 120).countP (fun x => decide (((words 28).map perm27).prod x = x)) =
    fix27 28 := by
  decide +kernel

theorem fix27_29 : (List.finRange 120).countP (fun x => decide (((words 29).map perm27).prod x = x)) =
    fix27 29 := by
  decide +kernel

theorem fix27_30 : (List.finRange 120).countP (fun x => decide (((words 30).map perm27).prod x = x)) =
    fix27 30 := by
  decide +kernel

theorem fix27_31 : (List.finRange 120).countP (fun x => decide (((words 31).map perm27).prod x = x)) =
    fix27 31 := by
  decide +kernel

theorem fix27_32 : (List.finRange 120).countP (fun x => decide (((words 32).map perm27).prod x = x)) =
    fix27 32 := by
  decide +kernel

theorem fix27_33 : (List.finRange 120).countP (fun x => decide (((words 33).map perm27).prod x = x)) =
    fix27 33 := by
  decide +kernel

theorem fix27_eq (c : Fin 34) :
    (List.finRange 120).countP (fun x => decide (((words c).map perm27).prod x = x)) = fix27 c := by
  fin_cases c
  · exact fix27_0
  · exact fix27_1
  · exact fix27_2
  · exact fix27_3
  · exact fix27_4
  · exact fix27_5
  · exact fix27_6
  · exact fix27_7
  · exact fix27_8
  · exact fix27_9
  · exact fix27_10
  · exact fix27_11
  · exact fix27_12
  · exact fix27_13
  · exact fix27_14
  · exact fix27_15
  · exact fix27_16
  · exact fix27_17
  · exact fix27_18
  · exact fix27_19
  · exact fix27_20
  · exact fix27_21
  · exact fix27_22
  · exact fix27_23
  · exact fix27_24
  · exact fix27_25
  · exact fix27_26
  · exact fix27_27
  · exact fix27_28
  · exact fix27_29
  · exact fix27_30
  · exact fix27_31
  · exact fix27_32
  · exact fix27_33

theorem src27_val (c : Fin 34) : (src27).character (rep c) = GoldenInt.toComplex (val27 c) := by
  rw [src27, rep, permSource_character_eq cs GoldenInt.toComplex perm27 perm27_lift words fix27 fix27_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `120` cosets of a subgroup. -/
def perm28 : Fin 4 → Equiv.Perm (Fin 120) :=
  ![permOfCode 7 120 6869274250017991852633112082575137494248641342555851315434944899682440587975804695387666531863391984010891499114019097683510773199959359060881007653252852486190956922857364552234157164781228985961547011608013892296624698691838895764237666932545177026561 6869274250017991852633112082575137494248641342555851315434944899682440587975804695387666531863391984010891499114019097683510773199959359060881007653252852486190956922857364552234157164781228985961547011608013892296624698691838895764237666932545177026561 (by decide +kernel),
    permOfCode 7 120 6869270862658286579014607296040608387417372225740779014893467972336941773607418292429072956518480601794911883720178309693588147252107824251645305826332937790167979326442873184355982147320154481915711900486884661202275569758826228343646775963319441293442 6869270862658286579014607296040608387417372225740779014893467972336941773607418292429072956518480601794911883720178309693588147252107824251645305826332937790167979326442873184355982147320154481915711900486884661202275569758826228343646775963319441293442 (by decide +kernel),
    permOfCode 7 120 6868830344829029393482322719858848605095432302435264135592223247076183828139330343665456923884505820243519713868307570982123285056667253059590240381499018409930074030526871710429347454342695739683462910480630917673483525934321118819504767743447789551744 6868830344829029393482322719858848605095432302435264135592223247076183828139330343665456923884505820243519713868307570982123285056667253059590240381499018409930074030526871710429347454342695739683462910480630917673483525934321118819504767743447789551744 (by decide +kernel),
    permOfCode 7 120 6812436906249328562092356319607523093269192338443227886527504224234858514471992921724163261137836272801622521084663768350430645243081878007003278704116279908230166911975165447217974309806091609666971851068785925689393071424636159083346123608717571228163 6812436906249328562092356319607523093269192338443227886527504224234858514471992921724163261137836272801622521084663768350430645243081878007003278704116279908230166911975165447217974309806091609666971851068785925689393071424636159083346123608717571228163 (by decide +kernel)]

theorem perm28_lift : CoxeterMatrix.H₄.IsLiftable perm28 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 28. -/
def val28 : Fin 34 → GoldenInt := ![gi 120 0, gi 0 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 10 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 20 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi 0 0, gi 2 0]

/-- The fixed points of the class representatives in the source 28. -/
def fix28 : Fin 34 → ℕ := ![120, 0, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 2, 0, 2]

/-- The source 28: the permutation representation on `120` points. -/
noncomputable def src28 : CharSource CoxeterGroupH4 := permSource cs perm28 perm28_lift

theorem fix28_0 : (List.finRange 120).countP (fun x => decide (((words 0).map perm28).prod x = x)) =
    fix28 0 := by
  decide +kernel

theorem fix28_1 : (List.finRange 120).countP (fun x => decide (((words 1).map perm28).prod x = x)) =
    fix28 1 := by
  decide +kernel

theorem fix28_2 : (List.finRange 120).countP (fun x => decide (((words 2).map perm28).prod x = x)) =
    fix28 2 := by
  decide +kernel

theorem fix28_3 : (List.finRange 120).countP (fun x => decide (((words 3).map perm28).prod x = x)) =
    fix28 3 := by
  decide +kernel

theorem fix28_4 : (List.finRange 120).countP (fun x => decide (((words 4).map perm28).prod x = x)) =
    fix28 4 := by
  decide +kernel

theorem fix28_5 : (List.finRange 120).countP (fun x => decide (((words 5).map perm28).prod x = x)) =
    fix28 5 := by
  decide +kernel

theorem fix28_6 : (List.finRange 120).countP (fun x => decide (((words 6).map perm28).prod x = x)) =
    fix28 6 := by
  decide +kernel

theorem fix28_7 : (List.finRange 120).countP (fun x => decide (((words 7).map perm28).prod x = x)) =
    fix28 7 := by
  decide +kernel

theorem fix28_8 : (List.finRange 120).countP (fun x => decide (((words 8).map perm28).prod x = x)) =
    fix28 8 := by
  decide +kernel

theorem fix28_9 : (List.finRange 120).countP (fun x => decide (((words 9).map perm28).prod x = x)) =
    fix28 9 := by
  decide +kernel

theorem fix28_10 : (List.finRange 120).countP (fun x => decide (((words 10).map perm28).prod x = x)) =
    fix28 10 := by
  decide +kernel

theorem fix28_11 : (List.finRange 120).countP (fun x => decide (((words 11).map perm28).prod x = x)) =
    fix28 11 := by
  decide +kernel

theorem fix28_12 : (List.finRange 120).countP (fun x => decide (((words 12).map perm28).prod x = x)) =
    fix28 12 := by
  decide +kernel

theorem fix28_13 : (List.finRange 120).countP (fun x => decide (((words 13).map perm28).prod x = x)) =
    fix28 13 := by
  decide +kernel

theorem fix28_14 : (List.finRange 120).countP (fun x => decide (((words 14).map perm28).prod x = x)) =
    fix28 14 := by
  decide +kernel

theorem fix28_15 : (List.finRange 120).countP (fun x => decide (((words 15).map perm28).prod x = x)) =
    fix28 15 := by
  decide +kernel

theorem fix28_16 : (List.finRange 120).countP (fun x => decide (((words 16).map perm28).prod x = x)) =
    fix28 16 := by
  decide +kernel

theorem fix28_17 : (List.finRange 120).countP (fun x => decide (((words 17).map perm28).prod x = x)) =
    fix28 17 := by
  decide +kernel

theorem fix28_18 : (List.finRange 120).countP (fun x => decide (((words 18).map perm28).prod x = x)) =
    fix28 18 := by
  decide +kernel

theorem fix28_19 : (List.finRange 120).countP (fun x => decide (((words 19).map perm28).prod x = x)) =
    fix28 19 := by
  decide +kernel

theorem fix28_20 : (List.finRange 120).countP (fun x => decide (((words 20).map perm28).prod x = x)) =
    fix28 20 := by
  decide +kernel

theorem fix28_21 : (List.finRange 120).countP (fun x => decide (((words 21).map perm28).prod x = x)) =
    fix28 21 := by
  decide +kernel

theorem fix28_22 : (List.finRange 120).countP (fun x => decide (((words 22).map perm28).prod x = x)) =
    fix28 22 := by
  decide +kernel

theorem fix28_23 : (List.finRange 120).countP (fun x => decide (((words 23).map perm28).prod x = x)) =
    fix28 23 := by
  decide +kernel

theorem fix28_24 : (List.finRange 120).countP (fun x => decide (((words 24).map perm28).prod x = x)) =
    fix28 24 := by
  decide +kernel

theorem fix28_25 : (List.finRange 120).countP (fun x => decide (((words 25).map perm28).prod x = x)) =
    fix28 25 := by
  decide +kernel

theorem fix28_26 : (List.finRange 120).countP (fun x => decide (((words 26).map perm28).prod x = x)) =
    fix28 26 := by
  decide +kernel

theorem fix28_27 : (List.finRange 120).countP (fun x => decide (((words 27).map perm28).prod x = x)) =
    fix28 27 := by
  decide +kernel

theorem fix28_28 : (List.finRange 120).countP (fun x => decide (((words 28).map perm28).prod x = x)) =
    fix28 28 := by
  decide +kernel

theorem fix28_29 : (List.finRange 120).countP (fun x => decide (((words 29).map perm28).prod x = x)) =
    fix28 29 := by
  decide +kernel

theorem fix28_30 : (List.finRange 120).countP (fun x => decide (((words 30).map perm28).prod x = x)) =
    fix28 30 := by
  decide +kernel

theorem fix28_31 : (List.finRange 120).countP (fun x => decide (((words 31).map perm28).prod x = x)) =
    fix28 31 := by
  decide +kernel

theorem fix28_32 : (List.finRange 120).countP (fun x => decide (((words 32).map perm28).prod x = x)) =
    fix28 32 := by
  decide +kernel

theorem fix28_33 : (List.finRange 120).countP (fun x => decide (((words 33).map perm28).prod x = x)) =
    fix28 33 := by
  decide +kernel

theorem fix28_eq (c : Fin 34) :
    (List.finRange 120).countP (fun x => decide (((words c).map perm28).prod x = x)) = fix28 c := by
  fin_cases c
  · exact fix28_0
  · exact fix28_1
  · exact fix28_2
  · exact fix28_3
  · exact fix28_4
  · exact fix28_5
  · exact fix28_6
  · exact fix28_7
  · exact fix28_8
  · exact fix28_9
  · exact fix28_10
  · exact fix28_11
  · exact fix28_12
  · exact fix28_13
  · exact fix28_14
  · exact fix28_15
  · exact fix28_16
  · exact fix28_17
  · exact fix28_18
  · exact fix28_19
  · exact fix28_20
  · exact fix28_21
  · exact fix28_22
  · exact fix28_23
  · exact fix28_24
  · exact fix28_25
  · exact fix28_26
  · exact fix28_27
  · exact fix28_28
  · exact fix28_29
  · exact fix28_30
  · exact fix28_31
  · exact fix28_32
  · exact fix28_33

theorem src28_val (c : Fin 34) : (src28).character (rep c) = GoldenInt.toComplex (val28 c) := by
  rw [src28, rep, permSource_character_eq cs GoldenInt.toComplex perm28 perm28_lift words fix28 fix28_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `120` cosets of a subgroup. -/
def perm29 : Fin 4 → Equiv.Perm (Fin 120) :=
  ![permOfCode 7 120 6812440538131791219169620260770942142233085931404248154441795493237926872134940409139191118970029493339511852871079817848647610957087887984118748516043287300053139284456127966125146217135524722090362212204061777239763429175463265663741878766467406627202 6812440538131791219169620260770942142233085931404248154441795493237926872134940409139191118970029493339511852871079817848647610957087887984118748516043287300053139284456127966125146217135524722090362212204061777239763429175463265663741878766467406627202 (by decide +kernel),
    permOfCode 7 120 6812440537483340145877076403735477388819126405761082868391502728511629219154699806215729622313521492228268841400708395199951366268358663179205764386698798171896301457321429934839988673929609293857363231711330572394207388709106625224892599484184654824068 6812440537483340145877076403735477388819126405761082868391502728511629219154699806215729622313521492228268841400708395199951366268358663179205764386698798171896301457321429934839988673929609293857363231711330572394207388709106625224892599484184654824068 (by decide +kernel),
    permOfCode 7 120 6812436960877088597705662473212546485922683567955802490884291182682210299670440590717002502290865123047141986850110392535348606869637411088847991102111705524353409957830994515440316960501192129551354124406126085965049124008411932534259311720580004233217 6812436960877088597705662473212546485922683567955802490884291182682210299670440590717002502290865123047141986850110392535348606869637411088847991102111705524353409957830994515440316960501192129551354124406126085965049124008411932534259311720580004233217 (by decide +kernel),
    permOfCode 7 120 6753830795787099012192095041380760625053675714435291210533433763789964047641111360391208004182589739790336478902404090620804103680076519346694899896609498355282972643692689040246845729545006282050697656421176553526319252081413518372376156290110793581446 6753830795787099012192095041380760625053675714435291210533433763789964047641111360391208004182589739790336478902404090620804103680076519346694899896609498355282972643692689040246845729545006282050697656421176553526319252081413518372376156290110793581446 (by decide +kernel)]

theorem perm29_lift : CoxeterMatrix.H₄.IsLiftable perm29 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 29. -/
def val29 : Fin 34 → GoldenInt := ![gi 120 0, gi 0 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 10 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 20 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi 2 0, gi 0 0]

/-- The fixed points of the class representatives in the source 29. -/
def fix29 : Fin 34 → ℕ := ![120, 0, 4, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 2, 2, 0]

/-- The source 29: the permutation representation on `120` points. -/
noncomputable def src29 : CharSource CoxeterGroupH4 := permSource cs perm29 perm29_lift

theorem fix29_0 : (List.finRange 120).countP (fun x => decide (((words 0).map perm29).prod x = x)) =
    fix29 0 := by
  decide +kernel

theorem fix29_1 : (List.finRange 120).countP (fun x => decide (((words 1).map perm29).prod x = x)) =
    fix29 1 := by
  decide +kernel

theorem fix29_2 : (List.finRange 120).countP (fun x => decide (((words 2).map perm29).prod x = x)) =
    fix29 2 := by
  decide +kernel

theorem fix29_3 : (List.finRange 120).countP (fun x => decide (((words 3).map perm29).prod x = x)) =
    fix29 3 := by
  decide +kernel

theorem fix29_4 : (List.finRange 120).countP (fun x => decide (((words 4).map perm29).prod x = x)) =
    fix29 4 := by
  decide +kernel

theorem fix29_5 : (List.finRange 120).countP (fun x => decide (((words 5).map perm29).prod x = x)) =
    fix29 5 := by
  decide +kernel

theorem fix29_6 : (List.finRange 120).countP (fun x => decide (((words 6).map perm29).prod x = x)) =
    fix29 6 := by
  decide +kernel

theorem fix29_7 : (List.finRange 120).countP (fun x => decide (((words 7).map perm29).prod x = x)) =
    fix29 7 := by
  decide +kernel

theorem fix29_8 : (List.finRange 120).countP (fun x => decide (((words 8).map perm29).prod x = x)) =
    fix29 8 := by
  decide +kernel

theorem fix29_9 : (List.finRange 120).countP (fun x => decide (((words 9).map perm29).prod x = x)) =
    fix29 9 := by
  decide +kernel

theorem fix29_10 : (List.finRange 120).countP (fun x => decide (((words 10).map perm29).prod x = x)) =
    fix29 10 := by
  decide +kernel

theorem fix29_11 : (List.finRange 120).countP (fun x => decide (((words 11).map perm29).prod x = x)) =
    fix29 11 := by
  decide +kernel

theorem fix29_12 : (List.finRange 120).countP (fun x => decide (((words 12).map perm29).prod x = x)) =
    fix29 12 := by
  decide +kernel

theorem fix29_13 : (List.finRange 120).countP (fun x => decide (((words 13).map perm29).prod x = x)) =
    fix29 13 := by
  decide +kernel

theorem fix29_14 : (List.finRange 120).countP (fun x => decide (((words 14).map perm29).prod x = x)) =
    fix29 14 := by
  decide +kernel

theorem fix29_15 : (List.finRange 120).countP (fun x => decide (((words 15).map perm29).prod x = x)) =
    fix29 15 := by
  decide +kernel

theorem fix29_16 : (List.finRange 120).countP (fun x => decide (((words 16).map perm29).prod x = x)) =
    fix29 16 := by
  decide +kernel

theorem fix29_17 : (List.finRange 120).countP (fun x => decide (((words 17).map perm29).prod x = x)) =
    fix29 17 := by
  decide +kernel

theorem fix29_18 : (List.finRange 120).countP (fun x => decide (((words 18).map perm29).prod x = x)) =
    fix29 18 := by
  decide +kernel

theorem fix29_19 : (List.finRange 120).countP (fun x => decide (((words 19).map perm29).prod x = x)) =
    fix29 19 := by
  decide +kernel

theorem fix29_20 : (List.finRange 120).countP (fun x => decide (((words 20).map perm29).prod x = x)) =
    fix29 20 := by
  decide +kernel

theorem fix29_21 : (List.finRange 120).countP (fun x => decide (((words 21).map perm29).prod x = x)) =
    fix29 21 := by
  decide +kernel

theorem fix29_22 : (List.finRange 120).countP (fun x => decide (((words 22).map perm29).prod x = x)) =
    fix29 22 := by
  decide +kernel

theorem fix29_23 : (List.finRange 120).countP (fun x => decide (((words 23).map perm29).prod x = x)) =
    fix29 23 := by
  decide +kernel

theorem fix29_24 : (List.finRange 120).countP (fun x => decide (((words 24).map perm29).prod x = x)) =
    fix29 24 := by
  decide +kernel

theorem fix29_25 : (List.finRange 120).countP (fun x => decide (((words 25).map perm29).prod x = x)) =
    fix29 25 := by
  decide +kernel

theorem fix29_26 : (List.finRange 120).countP (fun x => decide (((words 26).map perm29).prod x = x)) =
    fix29 26 := by
  decide +kernel

theorem fix29_27 : (List.finRange 120).countP (fun x => decide (((words 27).map perm29).prod x = x)) =
    fix29 27 := by
  decide +kernel

theorem fix29_28 : (List.finRange 120).countP (fun x => decide (((words 28).map perm29).prod x = x)) =
    fix29 28 := by
  decide +kernel

theorem fix29_29 : (List.finRange 120).countP (fun x => decide (((words 29).map perm29).prod x = x)) =
    fix29 29 := by
  decide +kernel

theorem fix29_30 : (List.finRange 120).countP (fun x => decide (((words 30).map perm29).prod x = x)) =
    fix29 30 := by
  decide +kernel

theorem fix29_31 : (List.finRange 120).countP (fun x => decide (((words 31).map perm29).prod x = x)) =
    fix29 31 := by
  decide +kernel

theorem fix29_32 : (List.finRange 120).countP (fun x => decide (((words 32).map perm29).prod x = x)) =
    fix29 32 := by
  decide +kernel

theorem fix29_33 : (List.finRange 120).countP (fun x => decide (((words 33).map perm29).prod x = x)) =
    fix29 33 := by
  decide +kernel

theorem fix29_eq (c : Fin 34) :
    (List.finRange 120).countP (fun x => decide (((words c).map perm29).prod x = x)) = fix29 c := by
  fin_cases c
  · exact fix29_0
  · exact fix29_1
  · exact fix29_2
  · exact fix29_3
  · exact fix29_4
  · exact fix29_5
  · exact fix29_6
  · exact fix29_7
  · exact fix29_8
  · exact fix29_9
  · exact fix29_10
  · exact fix29_11
  · exact fix29_12
  · exact fix29_13
  · exact fix29_14
  · exact fix29_15
  · exact fix29_16
  · exact fix29_17
  · exact fix29_18
  · exact fix29_19
  · exact fix29_20
  · exact fix29_21
  · exact fix29_22
  · exact fix29_23
  · exact fix29_24
  · exact fix29_25
  · exact fix29_26
  · exact fix29_27
  · exact fix29_28
  · exact fix29_29
  · exact fix29_30
  · exact fix29_31
  · exact fix29_32
  · exact fix29_33

theorem src29_val (c : Fin 34) : (src29).character (rep c) = GoldenInt.toComplex (val29 c) := by
  rw [src29, rep, permSource_character_eq cs GoldenInt.toComplex perm29 perm29_lift words fix29 fix29_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `144` cosets of a subgroup. -/
def perm30 : Fin 4 → Equiv.Perm (Fin 144) :=
  ![permOfCode 8 144 34065512617609077765366737450318409604528094329455190658215191626074716292632111946185735584356023453669425465507434327814884891508738659744526423664455714471708526646157503514869265208020846044953737989310999489048374039840808211059276121631443855071075946040818593065668711636147946737605681966960673465819701000578583325391325778623730123407361 34065512617609077765366737450318409604528094329455190658215191626074716292632111946185735584356023453669425465507434327814884891508738659744526423664455714471708526646157503514869265208020846044953737989310999489048374039840808211059276121631443855071075946040818593065668711636147946737605681966960673465819701000578583325391325778623730123407361 (by decide +kernel),
    permOfCode 8 144 33823772622026587947885861712605550149357110216974981581335521993816737719083909043951237397261284322613223520361485104113175262587317877092536293457682386896684761080705671745907468928189891493844013284298838668204904670802569878830360150269066018709917053321774769414346225725559996807488820230534105236863809008076777036490545090602626124350466 33823772622026587947885861712605550149357110216974981581335521993816737719083909043951237397261284322613223520361485104113175262587317877092536293457682386896684761080705671745907468928189891493844013284298838668204904670802569878830360150269066018709917053321774769414346225725559996807488820230534105236863809008076777036490545090602626124350466 (by decide +kernel),
    permOfCode 8 144 34303529945506175183743350467426413095905361467548354476518177270824411220161677591586167355441246782564116356052674250711279914067908059361779601178711847473674449649255908273984033384757981536223140242527132464984400501744521420426048763120288432621903878540717800204935726295017743368044220002933431389191789766853236225505317291296896609355011 34303529945506175183743350467426413095905361467548354476518177270824411220161677591586167355441246782564116356052674250711279914067908059361779601178711847473674449649255908273984033384757981536223140242527132464984400501744521420426048763120288432621903878540717800204935726295017743368044220002933431389191789766853236225505317291296896609355011 (by decide +kernel),
    permOfCode 8 144 34303540941162922155979317935962398887852207455972429638296500021301500151062733688062709275357707594023789163511984337599313861967931473609469745422516781284065673314260808179283200222740756359601495685977528851989705592173589356037328837606791433090586727401321860159170419379174897607990332904396610457483787151868287161970120593203581417424386 34303540941162922155979317935962398887852207455972429638296500021301500151062733688062709275357707594023789163511984337599313861967931473609469745422516781284065673314260808179283200222740756359601495685977528851989705592173589356037328837606791433090586727401321860159170419379174897607990332904396610457483787151868287161970120593203581417424386 (by decide +kernel)]

theorem perm30_lift : CoxeterMatrix.H₄.IsLiftable perm30 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 30. -/
def val30 : Fin 34 → GoldenInt := ![gi 144 0, gi 0 0, gi 8 0, gi 0 0, gi 4 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 24 0, gi 0 0, gi 0 0, gi 24 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 12 0, gi 12 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 30. -/
def fix30 : Fin 34 → ℕ := ![144, 0, 8, 0, 4, 4, 0, 0, 0, 0, 24, 0, 0, 24, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 12, 12, 2, 2, 2, 2, 0, 0, 0]

/-- The source 30: the permutation representation on `144` points. -/
noncomputable def src30 : CharSource CoxeterGroupH4 := permSource cs perm30 perm30_lift

theorem fix30_0 : (List.finRange 144).countP (fun x => decide (((words 0).map perm30).prod x = x)) =
    fix30 0 := by
  decide +kernel

theorem fix30_1 : (List.finRange 144).countP (fun x => decide (((words 1).map perm30).prod x = x)) =
    fix30 1 := by
  decide +kernel

theorem fix30_2 : (List.finRange 144).countP (fun x => decide (((words 2).map perm30).prod x = x)) =
    fix30 2 := by
  decide +kernel

theorem fix30_3 : (List.finRange 144).countP (fun x => decide (((words 3).map perm30).prod x = x)) =
    fix30 3 := by
  decide +kernel

theorem fix30_4 : (List.finRange 144).countP (fun x => decide (((words 4).map perm30).prod x = x)) =
    fix30 4 := by
  decide +kernel

theorem fix30_5 : (List.finRange 144).countP (fun x => decide (((words 5).map perm30).prod x = x)) =
    fix30 5 := by
  decide +kernel

theorem fix30_6 : (List.finRange 144).countP (fun x => decide (((words 6).map perm30).prod x = x)) =
    fix30 6 := by
  decide +kernel

theorem fix30_7 : (List.finRange 144).countP (fun x => decide (((words 7).map perm30).prod x = x)) =
    fix30 7 := by
  decide +kernel

theorem fix30_8 : (List.finRange 144).countP (fun x => decide (((words 8).map perm30).prod x = x)) =
    fix30 8 := by
  decide +kernel

theorem fix30_9 : (List.finRange 144).countP (fun x => decide (((words 9).map perm30).prod x = x)) =
    fix30 9 := by
  decide +kernel

theorem fix30_10 : (List.finRange 144).countP (fun x => decide (((words 10).map perm30).prod x = x)) =
    fix30 10 := by
  decide +kernel

theorem fix30_11 : (List.finRange 144).countP (fun x => decide (((words 11).map perm30).prod x = x)) =
    fix30 11 := by
  decide +kernel

theorem fix30_12 : (List.finRange 144).countP (fun x => decide (((words 12).map perm30).prod x = x)) =
    fix30 12 := by
  decide +kernel

theorem fix30_13 : (List.finRange 144).countP (fun x => decide (((words 13).map perm30).prod x = x)) =
    fix30 13 := by
  decide +kernel

theorem fix30_14 : (List.finRange 144).countP (fun x => decide (((words 14).map perm30).prod x = x)) =
    fix30 14 := by
  decide +kernel

theorem fix30_15 : (List.finRange 144).countP (fun x => decide (((words 15).map perm30).prod x = x)) =
    fix30 15 := by
  decide +kernel

theorem fix30_16 : (List.finRange 144).countP (fun x => decide (((words 16).map perm30).prod x = x)) =
    fix30 16 := by
  decide +kernel

theorem fix30_17 : (List.finRange 144).countP (fun x => decide (((words 17).map perm30).prod x = x)) =
    fix30 17 := by
  decide +kernel

theorem fix30_18 : (List.finRange 144).countP (fun x => decide (((words 18).map perm30).prod x = x)) =
    fix30 18 := by
  decide +kernel

theorem fix30_19 : (List.finRange 144).countP (fun x => decide (((words 19).map perm30).prod x = x)) =
    fix30 19 := by
  decide +kernel

theorem fix30_20 : (List.finRange 144).countP (fun x => decide (((words 20).map perm30).prod x = x)) =
    fix30 20 := by
  decide +kernel

theorem fix30_21 : (List.finRange 144).countP (fun x => decide (((words 21).map perm30).prod x = x)) =
    fix30 21 := by
  decide +kernel

theorem fix30_22 : (List.finRange 144).countP (fun x => decide (((words 22).map perm30).prod x = x)) =
    fix30 22 := by
  decide +kernel

theorem fix30_23 : (List.finRange 144).countP (fun x => decide (((words 23).map perm30).prod x = x)) =
    fix30 23 := by
  decide +kernel

theorem fix30_24 : (List.finRange 144).countP (fun x => decide (((words 24).map perm30).prod x = x)) =
    fix30 24 := by
  decide +kernel

theorem fix30_25 : (List.finRange 144).countP (fun x => decide (((words 25).map perm30).prod x = x)) =
    fix30 25 := by
  decide +kernel

theorem fix30_26 : (List.finRange 144).countP (fun x => decide (((words 26).map perm30).prod x = x)) =
    fix30 26 := by
  decide +kernel

theorem fix30_27 : (List.finRange 144).countP (fun x => decide (((words 27).map perm30).prod x = x)) =
    fix30 27 := by
  decide +kernel

theorem fix30_28 : (List.finRange 144).countP (fun x => decide (((words 28).map perm30).prod x = x)) =
    fix30 28 := by
  decide +kernel

theorem fix30_29 : (List.finRange 144).countP (fun x => decide (((words 29).map perm30).prod x = x)) =
    fix30 29 := by
  decide +kernel

theorem fix30_30 : (List.finRange 144).countP (fun x => decide (((words 30).map perm30).prod x = x)) =
    fix30 30 := by
  decide +kernel

theorem fix30_31 : (List.finRange 144).countP (fun x => decide (((words 31).map perm30).prod x = x)) =
    fix30 31 := by
  decide +kernel

theorem fix30_32 : (List.finRange 144).countP (fun x => decide (((words 32).map perm30).prod x = x)) =
    fix30 32 := by
  decide +kernel

theorem fix30_33 : (List.finRange 144).countP (fun x => decide (((words 33).map perm30).prod x = x)) =
    fix30 33 := by
  decide +kernel

theorem fix30_eq (c : Fin 34) :
    (List.finRange 144).countP (fun x => decide (((words c).map perm30).prod x = x)) = fix30 c := by
  fin_cases c
  · exact fix30_0
  · exact fix30_1
  · exact fix30_2
  · exact fix30_3
  · exact fix30_4
  · exact fix30_5
  · exact fix30_6
  · exact fix30_7
  · exact fix30_8
  · exact fix30_9
  · exact fix30_10
  · exact fix30_11
  · exact fix30_12
  · exact fix30_13
  · exact fix30_14
  · exact fix30_15
  · exact fix30_16
  · exact fix30_17
  · exact fix30_18
  · exact fix30_19
  · exact fix30_20
  · exact fix30_21
  · exact fix30_22
  · exact fix30_23
  · exact fix30_24
  · exact fix30_25
  · exact fix30_26
  · exact fix30_27
  · exact fix30_28
  · exact fix30_29
  · exact fix30_30
  · exact fix30_31
  · exact fix30_32
  · exact fix30_33

theorem src30_val (c : Fin 34) : (src30).character (rep c) = GoldenInt.toComplex (val30 c) := by
  rw [src30, rep, permSource_character_eq cs GoldenInt.toComplex perm30 perm30_lift words fix30 fix30_eq c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `24` cosets of a subgroup. -/
def perm31 : Fin 4 → Equiv.Perm (Fin 24) :=
  ![permOfCode 5 24 601009712129634884867268461599477397 601009712129634884867268461599477397 (by decide +kernel),
    permOfCode 5 24 899228972895691735443982544306123114 899228972895691735443982544306123114 (by decide +kernel),
    permOfCode 5 24 944494360445818791337176437102772322 944494360445818791337176437102772322 (by decide +kernel),
    permOfCode 5 24 944538565089212416014674400651677697 944538565089212416014674400651677697 (by decide +kernel)]

theorem perm31_lift : CoxeterMatrix.H₄.IsLiftable perm31 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `24` points of the source 31. -/
def fix31 : Fin 34 → ℕ := ![24, 24, 0, 4, 4, 4, 4, 0, 0, 12, 14, 14, 14, 14, 12, 12, 2, 2, 0, 4, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The values of the source 31. -/
def val31 : Fin 34 → GoldenInt := ![gi 144 0, gi 144 0, gi 0 0, gi (8) (-8), gi (8) (-8), gi 0 8, gi 0 8, gi 0 0, gi 0 0, gi 24 0, gi (56) (-14), gi (56) (-14), gi 42 14, gi 42 14, gi 36 0, gi 36 0, gi (0) (-2), gi (-2) (2), gi 0 0, gi 4 0, gi 4 0, gi (2) (-2), gi (2) (-2), gi 0 2, gi 0 2, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 31: the product of the matrices `ext2c` and the permutations on `24` points. -/
noncomputable def src31 : CharSource CoxeterGroupH4 := (msrc_ext2c).kron (permSource cs perm31 perm31_lift)

theorem fix31_0 : (List.finRange 24).countP (fun x => decide (((words 0).map perm31).prod x = x)) =
    fix31 0 := by
  decide +kernel

theorem fix31_1 : (List.finRange 24).countP (fun x => decide (((words 1).map perm31).prod x = x)) =
    fix31 1 := by
  decide +kernel

theorem fix31_2 : (List.finRange 24).countP (fun x => decide (((words 2).map perm31).prod x = x)) =
    fix31 2 := by
  decide +kernel

theorem fix31_3 : (List.finRange 24).countP (fun x => decide (((words 3).map perm31).prod x = x)) =
    fix31 3 := by
  decide +kernel

theorem fix31_4 : (List.finRange 24).countP (fun x => decide (((words 4).map perm31).prod x = x)) =
    fix31 4 := by
  decide +kernel

theorem fix31_5 : (List.finRange 24).countP (fun x => decide (((words 5).map perm31).prod x = x)) =
    fix31 5 := by
  decide +kernel

theorem fix31_6 : (List.finRange 24).countP (fun x => decide (((words 6).map perm31).prod x = x)) =
    fix31 6 := by
  decide +kernel

theorem fix31_7 : (List.finRange 24).countP (fun x => decide (((words 7).map perm31).prod x = x)) =
    fix31 7 := by
  decide +kernel

theorem fix31_8 : (List.finRange 24).countP (fun x => decide (((words 8).map perm31).prod x = x)) =
    fix31 8 := by
  decide +kernel

theorem fix31_9 : (List.finRange 24).countP (fun x => decide (((words 9).map perm31).prod x = x)) =
    fix31 9 := by
  decide +kernel

theorem fix31_10 : (List.finRange 24).countP (fun x => decide (((words 10).map perm31).prod x = x)) =
    fix31 10 := by
  decide +kernel

theorem fix31_11 : (List.finRange 24).countP (fun x => decide (((words 11).map perm31).prod x = x)) =
    fix31 11 := by
  decide +kernel

theorem fix31_12 : (List.finRange 24).countP (fun x => decide (((words 12).map perm31).prod x = x)) =
    fix31 12 := by
  decide +kernel

theorem fix31_13 : (List.finRange 24).countP (fun x => decide (((words 13).map perm31).prod x = x)) =
    fix31 13 := by
  decide +kernel

theorem fix31_14 : (List.finRange 24).countP (fun x => decide (((words 14).map perm31).prod x = x)) =
    fix31 14 := by
  decide +kernel

theorem fix31_15 : (List.finRange 24).countP (fun x => decide (((words 15).map perm31).prod x = x)) =
    fix31 15 := by
  decide +kernel

theorem fix31_16 : (List.finRange 24).countP (fun x => decide (((words 16).map perm31).prod x = x)) =
    fix31 16 := by
  decide +kernel

theorem fix31_17 : (List.finRange 24).countP (fun x => decide (((words 17).map perm31).prod x = x)) =
    fix31 17 := by
  decide +kernel

theorem fix31_18 : (List.finRange 24).countP (fun x => decide (((words 18).map perm31).prod x = x)) =
    fix31 18 := by
  decide +kernel

theorem fix31_19 : (List.finRange 24).countP (fun x => decide (((words 19).map perm31).prod x = x)) =
    fix31 19 := by
  decide +kernel

theorem fix31_20 : (List.finRange 24).countP (fun x => decide (((words 20).map perm31).prod x = x)) =
    fix31 20 := by
  decide +kernel

theorem fix31_21 : (List.finRange 24).countP (fun x => decide (((words 21).map perm31).prod x = x)) =
    fix31 21 := by
  decide +kernel

theorem fix31_22 : (List.finRange 24).countP (fun x => decide (((words 22).map perm31).prod x = x)) =
    fix31 22 := by
  decide +kernel

theorem fix31_23 : (List.finRange 24).countP (fun x => decide (((words 23).map perm31).prod x = x)) =
    fix31 23 := by
  decide +kernel

theorem fix31_24 : (List.finRange 24).countP (fun x => decide (((words 24).map perm31).prod x = x)) =
    fix31 24 := by
  decide +kernel

theorem fix31_25 : (List.finRange 24).countP (fun x => decide (((words 25).map perm31).prod x = x)) =
    fix31 25 := by
  decide +kernel

theorem fix31_26 : (List.finRange 24).countP (fun x => decide (((words 26).map perm31).prod x = x)) =
    fix31 26 := by
  decide +kernel

theorem fix31_27 : (List.finRange 24).countP (fun x => decide (((words 27).map perm31).prod x = x)) =
    fix31 27 := by
  decide +kernel

theorem fix31_28 : (List.finRange 24).countP (fun x => decide (((words 28).map perm31).prod x = x)) =
    fix31 28 := by
  decide +kernel

theorem fix31_29 : (List.finRange 24).countP (fun x => decide (((words 29).map perm31).prod x = x)) =
    fix31 29 := by
  decide +kernel

theorem fix31_30 : (List.finRange 24).countP (fun x => decide (((words 30).map perm31).prod x = x)) =
    fix31 30 := by
  decide +kernel

theorem fix31_31 : (List.finRange 24).countP (fun x => decide (((words 31).map perm31).prod x = x)) =
    fix31 31 := by
  decide +kernel

theorem fix31_32 : (List.finRange 24).countP (fun x => decide (((words 32).map perm31).prod x = x)) =
    fix31 32 := by
  decide +kernel

theorem fix31_33 : (List.finRange 24).countP (fun x => decide (((words 33).map perm31).prod x = x)) =
    fix31 33 := by
  decide +kernel

theorem fix31_eq (c : Fin 34) :
    (List.finRange 24).countP (fun x => decide (((words c).map perm31).prod x = x)) = fix31 c := by
  fin_cases c
  · exact fix31_0
  · exact fix31_1
  · exact fix31_2
  · exact fix31_3
  · exact fix31_4
  · exact fix31_5
  · exact fix31_6
  · exact fix31_7
  · exact fix31_8
  · exact fix31_9
  · exact fix31_10
  · exact fix31_11
  · exact fix31_12
  · exact fix31_13
  · exact fix31_14
  · exact fix31_15
  · exact fix31_16
  · exact fix31_17
  · exact fix31_18
  · exact fix31_19
  · exact fix31_20
  · exact fix31_21
  · exact fix31_22
  · exact fix31_23
  · exact fix31_24
  · exact fix31_25
  · exact fix31_26
  · exact fix31_27
  · exact fix31_28
  · exact fix31_29
  · exact fix31_30
  · exact fix31_31
  · exact fix31_32
  · exact fix31_33

theorem src31_val (c : Fin 34) : (src31).character (rep c) = GoldenInt.toComplex (val31 c) := by
  rw [src31, CharSource.character_kron, msrc_ext2c_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm31 perm31_lift words fix31 fix31_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `36` cosets of a subgroup. -/
def perm32 : Fin 4 → Equiv.Perm (Fin 36) :=
  ![permOfCode 6 36 50199755325085530550524727839319801721964046053280633568687046657 50199755325085530550524727839319801721964046053280633568687046657 (by decide +kernel),
    permOfCode 6 36 58454954033864886382015978273469358067126111486987921679437791426 58454954033864886382015978273469358067126111486987921679437791426 (by decide +kernel),
    permOfCode 6 36 51769326651664551454305780781574288341993295518617672053363068992 51769326651664551454305780781574288341993295518617672053363068992 (by decide +kernel),
    permOfCode 6 36 58401115928397985709920977964798250600367050228316507013318705410 58401115928397985709920977964798250600367050228316507013318705410 (by decide +kernel)]

theorem perm32_lift : CoxeterMatrix.H₄.IsLiftable perm32 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `36` points of the source 32. -/
def fix32 : Fin 34 → ℕ := ![36, 36, 4, 1, 1, 1, 1, 0, 0, 12, 6, 6, 6, 6, 0, 0, 2, 2, 0, 1, 1, 0, 0, 0, 0, 6, 6, 1, 1, 1, 1, 2, 0, 0]

/-- The values of the source 32. -/
def val32 : Fin 34 → GoldenInt := ![gi 144 0, gi (-144) (0), gi 0 0, gi (-2) (1), gi (2) (-1), gi 1 1, gi (-1) (-1), gi 0 0, gi 0 0, gi 0 0, gi (-12) (12), gi (12) (-12), gi 0 12, gi (0) (-12), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 12 0, gi (-12) (0), gi (1) (-1), gi (-1) (1), gi 0 1, gi (0) (-1), gi 0 0, gi 0 0, gi 0 0]

/-- The source 32: the product of the matrices `reflc` and the permutations on `36` points. -/
noncomputable def src32 : CharSource CoxeterGroupH4 := (msrc_reflc).kron (permSource cs perm32 perm32_lift)

theorem fix32_0 : (List.finRange 36).countP (fun x => decide (((words 0).map perm32).prod x = x)) =
    fix32 0 := by
  decide +kernel

theorem fix32_1 : (List.finRange 36).countP (fun x => decide (((words 1).map perm32).prod x = x)) =
    fix32 1 := by
  decide +kernel

theorem fix32_2 : (List.finRange 36).countP (fun x => decide (((words 2).map perm32).prod x = x)) =
    fix32 2 := by
  decide +kernel

theorem fix32_3 : (List.finRange 36).countP (fun x => decide (((words 3).map perm32).prod x = x)) =
    fix32 3 := by
  decide +kernel

theorem fix32_4 : (List.finRange 36).countP (fun x => decide (((words 4).map perm32).prod x = x)) =
    fix32 4 := by
  decide +kernel

theorem fix32_5 : (List.finRange 36).countP (fun x => decide (((words 5).map perm32).prod x = x)) =
    fix32 5 := by
  decide +kernel

theorem fix32_6 : (List.finRange 36).countP (fun x => decide (((words 6).map perm32).prod x = x)) =
    fix32 6 := by
  decide +kernel

theorem fix32_7 : (List.finRange 36).countP (fun x => decide (((words 7).map perm32).prod x = x)) =
    fix32 7 := by
  decide +kernel

theorem fix32_8 : (List.finRange 36).countP (fun x => decide (((words 8).map perm32).prod x = x)) =
    fix32 8 := by
  decide +kernel

theorem fix32_9 : (List.finRange 36).countP (fun x => decide (((words 9).map perm32).prod x = x)) =
    fix32 9 := by
  decide +kernel

theorem fix32_10 : (List.finRange 36).countP (fun x => decide (((words 10).map perm32).prod x = x)) =
    fix32 10 := by
  decide +kernel

theorem fix32_11 : (List.finRange 36).countP (fun x => decide (((words 11).map perm32).prod x = x)) =
    fix32 11 := by
  decide +kernel

theorem fix32_12 : (List.finRange 36).countP (fun x => decide (((words 12).map perm32).prod x = x)) =
    fix32 12 := by
  decide +kernel

theorem fix32_13 : (List.finRange 36).countP (fun x => decide (((words 13).map perm32).prod x = x)) =
    fix32 13 := by
  decide +kernel

theorem fix32_14 : (List.finRange 36).countP (fun x => decide (((words 14).map perm32).prod x = x)) =
    fix32 14 := by
  decide +kernel

theorem fix32_15 : (List.finRange 36).countP (fun x => decide (((words 15).map perm32).prod x = x)) =
    fix32 15 := by
  decide +kernel

theorem fix32_16 : (List.finRange 36).countP (fun x => decide (((words 16).map perm32).prod x = x)) =
    fix32 16 := by
  decide +kernel

theorem fix32_17 : (List.finRange 36).countP (fun x => decide (((words 17).map perm32).prod x = x)) =
    fix32 17 := by
  decide +kernel

theorem fix32_18 : (List.finRange 36).countP (fun x => decide (((words 18).map perm32).prod x = x)) =
    fix32 18 := by
  decide +kernel

theorem fix32_19 : (List.finRange 36).countP (fun x => decide (((words 19).map perm32).prod x = x)) =
    fix32 19 := by
  decide +kernel

theorem fix32_20 : (List.finRange 36).countP (fun x => decide (((words 20).map perm32).prod x = x)) =
    fix32 20 := by
  decide +kernel

theorem fix32_21 : (List.finRange 36).countP (fun x => decide (((words 21).map perm32).prod x = x)) =
    fix32 21 := by
  decide +kernel

theorem fix32_22 : (List.finRange 36).countP (fun x => decide (((words 22).map perm32).prod x = x)) =
    fix32 22 := by
  decide +kernel

theorem fix32_23 : (List.finRange 36).countP (fun x => decide (((words 23).map perm32).prod x = x)) =
    fix32 23 := by
  decide +kernel

theorem fix32_24 : (List.finRange 36).countP (fun x => decide (((words 24).map perm32).prod x = x)) =
    fix32 24 := by
  decide +kernel

theorem fix32_25 : (List.finRange 36).countP (fun x => decide (((words 25).map perm32).prod x = x)) =
    fix32 25 := by
  decide +kernel

theorem fix32_26 : (List.finRange 36).countP (fun x => decide (((words 26).map perm32).prod x = x)) =
    fix32 26 := by
  decide +kernel

theorem fix32_27 : (List.finRange 36).countP (fun x => decide (((words 27).map perm32).prod x = x)) =
    fix32 27 := by
  decide +kernel

theorem fix32_28 : (List.finRange 36).countP (fun x => decide (((words 28).map perm32).prod x = x)) =
    fix32 28 := by
  decide +kernel

theorem fix32_29 : (List.finRange 36).countP (fun x => decide (((words 29).map perm32).prod x = x)) =
    fix32 29 := by
  decide +kernel

theorem fix32_30 : (List.finRange 36).countP (fun x => decide (((words 30).map perm32).prod x = x)) =
    fix32 30 := by
  decide +kernel

theorem fix32_31 : (List.finRange 36).countP (fun x => decide (((words 31).map perm32).prod x = x)) =
    fix32 31 := by
  decide +kernel

theorem fix32_32 : (List.finRange 36).countP (fun x => decide (((words 32).map perm32).prod x = x)) =
    fix32 32 := by
  decide +kernel

theorem fix32_33 : (List.finRange 36).countP (fun x => decide (((words 33).map perm32).prod x = x)) =
    fix32 33 := by
  decide +kernel

theorem fix32_eq (c : Fin 34) :
    (List.finRange 36).countP (fun x => decide (((words c).map perm32).prod x = x)) = fix32 c := by
  fin_cases c
  · exact fix32_0
  · exact fix32_1
  · exact fix32_2
  · exact fix32_3
  · exact fix32_4
  · exact fix32_5
  · exact fix32_6
  · exact fix32_7
  · exact fix32_8
  · exact fix32_9
  · exact fix32_10
  · exact fix32_11
  · exact fix32_12
  · exact fix32_13
  · exact fix32_14
  · exact fix32_15
  · exact fix32_16
  · exact fix32_17
  · exact fix32_18
  · exact fix32_19
  · exact fix32_20
  · exact fix32_21
  · exact fix32_22
  · exact fix32_23
  · exact fix32_24
  · exact fix32_25
  · exact fix32_26
  · exact fix32_27
  · exact fix32_28
  · exact fix32_29
  · exact fix32_30
  · exact fix32_31
  · exact fix32_32
  · exact fix32_33

theorem src32_val (c : Fin 34) : (src32).character (rep c) = GoldenInt.toComplex (val32 c) := by
  rw [src32, CharSource.character_kron, msrc_reflc_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm32 perm32_lift words fix32 fix32_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `120` cosets of a subgroup. -/
def perm33 : Fin 4 → Equiv.Perm (Fin 120) :=
  ![permOfCode 7 120 6753830796865716183481610068720148362602706219340342113104941988126677225632617957153445035111183735504642487464702155056875114105986513105211427568287392423153798041605971137853546752688816790031197026094826575820241884551822715786936881254950754058626 6753830796865716183481610068720148362602706219340342113104941988126677225632617957153445035111183735504642487464702155056875114105986513105211427568287392423153798041605971137853546752688816790031197026094826575820241884551822715786936881254950754058626 (by decide +kernel),
    permOfCode 7 120 6812436960877088597705858083947760069759505448686096040432353471344368448946532613171341721164084552211161189767964620575361901440986210800899247650914872949675863212944622944381420771074906198776733756803261474966751576849452993524526879782256263611012 6812436960877088597705858083947760069759505448686096040432353471344368448946532613171341721164084552211161189767964620575361901440986210800899247650914872949675863212944622944381420771074906198776733756803261474966751576849452993524526879782256263611012 (by decide +kernel),
    permOfCode 7 120 6812440537913466244134613295298162392431609653953650377853533160665386816978308204666434392960747227748478515997791184821363017745057783973115939951673316857412470954543765893290280055351438846246837441386466716362521905871027607771633202774594172272641 6812440537913466244134613295298162392431609653953650377853533160665386816978308204666434392960747227748478515997791184821363017745057783973115939951673316857412470954543765893290280055351438846246837441386466716362521905871027607771633202774594172272641 (by decide +kernel),
    permOfCode 7 120 6812440538131791219169472817038652111336469134192528532431883637137774514515418658944522748603793634259919017587686190674439626849925796205718464688784473806392229410291049476633962610912488436928817529579460420414716024924549120202973777663975122666374 6812440538131791219169472817038652111336469134192528532431883637137774514515418658944522748603793634259919017587686190674439626849925796205718464688784473806392229410291049476633962610912488436928817529579460420414716024924549120202973777663975122666374 (by decide +kernel)]

theorem perm33_lift : CoxeterMatrix.H₄.IsLiftable perm33 := by
  intro i j
  revert i j
  decide +kernel

/-- The fixed points of the class representatives on the `120` points of the source 33. -/
def fix33 : Fin 34 → ℕ := ![120, 0, 4, 0, 10, 10, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 30, 0, 2, 0, 2, 0, 0, 2]

/-- The values of the source 33. -/
def val33 : Fin 34 → GoldenInt := ![gi 480 0, gi 0 0, gi 0 0, gi 0 0, gi 10 10, gi (20) (-10), gi 0 0, gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 4 0, gi (-60) (0), gi 0 0, gi (0) (-2), gi 0 0, gi (-2) (2), gi 0 0, gi 0 0, gi (-2) (0)]

/-- The source 33: the product of the matrices `refl` and the permutations on `120` points. -/
noncomputable def src33 : CharSource CoxeterGroupH4 := (msrc_refl).kron (permSource cs perm33 perm33_lift)

theorem fix33_0 : (List.finRange 120).countP (fun x => decide (((words 0).map perm33).prod x = x)) =
    fix33 0 := by
  decide +kernel

theorem fix33_1 : (List.finRange 120).countP (fun x => decide (((words 1).map perm33).prod x = x)) =
    fix33 1 := by
  decide +kernel

theorem fix33_2 : (List.finRange 120).countP (fun x => decide (((words 2).map perm33).prod x = x)) =
    fix33 2 := by
  decide +kernel

theorem fix33_3 : (List.finRange 120).countP (fun x => decide (((words 3).map perm33).prod x = x)) =
    fix33 3 := by
  decide +kernel

theorem fix33_4 : (List.finRange 120).countP (fun x => decide (((words 4).map perm33).prod x = x)) =
    fix33 4 := by
  decide +kernel

theorem fix33_5 : (List.finRange 120).countP (fun x => decide (((words 5).map perm33).prod x = x)) =
    fix33 5 := by
  decide +kernel

theorem fix33_6 : (List.finRange 120).countP (fun x => decide (((words 6).map perm33).prod x = x)) =
    fix33 6 := by
  decide +kernel

theorem fix33_7 : (List.finRange 120).countP (fun x => decide (((words 7).map perm33).prod x = x)) =
    fix33 7 := by
  decide +kernel

theorem fix33_8 : (List.finRange 120).countP (fun x => decide (((words 8).map perm33).prod x = x)) =
    fix33 8 := by
  decide +kernel

theorem fix33_9 : (List.finRange 120).countP (fun x => decide (((words 9).map perm33).prod x = x)) =
    fix33 9 := by
  decide +kernel

theorem fix33_10 : (List.finRange 120).countP (fun x => decide (((words 10).map perm33).prod x = x)) =
    fix33 10 := by
  decide +kernel

theorem fix33_11 : (List.finRange 120).countP (fun x => decide (((words 11).map perm33).prod x = x)) =
    fix33 11 := by
  decide +kernel

theorem fix33_12 : (List.finRange 120).countP (fun x => decide (((words 12).map perm33).prod x = x)) =
    fix33 12 := by
  decide +kernel

theorem fix33_13 : (List.finRange 120).countP (fun x => decide (((words 13).map perm33).prod x = x)) =
    fix33 13 := by
  decide +kernel

theorem fix33_14 : (List.finRange 120).countP (fun x => decide (((words 14).map perm33).prod x = x)) =
    fix33 14 := by
  decide +kernel

theorem fix33_15 : (List.finRange 120).countP (fun x => decide (((words 15).map perm33).prod x = x)) =
    fix33 15 := by
  decide +kernel

theorem fix33_16 : (List.finRange 120).countP (fun x => decide (((words 16).map perm33).prod x = x)) =
    fix33 16 := by
  decide +kernel

theorem fix33_17 : (List.finRange 120).countP (fun x => decide (((words 17).map perm33).prod x = x)) =
    fix33 17 := by
  decide +kernel

theorem fix33_18 : (List.finRange 120).countP (fun x => decide (((words 18).map perm33).prod x = x)) =
    fix33 18 := by
  decide +kernel

theorem fix33_19 : (List.finRange 120).countP (fun x => decide (((words 19).map perm33).prod x = x)) =
    fix33 19 := by
  decide +kernel

theorem fix33_20 : (List.finRange 120).countP (fun x => decide (((words 20).map perm33).prod x = x)) =
    fix33 20 := by
  decide +kernel

theorem fix33_21 : (List.finRange 120).countP (fun x => decide (((words 21).map perm33).prod x = x)) =
    fix33 21 := by
  decide +kernel

theorem fix33_22 : (List.finRange 120).countP (fun x => decide (((words 22).map perm33).prod x = x)) =
    fix33 22 := by
  decide +kernel

theorem fix33_23 : (List.finRange 120).countP (fun x => decide (((words 23).map perm33).prod x = x)) =
    fix33 23 := by
  decide +kernel

theorem fix33_24 : (List.finRange 120).countP (fun x => decide (((words 24).map perm33).prod x = x)) =
    fix33 24 := by
  decide +kernel

theorem fix33_25 : (List.finRange 120).countP (fun x => decide (((words 25).map perm33).prod x = x)) =
    fix33 25 := by
  decide +kernel

theorem fix33_26 : (List.finRange 120).countP (fun x => decide (((words 26).map perm33).prod x = x)) =
    fix33 26 := by
  decide +kernel

theorem fix33_27 : (List.finRange 120).countP (fun x => decide (((words 27).map perm33).prod x = x)) =
    fix33 27 := by
  decide +kernel

theorem fix33_28 : (List.finRange 120).countP (fun x => decide (((words 28).map perm33).prod x = x)) =
    fix33 28 := by
  decide +kernel

theorem fix33_29 : (List.finRange 120).countP (fun x => decide (((words 29).map perm33).prod x = x)) =
    fix33 29 := by
  decide +kernel

theorem fix33_30 : (List.finRange 120).countP (fun x => decide (((words 30).map perm33).prod x = x)) =
    fix33 30 := by
  decide +kernel

theorem fix33_31 : (List.finRange 120).countP (fun x => decide (((words 31).map perm33).prod x = x)) =
    fix33 31 := by
  decide +kernel

theorem fix33_32 : (List.finRange 120).countP (fun x => decide (((words 32).map perm33).prod x = x)) =
    fix33 32 := by
  decide +kernel

theorem fix33_33 : (List.finRange 120).countP (fun x => decide (((words 33).map perm33).prod x = x)) =
    fix33 33 := by
  decide +kernel

theorem fix33_eq (c : Fin 34) :
    (List.finRange 120).countP (fun x => decide (((words c).map perm33).prod x = x)) = fix33 c := by
  fin_cases c
  · exact fix33_0
  · exact fix33_1
  · exact fix33_2
  · exact fix33_3
  · exact fix33_4
  · exact fix33_5
  · exact fix33_6
  · exact fix33_7
  · exact fix33_8
  · exact fix33_9
  · exact fix33_10
  · exact fix33_11
  · exact fix33_12
  · exact fix33_13
  · exact fix33_14
  · exact fix33_15
  · exact fix33_16
  · exact fix33_17
  · exact fix33_18
  · exact fix33_19
  · exact fix33_20
  · exact fix33_21
  · exact fix33_22
  · exact fix33_23
  · exact fix33_24
  · exact fix33_25
  · exact fix33_26
  · exact fix33_27
  · exact fix33_28
  · exact fix33_29
  · exact fix33_30
  · exact fix33_31
  · exact fix33_32
  · exact fix33_33

theorem src33_val (c : Fin 34) : (src33).character (rep c) = GoldenInt.toComplex (val33 c) := by
  rw [src33, CharSource.character_kron, msrc_refl_val, rep,
    permSource_character_eq cs GoldenInt.toComplex perm33 perm33_lift words fix33 fix33_eq c, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The sources. -/
noncomputable def src : Fin 34 → CharSource CoxeterGroupH4 :=
  ![src0, src1, src2, src3, src4, src5, src6, src7, src8, src9, src10, src11, src12, src13, src14,
    src15, src16, src17, src18, src19, src20, src21, src22, src23, src24, src25, src26, src27, src28,
    src29, src30, src31, src32, src33]

/-- The values of the sources at the class representatives. -/
def val : Fin 34 → Fin 34 → GoldenInt :=
  ![val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, val13, val14,
    val15, val16, val17, val18, val19, val20, val21, val22, val23, val24, val25, val26, val27, val28,
    val29, val30, val31, val32, val33]

theorem src_val (t : Fin 34) (c : Fin 34) : (src t).character (rep c) = GoldenInt.toComplex (val t c) := by
  fin_cases t
  · exact src0_val c
  · exact src1_val c
  · exact src2_val c
  · exact src3_val c
  · exact src4_val c
  · exact src5_val c
  · exact src6_val c
  · exact src7_val c
  · exact src8_val c
  · exact src9_val c
  · exact src10_val c
  · exact src11_val c
  · exact src12_val c
  · exact src13_val c
  · exact src14_val c
  · exact src15_val c
  · exact src16_val c
  · exact src17_val c
  · exact src18_val c
  · exact src19_val c
  · exact src20_val c
  · exact src21_val c
  · exact src22_val c
  · exact src23_val c
  · exact src24_val c
  · exact src25_val c
  · exact src26_val c
  · exact src27_val c
  · exact src28_val c
  · exact src29_val c
  · exact src30_val c
  · exact src31_val c
  · exact src32_val c
  · exact src33_val c

/-- The irreducible characters as integer combinations of the sources. -/
def coeff : Fin 34 → Fin 34 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
    ![1, 12, 1, (-1), (-6), (-4), 1, 1, (-8), (-8), 0, (-2), 0, (-2), 1, (-1), 2, (-3), 0, 1, 1, 0, 2, 2, 1, 1, 1, 0, 1, 0, 0, 0, 1, (-1)],
    ![(-2), (-10), (-1), 1, 6, 4, (-1), (-1), 7, 7, 1, 2, 0, 2, (-1), 1, (-2), 2, 0, (-1), (-1), 0, (-1), (-2), (-1), (-1), (-1), 0, (-1), 0, 0, 0, (-1), 1],
    ![(-2), (-8), (-1), 1, 5, 4, (-1), (-1), 6, 5, 1, 3, 0, 2, (-1), 1, (-2), 2, 0, (-1), (-1), 0, (-2), (-2), (-2), (-1), (-1), 0, (-1), 0, 0, 1, (-1), 1],
    ![3, 6, 1, (-1), (-5), (-4), 1, 1, (-5), (-4), (-2), (-4), 0, (-2), 1, (-1), 2, (-2), 1, 1, 1, 0, 2, 2, 2, 1, 1, 0, 1, 0, 0, (-1), 1, (-1)],
    ![0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, (-4), (-1), (-1), 0, 0, 1, 1, 2, 2, (-2), (-1), (-1), (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, (-1), 0, 0, 0],
    ![0, 0, (-1), (-1), 0, 0, (-1), (-1), 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, (-2), 0, 0, 0, 0, 0, 0, 0, (-1), 2, (-1), 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
    ![1, (-2), 0, 0, 0, 0, 0, 0, 1, 1, (-1), (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, (-1), (-2), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, (-2), (-1), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, (-1), (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0],
    ![0, 0, (-1), (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, (-1), (-3), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, (-3), (-1), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-2), 4, 0, 0, 0, 0, (-1), (-1), (-2), (-2), 2, 1, 1, 1, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, (-1), 1, (-1), 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0]]

/-- The irreducible characters at the class representatives. -/
def table : Fin 34 → Fin 34 → GoldenInt :=
  ![![gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0],
    ![gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0)],
    ![gi 4 0, gi (-4) (0), gi 0 0, gi (-1) (-1), gi 1 1, gi (2) (-1), gi (-2) (1), gi 1 0, gi (-1) (0), gi 0 0, gi (0) (-2), gi 0 2, gi (2) (-2), gi (-2) (2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi (-2) (0), gi 2 0, gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi 0 0, gi (-1) (0), gi 1 0],
    ![gi 4 0, gi (-4) (0), gi 0 0, gi (-2) (1), gi (2) (-1), gi 1 1, gi (-1) (-1), gi 1 0, gi (-1) (0), gi 0 0, gi (-2) (2), gi (2) (-2), gi 0 2, gi (0) (-2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi (-2) (0), gi 2 0, gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi 0 0, gi (-1) (0), gi 1 0],
    ![gi 4 0, gi (-4) (0), gi 0 0, gi (-1) (-1), gi 1 1, gi (2) (-1), gi (-2) (1), gi 1 0, gi (-1) (0), gi 0 0, gi (0) (-2), gi 0 2, gi (2) (-2), gi (-2) (2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi 2 0, gi (-2) (0), gi 0 1, gi (0) (-1), gi (1) (-1), gi (-1) (1), gi 0 0, gi 1 0, gi (-1) (0)],
    ![gi 4 0, gi (-4) (0), gi 0 0, gi (-2) (1), gi (2) (-1), gi 1 1, gi (-1) (-1), gi 1 0, gi (-1) (0), gi 0 0, gi (-2) (2), gi (2) (-2), gi 0 2, gi (0) (-2), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi 2 0, gi (-2) (0), gi (1) (-1), gi (-1) (1), gi 0 1, gi (0) (-1), gi 0 0, gi 1 0, gi (-1) (0)],
    ![gi 6 0, gi 6 0, gi (-2) (0), gi 0 2, gi 0 2, gi (2) (-2), gi (2) (-2), gi 0 0, gi 0 0, gi 2 0, gi 3 1, gi 3 1, gi (4) (-1), gi (4) (-1), gi 3 0, gi 3 0, gi (-1) (1), gi (0) (-1), gi (-1) (0), gi 1 0, gi 1 0, gi 0 1, gi 0 1, gi (1) (-1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 6 0, gi 6 0, gi (-2) (0), gi (2) (-2), gi (2) (-2), gi 0 2, gi 0 2, gi 0 0, gi 0 0, gi 2 0, gi (4) (-1), gi (4) (-1), gi 3 1, gi 3 1, gi 3 0, gi 3 0, gi (0) (-1), gi (-1) (1), gi (-1) (0), gi 1 0, gi 1 0, gi (1) (-1), gi (1) (-1), gi 0 1, gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 8 0, gi 8 0, gi 0 0, gi (-2) (0), gi (-2) (0), gi (-2) (0), gi (-2) (0), gi 2 0, gi 2 0, gi 4 0, gi 3 0, gi 3 0, gi 3 0, gi 3 0, gi 5 0, gi 5 0, gi (-1) (0), gi (-1) (0), gi 1 0, gi (-2) (0), gi (-2) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 8 0, gi (-8) (0), gi 0 0, gi 2 0, gi (-2) (0), gi (-2) (0), gi 2 0, gi 2 0, gi (-2) (0), gi 0 0, gi (-2) (0), gi 2 0, gi 2 0, gi (-2) (0), gi (-4) (0), gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 3 0, gi (-3) (0), gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 9 0, gi 9 0, gi 1 0, gi (2) (-1), gi (2) (-1), gi 1 1, gi 1 1, gi 0 0, gi 0 0, gi (-3) (0), gi (3) (-3), gi (3) (-3), gi 0 3, gi 0 3, gi 0 0, gi 0 0, gi (-1) (1), gi (0) (-1), gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-3) (0), gi (-3) (0), gi (-1) (1), gi (-1) (1), gi (0) (-1), gi (0) (-1), gi 1 0, gi 0 0, gi 0 0],
    ![gi 9 0, gi 9 0, gi 1 0, gi 1 1, gi 1 1, gi (2) (-1), gi (2) (-1), gi 0 0, gi 0 0, gi (-3) (0), gi 0 3, gi 0 3, gi (3) (-3), gi (3) (-3), gi 0 0, gi 0 0, gi (0) (-1), gi (-1) (1), gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-3) (0), gi (-3) (0), gi (0) (-1), gi (0) (-1), gi (-1) (1), gi (-1) (1), gi 1 0, gi 0 0, gi 0 0],
    ![gi 9 0, gi 9 0, gi 1 0, gi (2) (-1), gi (2) (-1), gi 1 1, gi 1 1, gi 0 0, gi 0 0, gi (-3) (0), gi (3) (-3), gi (3) (-3), gi 0 3, gi 0 3, gi 0 0, gi 0 0, gi (-1) (1), gi (0) (-1), gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 3 0, gi 3 0, gi (1) (-1), gi (1) (-1), gi 0 1, gi 0 1, gi (-1) (0), gi 0 0, gi 0 0],
    ![gi 9 0, gi 9 0, gi 1 0, gi 1 1, gi 1 1, gi (2) (-1), gi (2) (-1), gi 0 0, gi 0 0, gi (-3) (0), gi 0 3, gi 0 3, gi (3) (-3), gi (3) (-3), gi 0 0, gi 0 0, gi (0) (-1), gi (-1) (1), gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 3 0, gi 3 0, gi 0 1, gi 0 1, gi (1) (-1), gi (1) (-1), gi (-1) (0), gi 0 0, gi 0 0],
    ![gi 10 0, gi 10 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi (-2) (0), gi 6 0, gi 5 0, gi 5 0, gi 5 0, gi 5 0, gi 4 0, gi 4 0, gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 16 0, gi 16 0, gi 0 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi (-4) (0), gi (-4) (0), gi (-4) (0), gi (-4) (0), gi 4 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-4) (0), gi (-4) (0), gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi (-1) (0), gi (-1) (0)],
    ![gi 16 0, gi 16 0, gi 0 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi (-4) (0), gi (-4) (0), gi (-4) (0), gi (-4) (0), gi 4 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi 4 0, gi 4 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0), gi 0 0, gi 1 0, gi 1 0],
    ![gi 16 0, gi (-16) (0), gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi (-4) (0), gi 4 0, gi 4 0, gi (-4) (0), gi 4 0, gi (-4) (0), gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi (-4) (0), gi 4 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi 0 0, gi 1 0, gi (-1) (0)],
    ![gi 16 0, gi (-16) (0), gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi (-4) (0), gi 4 0, gi 4 0, gi (-4) (0), gi 4 0, gi (-4) (0), gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 4 0, gi (-4) (0), gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi (-1) (0), gi 1 0],
    ![gi 16 0, gi (-16) (0), gi 0 0, gi (-2) (2), gi (2) (-2), gi 0 2, gi (0) (-2), gi (-2) (0), gi 2 0, gi 0 0, gi (-6) (4), gi (6) (-4), gi 2 4, gi (-2) (-4), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi (0) (-1), gi 0 1, gi (-1) (1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 16 0, gi (-16) (0), gi 0 0, gi (0) (-2), gi 0 2, gi (2) (-2), gi (-2) (2), gi (-2) (0), gi 2 0, gi 0 0, gi (-2) (-4), gi 2 4, gi (6) (-4), gi (-6) (4), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi (-1) (1), gi (1) (-1), gi (0) (-1), gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 18 0, gi 18 0, gi 2 0, gi (-2) (0), gi (-2) (0), gi (-2) (0), gi (-2) (0), gi 0 0, gi 0 0, gi (-6) (0), gi 3 0, gi 3 0, gi 3 0, gi 3 0, gi 0 0, gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 3 0, gi 3 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 24 0, gi 24 0, gi 0 0, gi (0) (-2), gi (0) (-2), gi (-2) (2), gi (-2) (2), gi 0 0, gi 0 0, gi (-4) (0), gi (-3) (4), gi (-3) (4), gi (1) (-4), gi (1) (-4), gi 3 0, gi 3 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi 0 1, gi 0 1, gi (1) (-1), gi (1) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 24 0, gi 24 0, gi 0 0, gi (-2) (2), gi (-2) (2), gi (0) (-2), gi (0) (-2), gi 0 0, gi 0 0, gi (-4) (0), gi (1) (-4), gi (1) (-4), gi (-3) (4), gi (-3) (4), gi 3 0, gi 3 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (1) (-1), gi (1) (-1), gi 0 1, gi 0 1, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 24 0, gi (-24) (0), gi 0 0, gi 0 2, gi (0) (-2), gi (-2) (2), gi (2) (-2), gi 0 0, gi 0 0, gi 0 0, gi (2) (-6), gi (-2) (6), gi (4) (-6), gi (-4) (6), gi (-6) (0), gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 24 0, gi (-24) (0), gi 0 0, gi (2) (-2), gi (-2) (2), gi (0) (-2), gi 0 2, gi 0 0, gi 0 0, gi 0 0, gi (-4) (6), gi (4) (-6), gi (-2) (6), gi (2) (-6), gi (-6) (0), gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 25 0, gi 25 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-5) (0), gi (-5) (0), gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-5) (0), gi (-5) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-1) (0), gi 1 0, gi 1 0],
    ![gi 25 0, gi 25 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-5) (0), gi (-5) (0), gi 0 0, gi 0 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 5 0, gi 5 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi (-1) (0)],
    ![gi 30 0, gi 30 0, gi (-2) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 0 5, gi 0 5, gi (5) (-5), gi (5) (-5), gi (-3) (0), gi (-3) (0), gi 0 1, gi (1) (-1), gi 1 0, gi 0 0, gi 0 0, gi (0) (-1), gi (0) (-1), gi (-1) (1), gi (-1) (1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 30 0, gi 30 0, gi (-2) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi (5) (-5), gi (5) (-5), gi 0 5, gi 0 5, gi (-3) (0), gi (-3) (0), gi (1) (-1), gi 0 1, gi 1 0, gi 0 0, gi 0 0, gi (-1) (1), gi (-1) (1), gi (0) (-1), gi (0) (-1), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 36 0, gi (-36) (0), gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi (-6) (0), gi (-6) (0), gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-6) (0), gi 6 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0],
    ![gi 36 0, gi (-36) (0), gi 0 0, gi (-1) (0), gi 1 0, gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi (-6) (0), gi (-6) (0), gi 6 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 6 0, gi (-6) (0), gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 40 0, gi 40 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi (-2) (0), gi 4 0, gi (-5) (0), gi (-5) (0), gi (-5) (0), gi (-5) (0), gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi 1 0, gi 0 0, gi 0 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0],
    ![gi 48 0, gi (-48) (0), gi 0 0, gi 2 0, gi (-2) (0), gi (-2) (0), gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi 2 0, gi (-2) (0), gi 6 0, gi (-6) (0), gi 0 0, gi 0 0, gi 0 0, gi (-2) (0), gi 2 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 1 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]]

/-- The degrees of the irreducible characters. -/
def degrees : Fin 34 → ℕ := ![1, 1, 4, 4, 4, 4, 6, 6, 8, 8, 9, 9, 9, 9, 10, 16, 16, 16, 16, 16, 16, 18, 24, 24, 24, 24, 25, 25, 30, 30, 36, 36, 40, 48]

theorem table_eq_0 : ∀ c, table 0 c = ∑ t, (coeff 0 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_1 : ∀ c, table 1 c = ∑ t, (coeff 1 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_2 : ∀ c, table 2 c = ∑ t, (coeff 2 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_3 : ∀ c, table 3 c = ∑ t, (coeff 3 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_4 : ∀ c, table 4 c = ∑ t, (coeff 4 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_5 : ∀ c, table 5 c = ∑ t, (coeff 5 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_6 : ∀ c, table 6 c = ∑ t, (coeff 6 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_7 : ∀ c, table 7 c = ∑ t, (coeff 7 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_8 : ∀ c, table 8 c = ∑ t, (coeff 8 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_9 : ∀ c, table 9 c = ∑ t, (coeff 9 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_10 : ∀ c, table 10 c = ∑ t, (coeff 10 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_11 : ∀ c, table 11 c = ∑ t, (coeff 11 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_12 : ∀ c, table 12 c = ∑ t, (coeff 12 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_13 : ∀ c, table 13 c = ∑ t, (coeff 13 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_14 : ∀ c, table 14 c = ∑ t, (coeff 14 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_15 : ∀ c, table 15 c = ∑ t, (coeff 15 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_16 : ∀ c, table 16 c = ∑ t, (coeff 16 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_17 : ∀ c, table 17 c = ∑ t, (coeff 17 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_18 : ∀ c, table 18 c = ∑ t, (coeff 18 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_19 : ∀ c, table 19 c = ∑ t, (coeff 19 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_20 : ∀ c, table 20 c = ∑ t, (coeff 20 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_21 : ∀ c, table 21 c = ∑ t, (coeff 21 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_22 : ∀ c, table 22 c = ∑ t, (coeff 22 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_23 : ∀ c, table 23 c = ∑ t, (coeff 23 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_24 : ∀ c, table 24 c = ∑ t, (coeff 24 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_25 : ∀ c, table 25 c = ∑ t, (coeff 25 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_26 : ∀ c, table 26 c = ∑ t, (coeff 26 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_27 : ∀ c, table 27 c = ∑ t, (coeff 27 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_28 : ∀ c, table 28 c = ∑ t, (coeff 28 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_29 : ∀ c, table 29 c = ∑ t, (coeff 29 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_30 : ∀ c, table 30 c = ∑ t, (coeff 30 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_31 : ∀ c, table 31 c = ∑ t, (coeff 31 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_32 : ∀ c, table 32 c = ∑ t, (coeff 32 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq_33 : ∀ c, table 33 c = ∑ t, (coeff 33 t : GoldenInt) * val t c := by
  decide +kernel

theorem table_eq : ∀ j c, table j c = ∑ t, (coeff j t : GoldenInt) * val t c := by
  intro j
  fin_cases j
  · exact table_eq_0
  · exact table_eq_1
  · exact table_eq_2
  · exact table_eq_3
  · exact table_eq_4
  · exact table_eq_5
  · exact table_eq_6
  · exact table_eq_7
  · exact table_eq_8
  · exact table_eq_9
  · exact table_eq_10
  · exact table_eq_11
  · exact table_eq_12
  · exact table_eq_13
  · exact table_eq_14
  · exact table_eq_15
  · exact table_eq_16
  · exact table_eq_17
  · exact table_eq_18
  · exact table_eq_19
  · exact table_eq_20
  · exact table_eq_21
  · exact table_eq_22
  · exact table_eq_23
  · exact table_eq_24
  · exact table_eq_25
  · exact table_eq_26
  · exact table_eq_27
  · exact table_eq_28
  · exact table_eq_29
  · exact table_eq_30
  · exact table_eq_31
  · exact table_eq_32
  · exact table_eq_33

theorem table_orth_0 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 0 c * table j c) =
    if (0 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_1 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 1 c * table j c) =
    if (1 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_2 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 2 c * table j c) =
    if (2 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_3 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 3 c * table j c) =
    if (3 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_4 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 4 c * table j c) =
    if (4 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_5 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 5 c * table j c) =
    if (5 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_6 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 6 c * table j c) =
    if (6 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_7 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 7 c * table j c) =
    if (7 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_8 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 8 c * table j c) =
    if (8 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_9 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 9 c * table j c) =
    if (9 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_10 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 10 c * table j c) =
    if (10 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_11 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 11 c * table j c) =
    if (11 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_12 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 12 c * table j c) =
    if (12 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_13 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 13 c * table j c) =
    if (13 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_14 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 14 c * table j c) =
    if (14 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_15 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 15 c * table j c) =
    if (15 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_16 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 16 c * table j c) =
    if (16 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_17 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 17 c * table j c) =
    if (17 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_18 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 18 c * table j c) =
    if (18 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_19 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 19 c * table j c) =
    if (19 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_20 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 20 c * table j c) =
    if (20 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_21 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 21 c * table j c) =
    if (21 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_22 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 22 c * table j c) =
    if (22 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_23 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 23 c * table j c) =
    if (23 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_24 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 24 c * table j c) =
    if (24 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_25 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 25 c * table j c) =
    if (25 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_26 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 26 c * table j c) =
    if (26 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_27 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 27 c * table j c) =
    if (27 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_28 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 28 c * table j c) =
    if (28 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_29 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 29 c * table j c) =
    if (29 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_30 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 30 c * table j c) =
    if (30 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_31 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 31 c * table j c) =
    if (31 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_32 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 32 c * table j c) =
    if (32 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth_33 : ∀ j, ∑ c, (sizes c : GoldenInt) * (table 33 c * table j c) =
    if (33 : Fin 34) = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_orth : ∀ i j, ∑ c, (sizes c : GoldenInt) * (table i c * table j c) =
    if i = j then ((14400 : ℕ) : GoldenInt) else 0 := by
  intro i
  fin_cases i
  · exact table_orth_0
  · exact table_orth_1
  · exact table_orth_2
  · exact table_orth_3
  · exact table_orth_4
  · exact table_orth_5
  · exact table_orth_6
  · exact table_orth_7
  · exact table_orth_8
  · exact table_orth_9
  · exact table_orth_10
  · exact table_orth_11
  · exact table_orth_12
  · exact table_orth_13
  · exact table_orth_14
  · exact table_orth_15
  · exact table_orth_16
  · exact table_orth_17
  · exact table_orth_18
  · exact table_orth_19
  · exact table_orth_20
  · exact table_orth_21
  · exact table_orth_22
  · exact table_orth_23
  · exact table_orth_24
  · exact table_orth_25
  · exact table_orth_26
  · exact table_orth_27
  · exact table_orth_28
  · exact table_orth_29
  · exact table_orth_30
  · exact table_orth_31
  · exact table_orth_32
  · exact table_orth_33

theorem table_deg : ∀ j, table j 0 = degrees j := by
  decide +kernel

theorem degrees_sq : ∑ j, degrees j ^ 2 = 14400 := by
  decide +kernel

theorem degrees_eq : Multiset.map degrees Finset.univ.val =
    Multiset.replicate 2 1 + Multiset.replicate 4 4 + Multiset.replicate 2 6 + Multiset.replicate 2 8 + Multiset.replicate 4 9 + Multiset.replicate 1 10 + Multiset.replicate 6 16 + Multiset.replicate 1 18 + Multiset.replicate 4 24 + Multiset.replicate 2 25 + Multiset.replicate 2 30 + Multiset.replicate 2 36 + Multiset.replicate 1 40 + Multiset.replicate 1 48 := by
  decide +kernel

end Catalogue.CoxeterGroupH4.CharacterCertificate

namespace Catalogue.CoxeterGroupH4

open OpenTanuki.RepresentationTheory CharacterCertificate

attribute [local instance] CharacterCertificate.fintypeInst

/-- The Coxeter group `W(H_4)` of order `14400` has `34` conjugacy classes, and its irreducible
complex characters have the degrees `1` (twice), `4` (4 times), `6` (twice), `8` (twice), `9` (4
times), `10` (once), `16` (6 times), `18` (once), `24` (4 times), `25` (twice), `30` (twice),
`36` (twice), `40` (once), and `48` (once). -/
theorem characterData : CharacterData CoxeterGroupH4 34
    (Multiset.replicate 2 1 + Multiset.replicate 4 4 + Multiset.replicate 2 6 +
      Multiset.replicate 2 8 + Multiset.replicate 4 9 + Multiset.replicate 1 10 +
      Multiset.replicate 6 16 + Multiset.replicate 1 18 + Multiset.replicate 4 24 +
      Multiset.replicate 2 25 + Multiset.replicate 2 30 + Multiset.replicate 2 36 +
      Multiset.replicate 1 40 + Multiset.replicate 1 48) := by
  have hcard := classSum.1
  have h := CharacterData.of_table GoldenInt.toComplex GoldenInt.star_toComplex src rep sizes classSum.2 val src_val coeff table
    table_eq (by rw [hcard]; exact table_orth) 0 rfl degrees table_deg (by rw [hcard]; exact degrees_sq)
  rwa [degrees_eq] at h

end Catalogue.CoxeterGroupH4
