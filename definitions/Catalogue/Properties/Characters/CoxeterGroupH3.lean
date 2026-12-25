import Catalogue.Properties.CoxeterGroupH3
import Catalogue.Properties.Support.CoxeterTablesH4
import OpenTanuki.RepresentationTheory.CoxeterSources
import OpenTanuki.RepresentationTheory.GoldenIntegers

/-! The complex characters of the Coxeter group `W(H_3)` of record O000726. The group has order
`120` and `10` conjugacy classes, and its irreducible complex characters are 2 of degree 1, 4 of
degree 3, 2 of degree 4, and 2 of degree 5.

The proof is a certificate checked by computation in the kernel (`CharacterData.of_table`). The `10`
classes are given by representatives `s_{a_1} ⋯ s_{a_l}` and certified sizes: each class is listed
as a tree under conjugation by the simple reflections, in chunks of a stack program run on codes of
the permutations of the faithful representation `perm`, and the images of a few base points show
that the `120` listed elements are distinct, so they exhaust the group
(`ClassCover.Config.classSum`). The characters are integer combinations of `10` sources: permutation
representations on the cosets of subgroups, the geometric representation of the simple reflections,
its Galois conjugate, and their products. Their values at the class representatives lie in the ring
`ℤ[φ]` of the golden ratio, embedded in the real numbers, and the combinations satisfy the
orthogonality relations with the certified class sizes, have natural numbers as degrees, and have
squared degrees adding up to `120`. -/

namespace Catalogue.CoxeterGroupH3.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives `s_{a_1} ⋯ s_{a_l}`, given by the words `a_1 ⋯ a_l` of the
simple reflections, numbered from `0`. -/
def words : Fin 10 → List (Fin 3) :=
  ![[], [0], [2, 1], [2, 1, 2, 1], [2, 0], [1, 0], [2, 1, 0], [2, 1, 2, 1, 0],
    [2, 1, 2, 0, 1, 2, 0, 1, 0], [2, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0]]

/-- The sizes of the conjugacy classes of the representatives. -/
def sizes : Fin 10 → ℕ := ![1, 15, 12, 12, 15, 20, 12, 20, 12, 1]

/-- The codes of the permutations of the simple reflections on the `12` points, with `4`-bit
fields, the points of their inverses, and the base points whose images separate the elements. -/
def cfg : Config where
  b := 4
  r := 3
  gc := [188671055966721, 204129164280096, 205098990314256]
  gp := [[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 11, 10], [0, 2, 1, 4, 3, 5, 6, 8, 7, 10, 9, 11], [0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]]
  bp := [0, 1, 2]
  w := 12

/-- The codes of the permutations of the class representatives. -/
noncomputable def roots (c : Fin 10) : ℕ := cfg.wordCode 12 (words c)

/-- The chunks of the conjugation trees of the classes, part 1. -/
def chunks0 : List (Chunk 10) :=
  [⟨1, [], 14, 3329415967180112615710721, 268337341487502554174513337940479464984245118828562⟩, ⟨2, [], 11, 8324059566812168256, 2831932038077637312382386032268097576979⟩, ⟨3, [], 11, 8324059566812168256, 3944778308754988261755482259246513934920⟩, ⟨4, [], 14, 3329415967180112615710721, 272721959297894065395941991366339850483015575818306⟩, ⟨5, [], 19, 6185986687986746317697372393600, 308955633135155847404363466996864604961854505147205004474130465439777⟩, ⟨6, [], 11, 16141244113231048832, 3216167911847314452573566213904199258148⟩, ⟨7, [], 19, 6179820288092625211354007994432, 312852162548616078980072685135197569214018263413973681017718028251206⟩, ⟨8, [], 11, 16141244113231048832, 3967373558524660322581841430626206786455⟩]

end Catalogue.CoxeterGroupH3.CharacterCertificate

namespace Catalogue.CoxeterGroupH3.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

/-- The class representatives. -/
def rep (c : Fin 10) : CoxeterGroupH3 := cs.wordProd (words c)

theorem gc_eq : ∀ a : Fin 3, cfg.gc.getD a 0 = permCode cfg.b (perm (cs.simple a)) := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem gp_eq : ∀ a : Fin 3, cfg.gp.getD a [] = permVals (perm (cs.simple a))⁻¹ := by
  intro a
  rw [perm_s]
  revert a
  decide +kernel

theorem roots_eq (c : Fin 10) : roots c = permCode cfg.b (perm (rep c)) := by
  rw [roots, rep, CoxeterSystem.wordProd]
  exact Config.wordCode_eq (C := cfg) (φ := perm) (gens := cs.simple) (by decide) gc_eq (words c)

end Catalogue.CoxeterGroupH3.CharacterCertificate

namespace Catalogue.CoxeterGroupH3.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

theorem chunks0_ok : ∀ ch ∈ chunks0, cfg.chunkOK roots ch = true := by
  decide +kernel

/-- All chunks of the conjugation trees. -/
def chunks : List (Chunk 10) := chunks0

theorem chunks_ok : ∀ ch ∈ chunks, cfg.chunkOK roots ch = true := chunks0_ok

theorem final_ok : cfg.finalOK roots chunks 120 = true := by
  decide +kernel

theorem sizes_eq : ∀ c : Fin 10,
    1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum = sizes c := by
  decide +kernel

theorem total_eq : 10 + (chunks.map Chunk.len).sum = 120 := by
  decide +kernel

end Catalogue.CoxeterGroupH3.CharacterCertificate

namespace Catalogue.CoxeterGroupH3.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover

local notation "gi" => GoldenInt.mk

/-- A finite enumeration of `CoxeterGroupH3`, used for the sums over the group. -/
@[instance_reducible] noncomputable def fintypeInst : Fintype CoxeterGroupH3 := Fintype.ofFinite _

attribute [local instance] fintypeInst

/-- Every class function is a sum over the class representatives weighted by the class sizes, and
the group has order `120`. -/
theorem classSum : Fintype.card CoxeterGroupH3 = 120 ∧ ∀ f : CoxeterGroupH3 → ℂ, (∀ g x, f (x * g * x⁻¹) = f g) →
    ∑ g, f g = ∑ c, (sizes c : ℂ) * f (rep c) := by
  have hcard : Fintype.card CoxeterGroupH3 ≤ 10 + (chunks.map Chunk.len).sum := by
    rw [total_eq, ← Nat.card_eq_fintype_card]
    exact finite_and_card_le.2
  have hb : 12 ≤ 2 ^ cfg.b := by decide
  have hr : 0 < cfg.r := by decide
  have h0 := Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 120 chunks_ok final_ok
    hcard (fun _ => (0 : ℂ)) (fun _ _ => rfl)
  refine ⟨h0.1.trans total_eq, fun f hf => ?_⟩
  rw [(Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 120 chunks_ok final_ok
    hcard f hf).2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sizes_eq, nsmul_eq_mul]

/-- The permutations of the simple reflections on the `1` cosets of a subgroup. -/
def perm0 : Fin 3 → Equiv.Perm (Fin 1) :=
  ![permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel),
    permOfCode 1 1 0 0 (by decide +kernel)]

theorem perm0_lift : CoxeterMatrix.H₃.IsLiftable perm0 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 0. -/
def val0 : Fin 10 → GoldenInt := ![gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0]

/-- The fixed points of the class representatives in the source 0. -/
def fix0 : Fin 10 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The source 0: the permutation representation on `1` points. -/
noncomputable def src0 : CharSource CoxeterGroupH3 := permSource cs perm0 perm0_lift

theorem src0_val (c : Fin 10) : (src0).character (rep c) = GoldenInt.toComplex (val0 c) := by
  rw [src0, rep, permSource_character_eq cs GoldenInt.toComplex perm0 perm0_lift words fix0 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm1 : Fin 3 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm1_lift : CoxeterMatrix.H₃.IsLiftable perm1 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 1. -/
def val1 : Fin 10 → GoldenInt := ![gi 2 0, gi 0 0, gi 2 0, gi 2 0, gi 2 0, gi 2 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 1. -/
def fix1 : Fin 10 → ℕ := ![2, 0, 2, 2, 2, 2, 0, 0, 0, 0]

/-- The source 1: the permutation representation on `2` points. -/
noncomputable def src1 : CharSource CoxeterGroupH3 := permSource cs perm1 perm1_lift

theorem src1_val (c : Fin 10) : (src1).character (rep c) = GoldenInt.toComplex (val1 c) := by
  rw [src1, rep, permSource_character_eq cs GoldenInt.toComplex perm1 perm1_lift words fix1 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The matrices of the simple reflections in the source `reflc`. -/
def mat_reflc : Fin 3 → Matrix (Fin 3) (Fin 3) GoldenInt :=
  ![!![gi (-1) (0), gi 0 0, gi 0 0; gi 1 0, gi 1 0, gi 0 0; gi 0 0, gi 0 0, gi 1 0],
    !![gi 1 0, gi 1 0, gi 0 0; gi 0 0, gi (-1) (0), gi 0 0; gi 0 0, gi (1) (-1), gi 1 0],
    !![gi 1 0, gi 0 0, gi 0 0; gi 0 0, gi 1 0, gi (1) (-1); gi 0 0, gi 0 0, gi (-1) (0)]]

theorem mat_reflc_lift : CoxeterMatrix.H₃.IsLiftable mat_reflc := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 2. -/
def val2 : Fin 10 → GoldenInt := ![gi 3 0, gi 1 0, gi (1) (-1), gi 0 1, gi (-1) (0), gi 0 0, gi (0) (-1), gi 0 0, gi (-1) (1), gi (-3) (0)]

/-- The source 2: the matrices `reflc`. -/
noncomputable def src2 : CharSource CoxeterGroupH3 := matSource cs GoldenInt.toComplex mat_reflc mat_reflc_lift

theorem src2_val (c : Fin 10) : (src2).character (rep c) = GoldenInt.toComplex (val2 c) :=
  matSource_character_eq cs GoldenInt.toComplex mat_reflc mat_reflc_lift words val2 (by decide +kernel) c

/-- The matrices of the simple reflections in the source `refl`. -/
def mat_refl : Fin 3 → Matrix (Fin 3) (Fin 3) GoldenInt :=
  ![!![gi (-1) (0), gi 0 0, gi 0 0; gi 1 0, gi 1 0, gi 0 0; gi 0 0, gi 0 0, gi 1 0],
    !![gi 1 0, gi 1 0, gi 0 0; gi 0 0, gi (-1) (0), gi 0 0; gi 0 0, gi 0 1, gi 1 0],
    !![gi 1 0, gi 0 0, gi 0 0; gi 0 0, gi 1 0, gi 0 1; gi 0 0, gi 0 0, gi (-1) (0)]]

theorem mat_refl_lift : CoxeterMatrix.H₃.IsLiftable mat_refl := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 3. -/
def val3 : Fin 10 → GoldenInt := ![gi 3 0, gi 1 0, gi 0 1, gi (1) (-1), gi (-1) (0), gi 0 0, gi (-1) (1), gi 0 0, gi (0) (-1), gi (-3) (0)]

/-- The source 3: the matrices `refl`. -/
noncomputable def src3 : CharSource CoxeterGroupH3 := matSource cs GoldenInt.toComplex mat_refl mat_refl_lift

theorem src3_val (c : Fin 10) : (src3).character (rep c) = GoldenInt.toComplex (val3 c) :=
  matSource_character_eq cs GoldenInt.toComplex mat_refl mat_refl_lift words val3 (by decide +kernel) c

/-- The permutations of the simple reflections on the `5` cosets of a subgroup. -/
def perm4 : Fin 3 → Equiv.Perm (Fin 5) :=
  ![permOfCode 3 5 668 668 (by decide +kernel),
    permOfCode 3 5 16922 16922 (by decide +kernel),
    permOfCode 3 5 14465 14465 (by decide +kernel)]

theorem perm4_lift : CoxeterMatrix.H₃.IsLiftable perm4 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 4. -/
def val4 : Fin 10 → GoldenInt := ![gi 5 0, gi 1 0, gi 0 0, gi 0 0, gi 1 0, gi 2 0, gi 0 0, gi 2 0, gi 0 0, gi 5 0]

/-- The fixed points of the class representatives in the source 4. -/
def fix4 : Fin 10 → ℕ := ![5, 1, 0, 0, 1, 2, 0, 2, 0, 5]

/-- The source 4: the permutation representation on `5` points. -/
noncomputable def src4 : CharSource CoxeterGroupH3 := permSource cs perm4 perm4_lift

theorem src4_val (c : Fin 10) : (src4).character (rep c) = GoldenInt.toComplex (val4 c) := by
  rw [src4, rep, permSource_character_eq cs GoldenInt.toComplex perm4 perm4_lift words fix4 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `6` cosets of a subgroup. -/
def perm5 : Fin 3 → Equiv.Perm (Fin 6) :=
  ![permOfCode 3 6 153217 153217 (by decide +kernel),
    permOfCode 3 6 178256 178256 (by decide +kernel),
    permOfCode 3 6 152776 152776 (by decide +kernel)]

theorem perm5_lift : CoxeterMatrix.H₃.IsLiftable perm5 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 5. -/
def val5 : Fin 10 → GoldenInt := ![gi 6 0, gi 2 0, gi 1 0, gi 1 0, gi 2 0, gi 0 0, gi 1 0, gi 0 0, gi 1 0, gi 6 0]

/-- The fixed points of the class representatives in the source 5. -/
def fix5 : Fin 10 → ℕ := ![6, 2, 1, 1, 2, 0, 1, 0, 1, 6]

/-- The source 5: the permutation representation on `6` points. -/
noncomputable def src5 : CharSource CoxeterGroupH3 := permSource cs perm5 perm5_lift

theorem src5_val (c : Fin 10) : (src5).character (rep c) = GoldenInt.toComplex (val5 c) := by
  rw [src5, rep, permSource_character_eq cs GoldenInt.toComplex perm5 perm5_lift words fix5 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm6 : Fin 3 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm6_lift : CoxeterMatrix.H₃.IsLiftable perm6 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 6. -/
def val6 : Fin 10 → GoldenInt := ![gi 6 0, gi 0 0, gi (2) (-2), gi 0 2, gi (-2) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 6: the product of the matrices `reflc` and the permutations on `2` points. -/
noncomputable def src6 : CharSource CoxeterGroupH3 :=
  (matSource cs GoldenInt.toComplex mat_reflc mat_reflc_lift).kron (permSource cs perm6 perm6_lift)

theorem src6_val (c : Fin 10) : (src6).character (rep c) = GoldenInt.toComplex (val6 c) := by
  rw [src6, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast GoldenInt.toComplex, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `2` cosets of a subgroup. -/
def perm7 : Fin 3 → Equiv.Perm (Fin 2) :=
  ![permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel),
    permOfCode 1 2 1 1 (by decide +kernel)]

theorem perm7_lift : CoxeterMatrix.H₃.IsLiftable perm7 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 7. -/
def val7 : Fin 10 → GoldenInt := ![gi 6 0, gi 0 0, gi 0 2, gi (2) (-2), gi (-2) (0), gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The source 7: the product of the matrices `refl` and the permutations on `2` points. -/
noncomputable def src7 : CharSource CoxeterGroupH3 :=
  (matSource cs GoldenInt.toComplex mat_refl mat_refl_lift).kron (permSource cs perm7 perm7_lift)

theorem src7_val (c : Fin 10) : (src7).character (rep c) = GoldenInt.toComplex (val7 c) := by
  rw [src7, CharSource.character_kron, rep, matSource_character_wordProd,
    permSource_character_wordProd, ← map_natCast GoldenInt.toComplex, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `10` cosets of a subgroup. -/
def perm8 : Fin 3 → Equiv.Perm (Fin 10) :=
  ![permOfCode 4 10 590138709045 590138709045 (by decide +kernel),
    permOfCode 4 10 589827543090 589827543090 (by decide +kernel),
    permOfCode 4 10 509359576065 509359576065 (by decide +kernel)]

theorem perm8_lift : CoxeterMatrix.H₃.IsLiftable perm8 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 8. -/
def val8 : Fin 10 → GoldenInt := ![gi 10 0, gi 0 0, gi 0 0, gi 0 0, gi 2 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 8. -/
def fix8 : Fin 10 → ℕ := ![10, 0, 0, 0, 2, 4, 0, 0, 0, 0]

/-- The source 8: the permutation representation on `10` points. -/
noncomputable def src8 : CharSource CoxeterGroupH3 := permSource cs perm8 perm8_lift

theorem src8_val (c : Fin 10) : (src8).character (rep c) = GoldenInt.toComplex (val8 c) := by
  rw [src8, rep, permSource_character_eq cs GoldenInt.toComplex perm8 perm8_lift words fix8 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The permutations of the simple reflections on the `12` cosets of a subgroup. -/
def perm9 : Fin 3 → Equiv.Perm (Fin 12) :=
  ![permOfCode 4 12 167926363918386 167926363918386 (by decide +kernel),
    permOfCode 4 12 188525847925761 188525847925761 (by decide +kernel),
    permOfCode 4 12 167926048367361 167926048367361 (by decide +kernel)]

theorem perm9_lift : CoxeterMatrix.H₃.IsLiftable perm9 := by
  intro i j
  revert i j
  decide +kernel

/-- The values of the source 9. -/
def val9 : Fin 10 → GoldenInt := ![gi 12 0, gi 0 0, gi 2 0, gi 2 0, gi 4 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0, gi 0 0]

/-- The fixed points of the class representatives in the source 9. -/
def fix9 : Fin 10 → ℕ := ![12, 0, 2, 2, 4, 0, 0, 0, 0, 0]

/-- The source 9: the permutation representation on `12` points. -/
noncomputable def src9 : CharSource CoxeterGroupH3 := permSource cs perm9 perm9_lift

theorem src9_val (c : Fin 10) : (src9).character (rep c) = GoldenInt.toComplex (val9 c) := by
  rw [src9, rep, permSource_character_eq cs GoldenInt.toComplex perm9 perm9_lift words fix9 (by decide +kernel) c]
  congr 1
  revert c
  decide +kernel

/-- The sources. -/
noncomputable def src : Fin 10 → CharSource CoxeterGroupH3 :=
  ![src0, src1, src2, src3, src4, src5, src6, src7, src8, src9]

/-- The values of the sources at the class representatives. -/
def val : Fin 10 → Fin 10 → GoldenInt :=
  ![val0, val1, val2, val3, val4, val5, val6, val7, val8, val9]

theorem src_val (t : Fin 10) (c : Fin 10) : (src t).character (rep c) = GoldenInt.toComplex (val t c) := by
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

/-- The irreducible characters as integer combinations of the sources. -/
def coeff : Fin 10 → Fin 10 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, (-1), 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![(-1), 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![1, (-1), 0, 0, (-1), 0, 0, 0, 1, 0],
    ![(-1), 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![1, (-1), 0, 0, 0, (-1), 0, 0, 0, 1]]

/-- The irreducible characters at the class representatives. -/
def table : Fin 10 → Fin 10 → GoldenInt :=
  ![![gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi 1 0],
    ![gi 1 0, gi (-1) (0), gi 1 0, gi 1 0, gi 1 0, gi 1 0, gi (-1) (0), gi (-1) (0), gi (-1) (0), gi (-1) (0)],
    ![gi 3 0, gi (-1) (0), gi (1) (-1), gi 0 1, gi (-1) (0), gi 0 0, gi 0 1, gi 0 0, gi (1) (-1), gi 3 0],
    ![gi 3 0, gi (-1) (0), gi 0 1, gi (1) (-1), gi (-1) (0), gi 0 0, gi (1) (-1), gi 0 0, gi 0 1, gi 3 0],
    ![gi 3 0, gi 1 0, gi (1) (-1), gi 0 1, gi (-1) (0), gi 0 0, gi (0) (-1), gi 0 0, gi (-1) (1), gi (-3) (0)],
    ![gi 3 0, gi 1 0, gi 0 1, gi (1) (-1), gi (-1) (0), gi 0 0, gi (-1) (1), gi 0 0, gi (0) (-1), gi (-3) (0)],
    ![gi 4 0, gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-1) (0), gi 4 0],
    ![gi 4 0, gi 0 0, gi (-1) (0), gi (-1) (0), gi 0 0, gi 1 0, gi 1 0, gi (-1) (0), gi 1 0, gi (-4) (0)],
    ![gi 5 0, gi 1 0, gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 0 0, gi (-1) (0), gi 0 0, gi 5 0],
    ![gi 5 0, gi (-1) (0), gi 0 0, gi 0 0, gi 1 0, gi (-1) (0), gi 0 0, gi 1 0, gi 0 0, gi (-5) (0)]]

/-- The degrees of the irreducible characters. -/
def degrees : Fin 10 → ℕ := ![1, 1, 3, 3, 3, 3, 4, 4, 5, 5]

theorem table_eq : ∀ j c, table j c = ∑ t, (coeff j t : GoldenInt) * val t c := by
  decide +kernel

theorem table_orth : ∀ i j, ∑ c, (sizes c : GoldenInt) * (table i c * table j c) =
    if i = j then ((120 : ℕ) : GoldenInt) else 0 := by
  decide +kernel

theorem table_deg : ∀ j, table j 0 = degrees j := by
  decide +kernel

theorem degrees_sq : ∑ j, degrees j ^ 2 = 120 := by
  decide +kernel

theorem degrees_eq : Multiset.map degrees Finset.univ.val =
    Multiset.replicate 2 1 + Multiset.replicate 4 3 + Multiset.replicate 2 4 + Multiset.replicate 2 5 := by
  decide +kernel

end Catalogue.CoxeterGroupH3.CharacterCertificate

namespace Catalogue.CoxeterGroupH3

open OpenTanuki.RepresentationTheory CharacterCertificate

attribute [local instance] CharacterCertificate.fintypeInst

/-- The Coxeter group `W(H_3)` of order `120` has `10` conjugacy classes, and its irreducible
complex characters have the degrees `1` (twice), `3` (4 times), `4` (twice), and `5` (twice). -/
theorem characterData : CharacterData CoxeterGroupH3 10
    (Multiset.replicate 2 1 + Multiset.replicate 4 3 + Multiset.replicate 2 4 +
      Multiset.replicate 2 5) := by
  have hcard := classSum.1
  have h := CharacterData.of_table GoldenInt.toComplex GoldenInt.star_toComplex src rep sizes classSum.2 val src_val coeff table
    table_eq (by rw [hcard]; exact table_orth) 0 rfl degrees table_deg (by rw [hcard]; exact degrees_sq)
  rwa [degrees_eq] at h

end Catalogue.CoxeterGroupH3
