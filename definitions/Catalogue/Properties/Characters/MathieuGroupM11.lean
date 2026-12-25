import Catalogue.Properties.MathieuGroupM11
import Catalogue.Properties.Characters.Support.MathieuGroupM11Final
import OpenTanuki.RepresentationTheory.ClassCount
import OpenTanuki.RepresentationTheory.SubsetSources
import OpenTanuki.RepresentationTheory.VirtualCharacterPairs

/-! The complex characters of the Mathieu group `M_11` of record O000519. The group has order `7920`
and `10` conjugacy classes, and its irreducible complex characters have the degrees `1`, `10` (three
times), `11`, `16` (twice), `44`, `45`, and `55`.

The proof is a certificate checked by computation in the kernel (`CharacterData.of_table_card`).
The `10` classes are given by representatives, words in the standard generators `a` and `b`, and
certified sizes: each class is listed as a tree under conjugation by the generators, in chunks of a
stack program run on codes of the permutations of the `11` points, and the images of four base
points show that the `7920` listed elements are distinct, so they exhaust the group
(`ClassCover.Config.classSum`). The centralizer of each representative contains a listed set of
distinct elements large enough that its class consists of the listed elements, so the classes of
the representatives are distinct and `M_11` has exactly `10` classes
(`ClassCover.Config.card_conjClasses`). The characters come from the permutation representations on
the `k`-subsets of the `11` points, `k ≤ 5`, and three of their products: six integer combinations
of them are orthonormal, and two have norm two; with ten classes, the degrees `10 + 10` and `16 + 16`
of the two of norm two split as stated (`CharacterData.of_virtual_card`). -/

namespace Catalogue.MathieuGroupM11.CharacterCertificate

open OpenTanuki.RepresentationTheory OpenTanuki.RepresentationTheory.ClassCover
open OpenTanuki.GroupTheory

/-- The inclusion of `M_11` in the permutations of the `11` points. -/
abbrev incl : MathieuGroupM11 →* Equiv.Perm (Fin 11) := (permutationSubgroup generators).subtype

/-- The standard generators as elements of `M_11`. -/
def gens : Fin 2 → MathieuGroupM11 :=
  ![⟨a, Subgroup.subset_closure (by simp [generators])⟩, ⟨b, Subgroup.subset_closure (by simp [generators])⟩]

/-- The class representatives. -/
def rep (c : Fin 10) : MathieuGroupM11 := ((words c).map gens).prod

theorem gc_eq : ∀ i : Fin 2, cfg.gc.getD i 0 = permCode cfg.b (incl (gens i)) := by
  decide +kernel

theorem gp_eq : ∀ i : Fin 2, cfg.gp.getD i [] = permVals (incl (gens i))⁻¹ := by
  decide +kernel

theorem roots_eq (c : Fin 10) : roots c = permCode cfg.b (incl (rep c)) :=
  Config.wordCode_eq (C := cfg) (φ := incl) (gens := gens) (by decide) gc_eq (words c)

/-- A finite enumeration of `M_11`, used for the sums over the group. -/
@[instance_reducible] noncomputable def fintypeInst : Fintype MathieuGroupM11 := Fintype.ofFinite _

attribute [local instance] fintypeInst

theorem card_le : Fintype.card MathieuGroupM11 ≤ 10 + (chunks.map Chunk.len).sum := by
  rw [total_eq, ← Nat.card_eq_fintype_card, natCard]

/-- Every class function is a sum over the class representatives weighted by the class sizes, and
the group has order `7920`. -/
theorem classSum : Fintype.card MathieuGroupM11 = 7920 ∧ ∀ f : MathieuGroupM11 → ℂ,
    (∀ g x, f (x * g * x⁻¹) = f g) → ∑ g, f g = ∑ c, (sizes c : ℂ) * f (rep c) := by
  have hb : 11 ≤ 2 ^ cfg.b := by decide
  have hr : 0 < cfg.r := by decide
  have h0 := Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 7920 chunks_ok final_ok
    card_le (fun _ => (0 : ℂ)) (fun _ _ => rfl)
  refine ⟨h0.1.trans total_eq, fun f hf => ?_⟩
  rw [(Config.classSum hb hr gc_eq gp_eq rep roots roots_eq chunks 7920 chunks_ok final_ok
    card_le f hf).2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sizes_eq, nsmul_eq_mul]

/-- The elements of the centralizer of the representative 1, as words. -/
def cent1 : List (List (Fin 2)) :=
  [[], [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
    [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0],
    [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1],
    [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1], [0],
    [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0],
    [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    [1, 1, 0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1],
    [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0],
    [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
    [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1],
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
    [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1],
    [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]]

theorem cent1_card : 48 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 1)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 1) cent1 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 2, as words. -/
def cent2 : List (List (Fin 2)) :=
  [[], [1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1], [1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1],
    [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1],
    [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1],
    [1, 1, 0, 1, 1, 0, 1, 1, 0],
    [1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1],
    [0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0], [0, 1, 1],
    [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1],
    [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0],
    [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0]]

theorem cent2_card : 18 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 2)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 2) cent2 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 3, as words. -/
def cent3 : List (List (Fin 2)) :=
  [[], [1, 1, 0, 1, 1, 0], [0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 0], [0, 1, 1], [1, 1, 0]]

theorem cent3_card : 6 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 3)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 3) cent3 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 4, as words. -/
def cent4 : List (List (Fin 2)) :=
  [[], [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [1, 1], [1],
    [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], [1, 1, 1],
    [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0]]

theorem cent4_card : 8 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 4)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 4) cent4 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 5, as words. -/
def cent5 : List (List (Fin 2)) :=
  [[], [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0],
    [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1], [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
    [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0], [1, 1, 0, 1, 0, 1, 0, 1, 0],
    [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1],
    [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0]]

theorem cent5_card : 8 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 5)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 5) cent5 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 6, as words. -/
def cent6 : List (List (Fin 2)) :=
  [[], [0, 1, 1, 0], [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 1, 0, 1, 1, 0, 1, 1, 1, 0], [1, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 1, 0, 1, 1],
    [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1, 1]]

theorem cent6_card : 8 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 6)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 6) cent6 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 7, as words. -/
def cent7 : List (List (Fin 2)) :=
  [[], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0], [1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 1, 1],
    [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0]]

theorem cent7_card : 11 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 7)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 7) cent7 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 8, as words. -/
def cent8 : List (List (Fin 2)) :=
  [[], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0], [1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1, 1, 1],
    [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0]]

theorem cent8_card : 11 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 8)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 8) cent8 (by decide +kernel) (by decide +kernel)

/-- The elements of the centralizer of the representative 9, as words. -/
def cent9 : List (List (Fin 2)) :=
  [[], [0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 0, 1, 1, 0, 1, 0],
    [1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1, 0, 1, 1, 0, 1]]

theorem cent9_card : 5 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 9)) :=
  Config.le_card_stabilizer_of_words (C := cfg) (φ := incl) (gens := gens) (by decide)
    (permutationSubgroup generators).subtype_injective gc_eq (words 9) cent9 (by decide +kernel) (by decide +kernel)

/-- Lower bounds for the orders of the centralizers of the representatives. -/
def cent : Fin 10 → ℕ := ![7920, 48, 18, 6, 8, 8, 8, 11, 11, 5]

theorem cent_card (c : Fin 10) :
    cent c ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep c)) := by
  fin_cases c
  · show 7920 ≤ Nat.card (MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 0))
    have : MulAction.stabilizer (ConjAct MathieuGroupM11) (rep 0) = ⊤ := by
      ext x
      simp [rep, words, MulAction.mem_stabilizer_iff]
    rw [this, Subgroup.card_top, Nat.card_congr ConjAct.ofConjAct.toEquiv, natCard]
  · exact cent1_card
  · exact cent2_card
  · exact cent3_card
  · exact cent4_card
  · exact cent5_card
  · exact cent6_card
  · exact cent7_card
  · exact cent8_card
  · exact cent9_card

/-- `M_11` has `10` conjugacy classes. -/
theorem card_conjClasses : Nat.card (ConjClasses MathieuGroupM11) = 10 := by
  have hb : 11 ≤ 2 ^ cfg.b := by decide
  have hr : 0 < cfg.r := by decide
  refine Config.card_conjClasses cfg hb hr gc_eq gp_eq rep roots roots_eq chunks 7920 chunks_ok
    final_ok card_le cent cent_card fun c => ?_
  rw [sizes_eq, classSum.1]
  revert c
  decide +kernel

/-- The source 0: the permutation representation on the `0`-subsets. -/
noncomputable def src0 : CharSource MathieuGroupM11 := subsetSource incl 0

/-- The values of the source 0. -/
def val0 : Fin 10 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem src0_val (c : Fin 10) : (src0).character (rep c) = (Int.castRingHom ℂ) (val0 c) := by
  rw [src0, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 1: the permutation representation on the `1`-subsets. -/
noncomputable def src1 : CharSource MathieuGroupM11 := subsetSource incl 1

/-- The values of the source 1. -/
def val1 : Fin 10 → ℤ := ![11, 3, 2, 0, 3, 1, 1, 0, 0, 1]

theorem src1_val (c : Fin 10) : (src1).character (rep c) = (Int.castRingHom ℂ) (val1 c) := by
  rw [src1, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 2: the permutation representation on the `2`-subsets. -/
noncomputable def src2 : CharSource MathieuGroupM11 := subsetSource incl 2

/-- The values of the source 2. -/
def val2 : Fin 10 → ℤ := ![55, 7, 1, 1, 3, 1, 1, 0, 0, 0]

theorem src2_val (c : Fin 10) : (src2).character (rep c) = (Int.castRingHom ℂ) (val2 c) := by
  rw [src2, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 3: the permutation representation on the `3`-subsets. -/
noncomputable def src3 : CharSource MathieuGroupM11 := subsetSource incl 3

/-- The values of the source 3. -/
def val3 : Fin 10 → ℤ := ![165, 13, 3, 1, 1, 1, 1, 0, 0, 0]

theorem src3_val (c : Fin 10) : (src3).character (rep c) = (Int.castRingHom ℂ) (val3 c) := by
  rw [src3, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 4: the permutation representation on the `4`-subsets. -/
noncomputable def src4 : CharSource MathieuGroupM11 := subsetSource incl 4

/-- The values of the source 4. -/
def val4 : Fin 10 → ℤ := ![330, 18, 6, 0, 2, 0, 0, 0, 0, 0]

theorem src4_val (c : Fin 10) : (src4).character (rep c) = (Int.castRingHom ℂ) (val4 c) := by
  rw [src4, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 5: the permutation representation on the `5`-subsets. -/
noncomputable def src5 : CharSource MathieuGroupM11 := subsetSource incl 5

/-- The values of the source 5. -/
def val5 : Fin 10 → ℤ := ![462, 22, 3, 1, 6, 0, 0, 0, 0, 2]

theorem src5_val (c : Fin 10) : (src5).character (rep c) = (Int.castRingHom ℂ) (val5 c) := by
  rw [src5, subsetSource_character, eq_intCast, ← Int.cast_natCast]
  congr 1
  revert c
  decide +kernel

/-- The source 6: the product of the representations on `1`-subsets and `2`-subsets. -/
noncomputable def src6 : CharSource MathieuGroupM11 := (src1).kron (src2)

/-- The values of the source 6. -/
def val6 : Fin 10 → ℤ := ![605, 21, 2, 0, 9, 1, 1, 0, 0, 0]

theorem src6_val (c : Fin 10) : (src6).character (rep c) = (Int.castRingHom ℂ) (val6 c) := by
  rw [src6, CharSource.character_kron, src1_val, src2_val, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The source 7: the product of the representations on `1`-subsets and `3`-subsets. -/
noncomputable def src7 : CharSource MathieuGroupM11 := (src1).kron (src3)

/-- The values of the source 7. -/
def val7 : Fin 10 → ℤ := ![1815, 39, 6, 0, 3, 1, 1, 0, 0, 0]

theorem src7_val (c : Fin 10) : (src7).character (rep c) = (Int.castRingHom ℂ) (val7 c) := by
  rw [src7, CharSource.character_kron, src1_val, src3_val, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The source 8: the product of the representations on `2`-subsets and `2`-subsets. -/
noncomputable def src8 : CharSource MathieuGroupM11 := (src2).kron (src2)

/-- The values of the source 8. -/
def val8 : Fin 10 → ℤ := ![3025, 49, 1, 1, 9, 1, 1, 0, 0, 0]

theorem src8_val (c : Fin 10) : (src8).character (rep c) = (Int.castRingHom ℂ) (val8 c) := by
  rw [src8, CharSource.character_kron, src2_val, ← map_mul]
  congr 1
  revert c
  decide +kernel

/-- The sources. -/
noncomputable def src : Fin 9 → CharSource MathieuGroupM11 :=
  ![src0, src1, src2, src3, src4, src5, src6, src7, src8]

/-- The values of the sources at the class representatives. -/
def val : Fin 9 → Fin 10 → ℤ :=
  ![val0, val1, val2, val3, val4, val5, val6, val7, val8]

theorem src_val (t : Fin 9) (c : Fin 10) : (src t).character (rep c) = (Int.castRingHom ℂ) (val t c) := by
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

/-- The irreducible characters of norm one and the sums of the pairs of norm two, as integer
combinations of the sources. -/
def coeff : Fin 8 → Fin 9 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![(-1), 1, 0, 0, 0, 0, 0, 0, 0],
    ![(-2), 2, 5, (-2), 2, 0, (-3), (-1), 1],
    ![0, 1, (-4), 3, 1, 0, 0, (-2), 1],
    ![(-1), 1, (-2), 2, (-2), 1, 0, 0, 0],
    ![0, (-1), 1, 0, 0, 0, 0, 0, 0],
    ![1, (-1), 1, (-2), 1, 0, 0, 0, 0],
    ![0, 0, 2, (-2), (-1), 0, 0, 2, (-1)]]

/-- Their values at the class representatives. -/
def table : Fin 8 → Fin 10 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![10, 2, 1, (-1), 2, 0, 0, (-1), (-1), 0],
    ![20, (-4), 2, 2, 0, 0, 0, (-2), (-2), 0],
    ![11, 3, 2, 0, (-1), (-1), (-1), 0, 0, 1],
    ![32, 0, (-4), 0, 0, 0, 0, (-1), (-1), 2],
    ![44, 4, (-1), 1, 0, 0, 0, 0, 0, (-1)],
    ![45, (-3), 0, 0, 1, (-1), (-1), 1, 1, 0],
    ![55, (-1), 1, (-1), (-1), 1, 1, 0, 0, 0]]

/-- Their norms. -/
def norms : Fin 8 → ℕ := ![1, 1, 2, 1, 2, 1, 1, 1]

/-- The degrees of their irreducible constituents. -/
def degrees : Fin 8 → ℕ := ![1, 10, 10, 11, 16, 44, 45, 55]

theorem table_eq : ∀ j c, table j c = ∑ t, (coeff j t : ℤ) * val t c := by
  decide +kernel

theorem table_orth : ∀ i j, ∑ c, (sizes c : ℤ) * (table i c * table j c) =
    if i = j then (norms i : ℤ) * ((7920 : ℕ) : ℤ) else 0 := by
  decide +kernel

theorem table_deg : ∀ j, table j 0 = (norms j : ℤ) * degrees j := by
  decide +kernel

theorem degrees_sq : ∑ j, norms j * degrees j ^ 2 = 7920 := by
  decide +kernel

theorem norms_sum : ∑ j, norms j = 10 := by
  decide +kernel

theorem degrees_eq : ∑ j, Multiset.replicate (norms j) (degrees j) =
    Multiset.replicate 1 1 + Multiset.replicate 3 10 + Multiset.replicate 1 11 +
      Multiset.replicate 2 16 + Multiset.replicate 1 44 + Multiset.replicate 1 45 +
      Multiset.replicate 1 55 := by
  decide +kernel

end Catalogue.MathieuGroupM11.CharacterCertificate

namespace Catalogue.MathieuGroupM11

open OpenTanuki.RepresentationTheory CharacterCertificate

attribute [local instance] CharacterCertificate.fintypeInst

/-- The Mathieu group `M_11` of order `7920` has `10` conjugacy classes, and its irreducible complex
characters have the degrees `1`, `10` (three times), `11`, `16` (twice), `44`, `45`, and `55`. -/
theorem characterData : CharacterData MathieuGroupM11 10
    (Multiset.replicate 1 1 + Multiset.replicate 3 10 + Multiset.replicate 1 11 +
      Multiset.replicate 2 16 + Multiset.replicate 1 44 + Multiset.replicate 1 45 +
      Multiset.replicate 1 55) := by
  have hcard := classSum.1
  have h := CharacterData.of_table_card (Int.castRingHom ℂ) (fun x => by simp) src rep sizes
    classSum.2 val src_val coeff table table_eq norms (by rw [hcard]; exact_mod_cast table_orth) 0 rfl
    degrees (fun j => by exact_mod_cast table_deg j) (by rw [hcard]; exact degrees_sq)
    (card_conjClasses.trans norms_sum.symm)
  rwa [norms_sum, degrees_eq] at h

end Catalogue.MathieuGroupM11
