import OpenTanuki.RepresentationTheory.VirtualCharacters
import OpenTanuki.RepresentationTheory.ClassCover
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Sources of characters for Coxeter groups, and permutations given by codes.

A Coxeter system `(W, s)` with Coxeter matrix `M` maps to any monoid in which chosen images of the
simple reflections satisfy the relations `(s_i s_j)^{m_{ij}} = 1` (`CoxeterSystem.lift`). With
permutations of `Fin m` as images this gives a permutation representation, whose character at the
element `s_{a_1} ⋯ s_{a_k}` counts the fixed points of the product of the images
(`permSource_character_wordProd`); with matrices over a ring `R` and an embedding `R → ℂ` it gives a
matrix representation, whose character is the image of the trace of the product
(`matSource_character_wordProd`). Permutations of many points are given by codes with `b`-bit
fields (`permOfCode`), so that the kernel evaluates them with shifts. -/

namespace OpenTanuki.RepresentationTheory

open ClassCover

/-! ### Permutations given by codes -/

/-- Check that the codes `c` and `c'` describe mutually inverse maps of `Fin m`. -/
def checkPermCode (b m c c' : ℕ) : Bool :=
  (List.range m).all fun i =>
    Nat.blt (dec b c i) m && Nat.blt (dec b c' i) m &&
      Nat.beq (dec b c' (dec b c i)) i && Nat.beq (dec b c (dec b c' i)) i

theorem checkPermCode_spec {b m c c' : ℕ} (h : checkPermCode b m c c' = true) (i : ℕ) (hi : i < m) :
    dec b c i < m ∧ dec b c' i < m ∧ dec b c' (dec b c i) = i ∧ dec b c (dec b c' i) = i := by
  simp only [checkPermCode, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq] at h
  exact ⟨(h i hi).1.1.1, (h i hi).1.1.2, (h i hi).1.2, (h i hi).2⟩

/-- The permutation of `Fin m` with code `c` and inverse code `c'`. -/
def permOfCode (b m c c' : ℕ) (h : checkPermCode b m c c' = true) : Equiv.Perm (Fin m) where
  toFun i := ⟨dec b c i, (checkPermCode_spec h i i.isLt).1⟩
  invFun i := ⟨dec b c' i, (checkPermCode_spec h i i.isLt).2.1⟩
  left_inv i := Fin.ext (checkPermCode_spec h i i.isLt).2.2.1
  right_inv i := Fin.ext (checkPermCode_spec h i i.isLt).2.2.2

@[simp] theorem permOfCode_apply (b m c c' : ℕ) (h : checkPermCode b m c c' = true) (i : Fin m) :
    (permOfCode b m c c' h i : ℕ) = dec b c i := rfl

/-! ### Fixed points -/

/-- The trace of the permutation matrix of `σ⁻¹` counts the fixed points of `σ`. -/
theorem trace_permMatrixHom {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Matrix.permMatrixHom (n := Fin m) (R := ℂ) σ).trace =
      ((List.finRange m).countP fun x => decide (σ x = x) : ℕ) := by
  simp only [Matrix.permMatrixHom_apply, Matrix.trace, Matrix.diag, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_boole]
  congr 1
  rw [Fin.univ_def, List.countP_eq_length_filter]
  simp only [Finset.filter, Finset.card_mk, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  refine List.filter_congr fun x _ => ?_
  rw [decide_eq_decide, Equiv.Perm.inv_eq_iff_eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-! ### Sources of a Coxeter group -/

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The permutation representation of `W` in which the simple reflections act by the
permutations `p`. -/
noncomputable def permSource {m : ℕ} (p : B → Equiv.Perm (Fin m)) (h : M.IsLiftable p) :
    CharSource W :=
  ⟨Fin m, Matrix.permMatrixHom.comp (cs.lift ⟨p, h⟩)⟩

theorem lift_wordProd {N : Type*} [Monoid N] (f : B → N) (h : M.IsLiftable f) (w : List B) :
    cs.lift ⟨f, h⟩ (cs.wordProd w) = (w.map f).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => cs.lift_apply_simple h a

/-- The character of a permutation source at `s_{a_1} ⋯ s_{a_k}` counts the fixed points of the
product of the permutations. -/
theorem permSource_character_wordProd {m : ℕ} (p : B → Equiv.Perm (Fin m)) (h : M.IsLiftable p)
    (w : List B) : (permSource cs p h).character (cs.wordProd w) =
      ((List.finRange m).countP fun x => decide ((w.map p).prod x = x) : ℕ) := by
  change (Matrix.permMatrixHom (cs.lift ⟨p, h⟩ (cs.wordProd w))).trace = _
  rw [lift_wordProd, trace_permMatrixHom]

/-- The representation of `W` in which the simple reflections act by the matrices `A` over a ring
`R`, embedded in `ℂ` by `ι`. -/
noncomputable def matSource {R : Type*} [CommRing R] (ι : R →+* ℂ) {d : ℕ}
    (A : B → Matrix (Fin d) (Fin d) R) (h : M.IsLiftable A) : CharSource W :=
  ⟨Fin d, (ι.mapMatrix : Matrix (Fin d) (Fin d) R →+* Matrix (Fin d) (Fin d) ℂ).toMonoidHom.comp
    (cs.lift ⟨A, h⟩)⟩

/-- The character of a matrix source at `s_{a_1} ⋯ s_{a_k}` is the image of the trace of the
product of the matrices. -/
theorem matSource_character_wordProd {R : Type*} [CommRing R] (ι : R →+* ℂ) {d : ℕ}
    (A : B → Matrix (Fin d) (Fin d) R) (h : M.IsLiftable A) (w : List B) :
    (matSource cs ι A h).character (cs.wordProd w) = ι ((w.map A).prod.trace) := by
  change (ι.mapMatrix (cs.lift ⟨A, h⟩ (cs.wordProd w))).trace = _
  rw [lift_wordProd, Matrix.trace]
  simp [Matrix.trace]

/-- Let the fixed points of the products of the permutations along the words `w_c` number `v_c`.
Then the character of the permutation source at `s_{w_c}` is `v_c`. -/
theorem permSource_character_eq {R : Type*} [CommRing R] (ι : R →+* ℂ) {m k : ℕ}
    (p : B → Equiv.Perm (Fin m)) (h : M.IsLiftable p) (words : Fin k → List B) (v : Fin k → ℕ)
    (hv : ∀ c, (List.finRange m).countP (fun x => decide (((words c).map p).prod x = x)) = v c)
    (c : Fin k) : (permSource cs p h).character (cs.wordProd (words c)) = ι (v c) := by
  rw [permSource_character_wordProd, hv, map_natCast]

/-- Let the traces of the products of the matrices along the words `w_c` be `v_c`. Then the
character of the matrix source at `s_{w_c}` is `ι(v_c)`. -/
theorem matSource_character_eq {R : Type*} [CommRing R] (ι : R →+* ℂ) {d k : ℕ}
    (A : B → Matrix (Fin d) (Fin d) R) (h : M.IsLiftable A) (words : Fin k → List B) (v : Fin k → R)
    (hv : ∀ c, ((words c).map A).prod.trace = v c) (c : Fin k) :
    (matSource cs ι A h).character (cs.wordProd (words c)) = ι (v c) := by
  rw [matSource_character_wordProd, hv]

end OpenTanuki.RepresentationTheory
