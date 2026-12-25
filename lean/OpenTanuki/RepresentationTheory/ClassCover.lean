import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Basic

/-! Sums of class functions over a finite group from a cover of the group by explicit conjugates of
class representatives, checked by computation in the kernel.

Let `G` be a finite group and let `E` be a list of pairs `(c, x)` in which `x` is the code of a
conjugate of the representative `r_c`, the codes are pairwise distinct, and `E` has at least `|G|`
entries. Then `E` lists every element of `G` exactly once, `|G| = |E|`, and every class function
satisfies `∑_{g ∈ G} f(g) = ∑_c n_c f(r_c)`, where `n_c` counts the entries of `E` with label `c`
(`sum_eq_of_cover`). The class sizes `n_c` are thus certified without enumerating centralizers.

The cover is produced by a computation on codes of permutations. A permutation `p` of `n` points is
coded by the natural number `∑_i p(i) 2^{b i}` with `b`-bit fields (`permCode`), so that the kernel
reads a point's image with a shift and a remainder. Through a homomorphism `φ : G → S_n`, the
conjugate `s y s⁻¹` of an element by a generator `s` has a code computed from the codes of `φ(s)`
and `φ(y)` (`conjCode_permCode`). Each conjugacy class is a tree under conjugation by the
generators, given in depth-first preorder as a stack program (`Config.run`), and the program is cut
into chunks whose outputs are checked separately. The codes of distinct elements are told apart by
the images `h(x)` of a few base points; the sorted values of `h` on each chunk are compared with a
packed list, and the merged packed lists are checked to be strictly increasing, so the codes of
the whole cover are pairwise distinct (`Config.nodup_entries`), which gives the class sums
(`Config.classSum`). -/

namespace OpenTanuki.RepresentationTheory.ClassCover

open Finset

/-! ### Class sums from a cover -/

section Cover

variable {G : Type*} [Group G] [Fintype G] {k : ℕ} {M : Type*} [AddCommMonoid M]

/-- The sum of a function of the labels over a list of labeled entries, grouped by label. -/
theorem sum_map_eq_sum_countP (E : List (Fin k × ℕ)) (F : Fin k → M) :
    (E.map fun e => F e.1).sum = ∑ c, (E.countP fun e => e.1 = c) • F c := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, add_nsmul,
      Finset.sum_add_distrib, decide_eq_true_eq, ite_smul, one_nsmul, zero_nsmul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]

/-- Let `E` be a list of pairs `(c, x)` in which each `x` is the code of a conjugate of `r_c`, with
pairwise distinct codes and at least `|G|` entries. Then `|G| = |E|`, and every class function `f`
satisfies `∑_{g ∈ G} f(g) = ∑_c n_c f(r_c)`, where `n_c` is the number of entries with label `c`. -/
theorem sum_eq_of_cover (rep : Fin k → G) (code : G → ℕ) (E : List (Fin k × ℕ))
    (hE : ∀ e ∈ E, ∃ g, IsConj (rep e.1) g ∧ code g = e.2)
    (hnodup : (E.map Prod.snd).Nodup) (hcard : Fintype.card G ≤ E.length)
    (f : G → M) (hf : ∀ g x, f (x * g * x⁻¹) = f g) :
    Fintype.card G = E.length ∧ ∑ g, f g = ∑ c, (E.countP fun e => e.1 = c) • f (rep c) := by
  classical
  have hw (i : Fin E.length) : ∃ g, IsConj (rep (E.get i).1) g ∧ code g = (E.get i).2 :=
    hE _ (List.get_mem _ _)
  choose w hwconj hwcode using hw
  have hinj : Function.Injective w := by
    intro i j hij
    have hi : (E.map Prod.snd).get ⟨i, by simp⟩ = (E.map Prod.snd).get ⟨j, by simp⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      rw [← List.get_eq_getElem, ← List.get_eq_getElem, ← hwcode i, ← hwcode j, hij]
    have := (List.Nodup.get_inj_iff hnodup).mp hi
    exact Fin.ext (by simpa using this)
  have hle : E.length ≤ Fintype.card G := by
    simpa using Fintype.card_le_of_injective w hinj
  have hcardEq : Fintype.card G = E.length := le_antisymm hcard hle
  refine ⟨hcardEq, ?_⟩
  have hbij : Function.Bijective w :=
    (Fintype.bijective_iff_injective_and_card w).mpr ⟨hinj, by simp [hcardEq]⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective w hbij)]
  have hfw (i : Fin E.length) : f (w i) = f (rep (E.get i).1) := by
    obtain ⟨x, hx⟩ := isConj_iff.mp (hwconj i)
    rw [← hx, hf]
  simp only [Equiv.ofBijective_apply, hfw]
  rw [← sum_map_eq_sum_countP E (fun c => f (rep c))]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get (by simp)
  intro i h1 h2
  simp

end Cover

/-! ### Codes of permutations -/

/-- The field `i` of a code with `b`-bit fields: `⌊c / 2^{b i}⌋ mod 2^b`. -/
def dec (b c i : ℕ) : ℕ := (c >>> (b * i)) % 2 ^ b

/-- The code `v_0 + 2^b (v_1 + 2^b (v_2 + ⋯))` of a list of field values. -/
def enc (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: l => v + (enc b l <<< b)

theorem dec_def (b c i : ℕ) : dec b c i = c / 2 ^ (b * i) % 2 ^ b := by
  rw [dec, Nat.shiftRight_eq_div_pow]

theorem enc_cons (b v : ℕ) (l : List ℕ) : enc b (v :: l) = v + 2 ^ b * enc b l := by
  rw [enc, Nat.shiftLeft_eq, mul_comm]

/-- Fields of values below `2^b` are recovered from the code. -/
theorem dec_enc {b : ℕ} {l : List ℕ} (hl : ∀ v ∈ l, v < 2 ^ b) {i : ℕ} (hi : i < l.length) :
    dec b (enc b l) i = l[i] := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons v l ih =>
    have hv : v < 2 ^ b := hl v (List.mem_cons_self ..)
    have hdiv : (v + 2 ^ b * enc b l) / 2 ^ b = enc b l := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hv, zero_add]
    cases i with
    | zero =>
      simp only [dec_def, mul_zero, pow_zero, Nat.div_one, enc_cons, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    | succ i =>
      have := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (by simpa using hi)
      rw [List.getElem_cons_succ, ← this, dec_def, dec_def, enc_cons, mul_add, mul_one,
        Nat.add_comm (b * i) b, pow_add, ← Nat.div_div_eq_div_mul, hdiv]

/-- The code of `i ↦ dec g (dec y (p_i))` for a list of points `p`, computed with the recursor
of lists so that the kernel evaluates it in one pass. -/
noncomputable def conjCode (b g y : ℕ) (pts : List ℕ) : ℕ :=
  pts.rec 0 fun j _ acc => dec b g (dec b y j) + (acc <<< b)

theorem conjCode_eq (b g y : ℕ) (pts : List ℕ) :
    conjCode b g y pts = enc b (pts.map fun j => dec b g (dec b y j)) := by
  induction pts with
  | nil => rfl
  | cons j l ih =>
    change dec b g (dec b y j) + (conjCode b g y l <<< b) = _
    rw [ih, List.map_cons, enc]

/-- The values of a permutation of `Fin n` as a list of natural numbers. -/
def permVals {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => (p i : ℕ)

/-- The code of a permutation of `Fin n` with `b`-bit fields. -/
def permCode (b : ℕ) {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := enc b (permVals p)

variable {b n : ℕ}

@[simp] theorem length_permVals (p : Equiv.Perm (Fin n)) : (permVals p).length = n := by
  simp [permVals]

theorem getElem_permVals (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < (permVals p).length) :
    (permVals p)[i] = (p ⟨i, by simpa using hi⟩ : ℕ) := by
  simp [permVals]

theorem dec_permCode (hb : n ≤ 2 ^ b) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    dec b (permCode b p) i = p i := by
  have hl : ∀ v ∈ permVals p, v < 2 ^ b := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
    exact lt_of_lt_of_le (p j).isLt hb
  rw [permCode, dec_enc hl (by simp), getElem_permVals]

/-- Distinct permutations have distinct codes. -/
theorem permCode_injective (hb : n ≤ 2 ^ b) :
    Function.Injective (permCode b : Equiv.Perm (Fin n) → ℕ) := by
  intro p q h
  ext i
  rw [← dec_permCode hb p i, ← dec_permCode hb q i, h]

/-- The code of `g y q` from the codes of `g` and `y` and the points of `q`; with `q = g⁻¹` this is
conjugation, with `q = 1` composition. -/
theorem conjCode_permCode (hb : n ≤ 2 ^ b) (g y q : Equiv.Perm (Fin n)) :
    conjCode b (permCode b g) (permCode b y) (permVals q) = permCode b (g * y * q) := by
  have h (i : Fin n) : dec b (permCode b g) (dec b (permCode b y) (q i)) = ((g * y * q) i : ℕ) := by
    rw [dec_permCode hb y (q i), dec_permCode hb g (y (q i))]
    rfl
  rw [conjCode_eq]
  change enc b _ = enc b (permVals (g * y * q))
  congr 1
  simp only [permVals, List.map_map, Function.comp_def, h]

/-! ### Covers by conjugation trees -/

/-- The fixed parameters of a cover computation: `b`-bit fields, the codes `gc` of the images of
`r` generators, the lists `gp` of the points of their inverses, and base points `bp` whose images
tell the elements apart. -/
structure Config where
  /-- The number of bits per field of a code. -/
  b : ℕ
  /-- The number of generators. -/
  r : ℕ
  /-- The codes of the images of the generators. -/
  gc : List ℕ
  /-- The images of the points under the inverses of the generators. -/
  gp : List (List ℕ)
  /-- The base points. -/
  bp : List ℕ
  /-- The number of bits of a packed value of `h`. -/
  w : ℕ

namespace Config

variable (C : Config)

/-- The conjugate of the element with code `y` by the generator with index `a mod r`. -/
noncomputable def conj (a y : ℕ) : ℕ :=
  conjCode C.b (C.gc.getD (a % C.r) 0) y (C.gp.getD (a % C.r) [])

/-- Run a stack program of `fuel` steps. The program is a natural number in base `64`; the digit
`e` pops `e / r` entries of the stack and pushes the conjugate of the new top by the generator
`e mod r`, which is also added to the output. An empty stack counts as the root. -/
noncomputable def run (root : ℕ) (fuel : ℕ) : ℕ → List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ → List ℕ) (fun _ _ out => out)
    (fun _ ih prog stack out =>
      List.casesOn (motive := fun _ => List ℕ) (stack.drop (prog % 64 / C.r))
        (ih (prog / 64) [C.conj (prog % 64) root, root] (C.conj (prog % 64) root :: out))
        (fun y rest => ih (prog / 64) (C.conj (prog % 64) y :: y :: rest)
          (C.conj (prog % 64) y :: out)))
    fuel

theorem run_zero (root prog : ℕ) (stack out : List ℕ) : C.run root 0 prog stack out = out := rfl

theorem run_succ (root fuel prog : ℕ) (stack out : List ℕ) :
    C.run root (fuel + 1) prog stack out =
      match stack.drop (prog % 64 / C.r) with
      | [] => C.run root fuel (prog / 64) [C.conj (prog % 64) root, root]
          (C.conj (prog % 64) root :: out)
      | y :: rest => C.run root fuel (prog / 64) (C.conj (prog % 64) y :: y :: rest)
          (C.conj (prog % 64) y :: out) := by
  change List.casesOn (motive := fun _ => List ℕ) (stack.drop (prog % 64 / C.r)) _ _ = _
  cases stack.drop (prog % 64 / C.r) <;> rfl

/-- A stack program of `fuel` steps adds `fuel` entries to the output. -/
theorem length_run (root fuel prog : ℕ) (stack out : List ℕ) :
    (C.run root fuel prog stack out).length = fuel + out.length := by
  induction fuel generalizing prog stack out with
  | zero => simp [run_zero]
  | succ fuel ih =>
    rw [run_succ]
    split <;> · rw [ih]; simp; omega

/-- Let `P` hold at the root and at every entry of the stack, and let `P` pass from an element to its
conjugates by the generators. Then every entry of the output satisfies `P` or was already there. -/
theorem run_mem {P : ℕ → Prop} (hstep : ∀ a y, P y → P (C.conj a y)) {root : ℕ} (hroot : P root)
    (fuel prog : ℕ) (stack out : List ℕ) (hstack : ∀ y ∈ stack, P y) :
    ∀ x ∈ C.run root fuel prog stack out, x ∈ out ∨ P x := by
  induction fuel generalizing prog stack out with
  | zero => intro x hx; exact Or.inl hx
  | succ fuel ih =>
    intro x hx
    rw [run_succ] at hx
    split at hx
    · rcases ih _ _ _ (by simp [hroot, hstep _ _ hroot]) x hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (hstep _ _ hroot)
        · exact Or.inl h
      · exact Or.inr h
    · rename_i y rest hdrop
      have hy : ∀ u ∈ y :: rest, P u := fun u hu =>
        hstack u (List.mem_of_mem_drop (by rw [hdrop]; exact hu))
      have hy0 : P y := hy y (List.mem_cons_self ..)
      rcases ih _ _ _ (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hstep _ _ hy0
          · exact hy u hu) x hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (hstep _ _ hy0)
        · exact Or.inl h
      · exact Or.inr h

/-- The stack after walking down a path of generators from the root. -/
noncomputable def startStack (root : ℕ) (path : List ℕ) : List ℕ :=
  path.foldl (fun st a => C.conj a (st.headD root) :: st) [root]

theorem startStack_mem {P : ℕ → Prop} (hstep : ∀ a y, P y → P (C.conj a y)) {root : ℕ}
    (hroot : P root) (path : List ℕ) : ∀ y ∈ C.startStack root path, P y := by
  unfold startStack
  suffices h : ∀ st : List ℕ, (∀ y ∈ st, P y) →
      ∀ y ∈ path.foldl (fun st a => C.conj a (st.headD root) :: st) st, P y from
    h [root] (by simp [hroot])
  induction path with
  | nil => intro st hst; simpa using hst
  | cons a path ih =>
    intro st hst
    rw [List.foldl_cons]
    apply ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · apply hstep
      cases st with
      | nil => exact hroot
      | cons u st => exact hst u (List.mem_cons_self ..)
    · exact hst y hy

/-- The images of the base points of the element with code `x`, packed with `b`-bit fields. -/
noncomputable def hval (x : ℕ) : ℕ :=
  C.bp.rec 0 fun p _ acc => dec C.b x p + (acc <<< C.b)

end Config

/-- A chunk of the conjugation tree of the class with label `cls`: the path of generators from the
root to the node before the chunk, the number of steps, the stack program, and the packed sorted
values of `h` on its output. -/
structure Chunk (k : ℕ) where
  /-- The label of the class. -/
  cls : Fin k
  /-- The path of generators from the root to the node before the chunk. -/
  path : List ℕ
  /-- The number of steps. -/
  len : ℕ
  /-- The stack program, in base `64`. -/
  prog : ℕ
  /-- The sorted values of `h` on the output, packed with `w`-bit fields. -/
  hv : ℕ

/-! ### Sorting -/

/-- Merge two lists, with a fuel bound on the number of steps. -/
def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: merge f xs (y :: ys) else y :: merge f (x :: xs) ys

theorem merge_perm : ∀ (f : ℕ) (xs ys : List ℕ), (merge f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [merge]
  | _ + 1, [], ys => by simp [merge]
  | _ + 1, x :: xs, [] => by simp [merge]
  | f + 1, x :: xs, y :: ys => by
    rw [merge]
    split
    · exact (merge_perm f xs (y :: ys)).cons x
    · refine ((merge_perm f (x :: xs) ys).cons y).trans ?_
      simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm

/-- Merge adjacent pairs of a list of lists. -/
def mergePairs (f : ℕ) : List (List ℕ) → List (List ℕ)
  | a :: c :: rest => merge f a c :: mergePairs f rest
  | [a] => [a]
  | [] => []

theorem mergePairs_perm (f : ℕ) : ∀ ls : List (List ℕ), (mergePairs f ls).flatten.Perm ls.flatten
  | a :: c :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (merge_perm f a c).append (mergePairs_perm f rest)
  | [a] => by simp [mergePairs]
  | [] => by simp [mergePairs]

/-- Merge a list of lists in `rounds` rounds of pairwise merges. -/
def mergeRounds (f : ℕ) : ℕ → List (List ℕ) → List ℕ
  | 0, ls => ls.flatten
  | _ + 1, [] => []
  | _ + 1, [l] => l
  | k + 1, a :: c :: rest => mergeRounds f k (mergePairs f (a :: c :: rest))

theorem mergeRounds_perm (f : ℕ) : ∀ (k : ℕ) (ls : List (List ℕ)),
    (mergeRounds f k ls).Perm ls.flatten
  | 0, ls => by simp [mergeRounds]
  | _ + 1, [] => by simp [mergeRounds]
  | _ + 1, [l] => by simp [mergeRounds]
  | k + 1, a :: c :: rest => by
    rw [mergeRounds]
    exact (mergeRounds_perm f k _).trans (mergePairs_perm f _)

/-- Merge sort with fuel bounds. -/
def msort (f k : ℕ) (l : List ℕ) : List ℕ := mergeRounds f k (l.map fun x => [x])

theorem msort_perm (f k : ℕ) (l : List ℕ) : (msort f k l).Perm l := by
  refine (mergeRounds_perm f k _).trans ?_
  induction l with
  | nil => simp
  | cons x l ih => simpa using ih.cons x

/-- Whether a list is strictly increasing. -/
def strictlySorted : List ℕ → Bool
  | x :: y :: rest => Nat.blt x y && strictlySorted (y :: rest)
  | _ => true

theorem lt_of_strictlySorted : ∀ {x : ℕ} {l : List ℕ}, strictlySorted (x :: l) = true →
    ∀ y ∈ l, x < y
  | _, [], _ => by simp
  | x, y :: rest, h => by
    simp only [strictlySorted, Bool.and_eq_true, Nat.blt_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (lt_of_strictlySorted h.2 z hz)

theorem nodup_of_strictlySorted : ∀ {l : List ℕ}, strictlySorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (lt_of_strictlySorted h x hx), ?_⟩
    simp only [strictlySorted, Bool.and_eq_true] at h
    exact nodup_of_strictlySorted h.2

/-- The list of `count` values with `w`-bit fields packed in `x`. -/
def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 2 ^ w :: unpack w k (x >>> w)

/-! ### Distinctness of a cover -/

namespace Config

variable (C : Config) {k : ℕ}

/-- The output of a chunk: the codes of the elements of its part of the conjugation tree. -/
noncomputable def chunkOut (roots : Fin k → ℕ) (ch : Chunk k) : List ℕ :=
  C.run (roots ch.cls) ch.len ch.prog (C.startStack (roots ch.cls) ch.path) []

/-- The check of a chunk: the sorted values of `h` on its output are the packed list. -/
noncomputable def chunkOK (roots : Fin k → ℕ) (ch : Chunk k) : Bool :=
  decide (msort ch.len 32 ((C.chunkOut roots ch).map C.hval) = unpack C.w ch.len ch.hv)

/-- The final check: the values of `h` at the roots and the packed lists of the chunks merge into a
strictly increasing list. -/
noncomputable def finalOK (roots : Fin k → ℕ) (chunks : List (Chunk k)) (total : ℕ) : Bool :=
  strictlySorted (mergeRounds total 32
    (msort k 32 (List.ofFn fun c => C.hval (roots c)) :: chunks.map fun ch => unpack C.w ch.len ch.hv))

/-- The labeled entries of a cover: the roots, then the outputs of the chunks. -/
noncomputable def entries (roots : Fin k → ℕ) (chunks : List (Chunk k)) : List (Fin k × ℕ) :=
  List.ofFn (fun c => (c, roots c)) ++
    chunks.flatMap fun ch => (C.chunkOut roots ch).map fun x => (ch.cls, x)

theorem length_chunkOut (roots : Fin k → ℕ) (ch : Chunk k) : (C.chunkOut roots ch).length = ch.len :=
  by simp [chunkOut, length_run]

theorem length_entries (roots : Fin k → ℕ) (chunks : List (Chunk k)) :
    (C.entries roots chunks).length = k + (chunks.map Chunk.len).sum := by
  simp only [entries, List.length_append, List.length_ofFn, List.length_flatMap, List.length_map,
    length_chunkOut]

theorem countP_entries (roots : Fin k → ℕ) (chunks : List (Chunk k)) (c : Fin k) :
    (C.entries roots chunks).countP (fun e => e.1 = c) =
      1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum := by
  simp only [entries, List.countP_append]
  congr 1
  · rw [List.ofFn_eq_map, List.countP_map]
    have h : (List.finRange k).countP ((fun e : Fin k × ℕ => decide (e.1 = c)) ∘
        fun c' => (c', roots c')) = (List.finRange k).count c := by
      rw [List.count_eq_countP]
      congr 1
    rw [h, List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange c)]
  ·     induction chunks with
    | nil => simp
    | cons ch chunks ih =>
      simp only [List.flatMap_cons, List.countP_append, ih, List.filter_cons]
      by_cases h : ch.cls = c
      · simp [h, List.countP_map, length_chunkOut, Function.comp_def]
      · simp [h, List.countP_map, Function.comp_def]

/-- Accepted chunk checks and an accepted final check make the codes of a cover pairwise
distinct. -/
theorem nodup_entries (roots : Fin k → ℕ) (chunks : List (Chunk k)) (total : ℕ)
    (hch : ∀ ch ∈ chunks, C.chunkOK roots ch = true) (hfin : C.finalOK roots chunks total = true) :
    ((C.entries roots chunks).map Prod.snd).Nodup := by
  have hchunk (ch : Chunk k) (h : ch ∈ chunks) :
      ((C.chunkOut roots ch).map C.hval).Perm (unpack C.w ch.len ch.hv) := by
    have he := of_decide_eq_true (hch ch h)
    rw [← he]
    exact (msort_perm _ _ _).symm
  have hflat : ∀ cs : List (Chunk k), (∀ ch ∈ cs, ch ∈ chunks) →
      (((cs.flatMap fun ch => (C.chunkOut roots ch).map fun x => (ch.cls, x)).map Prod.snd).map
        C.hval).Perm (cs.map fun ch => unpack C.w ch.len ch.hv).flatten := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons ch cs ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons]
      refine List.Perm.append ?_ (ih fun c hc => hcs c (List.mem_cons_of_mem _ hc))
      simpa [Function.comp_def] using hchunk ch (hcs ch (List.mem_cons_self ..))
  have hperm : (((C.entries roots chunks).map Prod.snd).map C.hval).Perm
      (msort k 32 (List.ofFn fun c => C.hval (roots c)) ::
        chunks.map fun ch => unpack C.w ch.len ch.hv).flatten := by
    simp only [entries, List.map_append, List.flatten_cons]
    refine List.Perm.append ((msort_perm _ _ _).trans
      (by simp [List.map_ofFn, Function.comp_def])).symm ?_
    exact hflat chunks fun _ h => h
  have hn := nodup_of_strictlySorted hfin
  exact List.Nodup.of_map C.hval ((hperm.nodup_iff).mpr ((mergeRounds_perm _ _ _).nodup_iff.mp hn))

end Config

/-! ### Class sums through a permutation representation -/

section Group

variable {G : Type*} [Group G] [Fintype G] {n k : ℕ} (C : Config) (φ : G →* Equiv.Perm (Fin n))
  (gens : Fin C.r → G)

/-- The code of the product of the images of a word in the generators, computed from the codes of
the generators. -/
noncomputable def Config.wordCode (C : Config) (n : ℕ) (w : List (Fin C.r)) : ℕ :=
  w.foldr (fun a acc => conjCode C.b (C.gc.getD a 0) acc (permVals (1 : Equiv.Perm (Fin n))))
    (permCode C.b (1 : Equiv.Perm (Fin n)))

variable {C φ gens}

omit [Fintype G] in
theorem Config.wordCode_eq (hb : n ≤ 2 ^ C.b)
    (hgc : ∀ a : Fin C.r, C.gc.getD a 0 = permCode C.b (φ (gens a))) (w : List (Fin C.r)) :
    C.wordCode n w = permCode C.b (φ (w.map gens).prod) := by
  induction w with
  | nil => simp [Config.wordCode]
  | cons a w ih =>
    change conjCode C.b (C.gc.getD a 0) (C.wordCode n w) (permVals 1) = _
    rw [ih, hgc, conjCode_permCode hb, mul_one, List.map_cons, List.prod_cons, map_mul]

/-- Let `C` code the images under `φ : G → S_n` of generators `s_a` of `G`, let `roots` be the codes
of class representatives `r_c`, and let the chunk checks and the final check of a cover accept. If
`|G|` is at most the number of entries, then `|G|` is that number and every class function satisfies
`∑_{g ∈ G} f(g) = ∑_c n_c f(r_c)`, where `n_c` is one plus the number of steps of the chunks of the
class `c`. -/
theorem Config.classSum (hb : n ≤ 2 ^ C.b) (hr : 0 < C.r)
    (hgc : ∀ a : Fin C.r, C.gc.getD a 0 = permCode C.b (φ (gens a)))
    (hgp : ∀ a : Fin C.r, C.gp.getD a [] = permVals (φ (gens a))⁻¹)
    (rep : Fin k → G) (roots : Fin k → ℕ) (hroot : ∀ c, roots c = permCode C.b (φ (rep c)))
    (chunks : List (Chunk k)) (total : ℕ)
    (hch : ∀ ch ∈ chunks, C.chunkOK roots ch = true) (hfin : C.finalOK roots chunks total = true)
    (hcard : Fintype.card G ≤ k + (chunks.map Chunk.len).sum)
    {M : Type*} [AddCommMonoid M] (f : G → M) (hf : ∀ g x, f (x * g * x⁻¹) = f g) :
    Fintype.card G = k + (chunks.map Chunk.len).sum ∧
      ∑ g, f g = ∑ c, (1 + ((chunks.filter fun ch => ch.cls = c).map Chunk.len).sum) • f (rep c) := by
  have hconj (a : ℕ) (g : G) : C.conj a (permCode C.b (φ g)) =
      permCode C.b (φ (gens ⟨a % C.r, Nat.mod_lt _ hr⟩ * g * (gens ⟨a % C.r, Nat.mod_lt _ hr⟩)⁻¹)) := by
    have h1 := hgc ⟨a % C.r, Nat.mod_lt _ hr⟩
    have h2 := hgp ⟨a % C.r, Nat.mod_lt _ hr⟩
    simp only at h1 h2
    rw [Config.conj, h1, h2, conjCode_permCode hb, map_mul, map_mul, map_inv]
  have hE : ∀ e ∈ C.entries roots chunks, ∃ g, IsConj (rep e.1) g ∧ permCode C.b (φ g) = e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨rep c, IsConj.refl _, (hroot c).symm⟩
    · obtain ⟨ch, hch', he⟩ := List.mem_flatMap.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      let P : ℕ → Prop := fun x => ∃ g, IsConj (rep ch.cls) g ∧ permCode C.b (φ g) = x
      have hstep : ∀ a y, P y → P (C.conj a y) := by
        rintro a y ⟨g, hg, rfl⟩
        refine ⟨_, hg.trans (isConj_iff.mpr ⟨gens ⟨a % C.r, Nat.mod_lt _ hr⟩, rfl⟩), ?_⟩
        rw [hconj]
      have hroot' : P (roots ch.cls) := ⟨rep ch.cls, IsConj.refl _, (hroot _).symm⟩
      rcases C.run_mem hstep hroot' ch.len ch.prog _ [] (C.startStack_mem hstep hroot' ch.path) x hx
        with h | h
      · simp at h
      · exact h
  have hc := sum_eq_of_cover rep (fun g => permCode C.b (φ g)) (C.entries roots chunks) hE
    (C.nodup_entries roots chunks total hch hfin) (by rw [C.length_entries]; exact hcard) f hf
  rw [C.length_entries] at hc
  refine ⟨hc.1, ?_⟩
  rw [hc.2]
  simp only [C.countP_entries]

end Group

end OpenTanuki.RepresentationTheory.ClassCover
