import OpenTanuki.RepresentationTheory.CoxeterSources

/-! Square matrices stored as lists of rows, for products that the kernel evaluates as data.

A `d × d` matrix over a commutative ring `R` is stored as the list of its rows (`ofRows`). The
product of two stored matrices is computed by dot products of rows with columns (`mulL`), and
`ofRows` turns it into the product of matrices for well-formed lists of `d` rows of length `d`
(`ofRows_mulL`). The trace of a product of the matrices `A_{a_1} ⋯ A_{a_l}` of a matrix source is
then computed by multiplying lists (`matSource_character_eq_of_rows`), and the relations
`(A_i A_j)^{m_{ij}} = 1` of a Coxeter matrix are checked on lists as well
(`isLiftable_of_rows`). -/

namespace OpenTanuki.RepresentationTheory

open Matrix

variable {R : Type*} [CommRing R]

/-- The `d × d` matrix whose rows are the given lists, padded with zeros. -/
def ofRows (d : ℕ) (L : List (List R)) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- A list of `d` rows of length `d`. -/
def WF (d : ℕ) (L : List (List R)) : Prop := L.length = d ∧ ∀ r ∈ L, r.length = d

/-- The sum of the products of corresponding entries of two lists. -/
def dotL : List R → List R → R
  | a :: u, b :: v => a * b + dotL u v
  | _, _ => 0

/-- The column `j` of a list of rows. -/
def colL (L : List (List R)) (j : ℕ) : List R := L.map fun r => r.getD j 0

/-- The product of two lists of rows. -/
def mulL (d : ℕ) (L M : List (List R)) : List (List R) :=
  L.map fun r => (List.range d).map fun j => dotL r (colL M j)

/-- The identity as a list of rows. -/
def oneL (d : ℕ) : List (List R) :=
  (List.range d).map fun i => (List.range d).map fun j => if i = j then 1 else 0

/-- The product of a list of lists of rows. -/
def prodL (d : ℕ) (Ls : List (List (List R))) : List (List R) := Ls.foldr (mulL d) (oneL d)

/-- The power of a list of rows. -/
def powL (d : ℕ) (L : List (List R)) : ℕ → List (List R)
  | 0 => oneL d
  | k + 1 => mulL d (powL d L k) L

/-- The trace of a list of rows. -/
def traceL (d : ℕ) (L : List (List R)) : R :=
  ((List.range d).map fun i => (L.getD i []).getD i 0).sum

theorem dotL_eq : ∀ {d : ℕ} (u v : List R), u.length = d → v.length = d →
    dotL u v = ∑ k : Fin d, u.getD k 0 * v.getD k 0
  | 0, [], [], _, _ => by simp [dotL]
  | d + 1, a :: u, b :: v, hu, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    rw [dotL, Fin.sum_univ_succ, dotL_eq u v hu hv]
    simp
  | 0, _ :: _, _, hu, _ => by simp at hu
  | 0, [], _ :: _, _, hv => by simp at hv
  | _ + 1, [], _, hu, _ => by simp at hu
  | _ + 1, _ :: _, [], _, hv => by simp at hv

theorem wf_mulL {d : ℕ} {L M : List (List R)} (hL : WF d L) : WF d (mulL d L M) := by
  refine ⟨by simp [mulL, hL.1], fun r hr => ?_⟩
  simp only [mulL, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

theorem wf_oneL (d : ℕ) : WF d (oneL (R := R) d) := by
  refine ⟨by simp [oneL], fun r hr => ?_⟩
  simp only [oneL, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

theorem ofRows_mulL {d : ℕ} {L M : List (List R)} (hL : WF d L) (hM : WF d M) :
    ofRows d (mulL d L M) = ofRows d L * ofRows d M := by
  ext i j
  have hi : (i : ℕ) < L.length := by rw [hL.1]; exact i.isLt
  have hr : L[(i : ℕ)].length = d := hL.2 _ (List.getElem_mem _)
  have hc : (colL M j).length = d := by simp [colL, hM.1]
  have h1 : (mulL d L M).getD i [] = (List.range d).map fun j => dotL L[(i : ℕ)] (colL M j) := by
    simp [mulL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [ofRows, of_apply, mul_apply, h1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [dotL_eq _ _ hr hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < M.length := by rw [hM.1]; exact k.isLt
  simp [colL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hk]

theorem ofRows_oneL (d : ℕ) : ofRows d (oneL (R := R) d) = 1 := by
  ext i j
  simp [ofRows, oneL, one_apply, List.getD_eq_getElem?_getD, Fin.ext_iff]

theorem wf_prodL {d : ℕ} : ∀ Ls : List (List (List R)), (∀ L ∈ Ls, WF d L) → WF d (prodL d Ls)
  | [], _ => wf_oneL d
  | L :: _, h => wf_mulL (h L (List.mem_cons_self ..))

theorem ofRows_prodL {d : ℕ} : ∀ Ls : List (List (List R)), (∀ L ∈ Ls, WF d L) →
    ofRows d (prodL d Ls) = (Ls.map (ofRows d)).prod
  | [], _ => ofRows_oneL d
  | L :: Ls, h => by
    have hLs : ∀ L' ∈ Ls, WF d L' := fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    change ofRows d (mulL d L (prodL d Ls)) = _
    rw [ofRows_mulL (h L (List.mem_cons_self ..)) (wf_prodL Ls hLs), ofRows_prodL Ls hLs]
    rfl

theorem ofRows_powL {d : ℕ} {L : List (List R)} (hL : WF d L) :
    ∀ k, ofRows d (powL d L k) = ofRows d L ^ k
  | 0 => ofRows_oneL d
  | k + 1 => by
    have hw : WF d (powL d L k) := by
      cases k with
      | zero => exact wf_oneL d
      | succ k => exact wf_mulL (L := powL d L k) (by
          induction k with
          | zero => exact wf_oneL d
          | succ k ih => exact wf_mulL ih)
    rw [powL, ofRows_mulL hw hL, ofRows_powL hL k, pow_succ]

theorem trace_ofRows (d : ℕ) (L : List (List R)) : (ofRows d L).trace = traceL d L := by
  simp only [Matrix.trace, Matrix.diag, ofRows, of_apply, traceL]
  rw [Fin.sum_univ_eq_sum_range (fun i => (L.getD i []).getD i 0), Finset.sum_range,
    ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- Whether a list consists of `d` rows of length `d`. -/
def wfB (d : ℕ) (L : List (List R)) : Bool := L.length == d && L.all fun r => r.length == d

omit [CommRing R] in
theorem wf_of_wfB {d : ℕ} {L : List (List R)} (h : wfB d L = true) : WF d L := by
  simp only [wfB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- Let the matrices of the simple reflections be given by lists of rows on which the relations
`(A_i A_j)^{m_{ij}} = 1` hold. Then they satisfy the Coxeter relations. -/
theorem isLiftable_of_rows {d : ℕ} (AL : B → List (List R)) (hwf : ∀ a, wfB d (AL a) = true)
    (h : ∀ i i', powL d (mulL d (AL i) (AL i')) (M i i') = oneL d) :
    M.IsLiftable fun a => ofRows d (AL a) := by
  intro i i'
  rw [← ofRows_mulL (wf_of_wfB (hwf i)) (wf_of_wfB (hwf i')),
    ← ofRows_powL (wf_mulL (wf_of_wfB (hwf i))), h, ofRows_oneL]

/-- Let the traces of the products of the lists of rows along the words `w_c` be `v_c`. Then the
character of the matrix source at `s_{w_c}` is `ι(v_c)`. -/
theorem matSource_character_eq_of_rows (ι : R →+* ℂ) {d k : ℕ} (AL : B → List (List R))
    (hwf : ∀ a, wfB d (AL a) = true) (h : M.IsLiftable fun a => ofRows d (AL a))
    (words : Fin k → List B) (v : Fin k → R)
    (hv : ∀ c, traceL d (prodL d ((words c).map AL)) = v c) (c : Fin k) :
    (matSource cs ι (fun a => ofRows d (AL a)) h).character (cs.wordProd (words c)) = ι (v c) := by
  rw [matSource_character_wordProd, ← hv, ← trace_ofRows,
    ofRows_prodL _ (fun L hL => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hL
      exact wf_of_wfB (hwf a)), List.map_map]
  rfl

end OpenTanuki.RepresentationTheory
