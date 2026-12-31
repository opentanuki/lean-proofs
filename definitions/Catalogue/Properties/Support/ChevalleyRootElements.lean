import Catalogue.Support.SimpleGroupsLieType
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Verified computation with the root elements `x_α(t) = ∑_{k ≤ 3} t^k (ad b_α)^k / k!` of a
Chevalley basis `b_0, …, b_{d-1}` acting in the adjoint representation, as defined by
`Catalogue.SimpleGroupsLieType.ChevalleyData.rootElement`.

* Polynomials in two variables `t` and `u` with integer coefficients (`P2`), with their sums,
  products, and values in a commutative ring.
* The column `j` of `ad b_i` is read from the codes of the structure constants (`adCol`, sound by
  `val_adCol` when the codes have distinct keys); the vectors `(ad b_i)^k e_j` are computed as
  sparse vectors (`adPow`), and the column `j` of `x_i(s)` as a list of terms `c s^k` (`rcol`,
  sound by `cval_rcol`).
* A table of a root element lists its columns other than basis vectors (`ColTree`); `ColTree.ok`
  compares it with `rcol`.
* `checkEqT` applies two products of root elements, whose parameters are monomials `c t^a u^b`,
  to every basis vector and compares the results modulo `m`; by `rootProdM_eq` the two products
  then agree for all values of `t` and `u` in every field in which `m = 0`. -/

namespace Catalogue.Properties.ChevalleyRootElements

open Catalogue.SimpleGroupsLieType Matrix

/-! ### Polynomials in one variable -/

/-- A polynomial in one variable with integer coefficients, listed from the constant term. -/
abbrev Poly := List ℤ

namespace Poly

/-- The sum of two polynomials. -/
def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- The product of a polynomial by an integer. -/
def smul (c : ℤ) (p : Poly) : Poly := p.map (c * ·)

/-- The product of two polynomials. -/
def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- Whether every coefficient is divisible by `m`. -/
def zeroMod (m : ℕ) (p : Poly) : Bool := p.all fun c => c % (m : ℤ) == 0

variable {R : Type*} [CommRing R]

/-- The value of a polynomial at `u`. -/
def eval (u : R) : Poly → R
  | [] => 0
  | a :: p => a + u * eval u p

@[simp] theorem eval_nil (u : R) : eval u [] = 0 := rfl

@[simp] theorem eval_cons (u : R) (a : ℤ) (p : Poly) : eval u (a :: p) = a + u * eval u p := rfl

theorem eval_add (u : R) : ∀ p q : Poly, eval u (add p q) = eval u p + eval u q
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by simp only [add, eval_cons, eval_add u p q, Int.cast_add]; ring

theorem eval_smul (u : R) (c : ℤ) : ∀ p : Poly, eval u (smul c p) = c * eval u p
  | [] => by simp [smul]
  | a :: p => by
    have h := eval_smul u c p
    simp only [smul, List.map_cons, eval_cons] at h ⊢
    rw [h]; push_cast; ring

theorem eval_mul (u : R) : ∀ p q : Poly, eval u (mul p q) = eval u p * eval u q
  | [], q => by simp [mul]
  | a :: p, q => by
    simp only [mul, eval_add, eval_smul, eval_cons, eval_mul u p q, Int.cast_zero]; ring

theorem eval_eq_zero (m : ℕ) (hm : (m : R) = 0) (u : R) :
    ∀ p : Poly, zeroMod m p = true → eval u p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [zeroMod, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ha : (a : R) = 0 := by
      obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h.1
      rw [hc, Int.cast_mul, Int.cast_natCast, hm, zero_mul]
    have hp : eval u p = 0 := eval_eq_zero m hm u p (by simpa [zeroMod] using h.2)
    simp [ha, hp]

end Poly

/-! ### Polynomials in two variables -/

/-- A polynomial in two variables `t` and `u` with integer coefficients: the list of its
coefficients of `t^0, t^1, …`, each a polynomial in `u`. -/
abbrev P2 := List Poly

namespace P2

/-- The sum of two polynomials. -/
def add : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Poly.add a b :: add p q

/-- The product of a polynomial by an integer. -/
def smul (c : ℤ) (p : P2) : P2 := p.map (Poly.smul c)

/-- The product of a polynomial in `u` and a polynomial in `t` and `u`. -/
def mulPoly (a : Poly) (q : P2) : P2 := q.map (Poly.mul a)

/-- The product of two polynomials. -/
def mul : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add (mulPoly a q) ([] :: mul p q)

/-- The powers of a polynomial. -/
def pow (p : P2) : ℕ → P2
  | 0 => [[1]]
  | k + 1 => mul p (pow p k)

/-- Whether every coefficient is divisible by `m`. -/
def zeroMod (m : ℕ) (p : P2) : Bool := p.all (Poly.zeroMod m)

variable {R : Type*} [CommRing R]

/-- The value of a polynomial at `(t, u)`. -/
def eval (t u : R) : P2 → R
  | [] => 0
  | a :: p => Poly.eval u a + t * eval t u p

@[simp] theorem eval_nil (t u : R) : eval t u [] = 0 := rfl

@[simp] theorem eval_cons (t u : R) (a : Poly) (p : P2) :
    eval t u (a :: p) = Poly.eval u a + t * eval t u p := rfl

theorem eval_add (t u : R) : ∀ p q : P2, eval t u (add p q) = eval t u p + eval t u q
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by simp only [add, eval_cons, eval_add t u p q, Poly.eval_add]; ring

theorem eval_smul (t u : R) (c : ℤ) : ∀ p : P2, eval t u (smul c p) = c * eval t u p
  | [] => by simp [smul]
  | a :: p => by
    have h := eval_smul t u c p
    simp only [smul, List.map_cons, eval_cons, Poly.eval_smul] at h ⊢
    rw [h]; ring

theorem eval_mulPoly (t u : R) (a : Poly) : ∀ q : P2,
    eval t u (mulPoly a q) = Poly.eval u a * eval t u q
  | [] => by simp [mulPoly]
  | b :: q => by
    have h := eval_mulPoly t u a q
    simp only [mulPoly, List.map_cons, eval_cons, Poly.eval_mul] at h ⊢
    rw [h]; ring

theorem eval_mul (t u : R) : ∀ p q : P2, eval t u (mul p q) = eval t u p * eval t u q
  | [], q => by simp [mul]
  | a :: p, q => by
    simp only [mul, eval_add, eval_mulPoly, eval_cons, eval_mul t u p q, Poly.eval_nil]; ring

theorem eval_pow (t u : R) (p : P2) : ∀ k : ℕ, eval t u (pow p k) = eval t u p ^ k
  | 0 => by simp [pow]
  | k + 1 => by rw [pow, eval_mul, eval_pow t u p k, pow_succ']

theorem eval_eq_zero (m : ℕ) (hm : (m : R) = 0) (t u : R) :
    ∀ p : P2, zeroMod m p = true → eval t u p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [zeroMod, List.all_cons, Bool.and_eq_true] at h
    have hp : eval t u p = 0 := eval_eq_zero m hm t u p (by simpa [zeroMod] using h.2)
    simp [Poly.eval_eq_zero m hm u a h.1, hp]

end P2
/-! ### Sparse integer vectors -/

/-- A sparse vector with integer entries: a list of pairs `(r, c)`; its entry at `r` is the sum of
the values listed with the index `r`. -/
abbrev ZV := List (ℕ × ℤ)

namespace ZV

/-- The entry of a sparse vector at `r`. -/
def val : ZV → ℕ → ℤ
  | [], _ => 0
  | e :: v, r => (if e.1 = r then e.2 else 0) + val v r

/-- Adds a pair to a sparse vector, merging it with the pair of the same index if there is one. -/
def insert (e : ℕ × ℤ) : ZV → ZV
  | [] => [e]
  | f :: v => if f.1 = e.1 then (f.1, f.2 + e.2) :: v else f :: insert e v

/-- The sparse vector with the same entries and at most one pair for each index. -/
def collect (v : ZV) : ZV := v.foldr insert []

@[simp] theorem val_nil (r : ℕ) : val [] r = 0 := rfl

@[simp] theorem val_cons (e : ℕ × ℤ) (v : ZV) (r : ℕ) :
    val (e :: v) r = (if e.1 = r then e.2 else 0) + val v r := rfl

theorem val_append (v w : ZV) (r : ℕ) : val (v ++ w) r = val v r + val w r := by
  induction v with
  | nil => simp
  | cons e v ih => simp [ih, add_assoc]

theorem val_insert (e : ℕ × ℤ) (v : ZV) (r : ℕ) :
    val (insert e v) r = (if e.1 = r then e.2 else 0) + val v r := by
  induction v with
  | nil => simp [insert]
  | cons f v ih =>
    unfold insert
    split_ifs with h1 <;> simp_all
    omega

theorem val_collect (v : ZV) (r : ℕ) : val (collect v) r = val v r := by
  induction v with
  | nil => rfl
  | cons e v ih => simp only [collect, List.foldr_cons] at ih ⊢; rw [val_insert, ih, val_cons]

theorem mem_keys_insert {e : ℕ × ℤ} {v : ZV} {x : ℕ} (h : x ∈ (insert e v).map Prod.fst) :
    x ∈ v.map Prod.fst ∨ x = e.1 := by
  induction v with
  | nil => simp [insert] at h; exact Or.inr h
  | cons f v ih =>
    unfold insert at h
    split_ifs at h with h1
    · simp only [List.map_cons, List.mem_cons] at h ⊢; tauto
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases ih h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

theorem nodup_insert (e : ℕ × ℤ) {v : ZV} (h : (v.map Prod.fst).Nodup) :
    ((insert e v).map Prod.fst).Nodup := by
  induction v with
  | nil => simp [insert]
  | cons f v ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    unfold insert
    split_ifs with h1
    · simpa using h
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      rcases mem_keys_insert hm with h' | h'
      · exact h.1 h'
      · exact h1 h'

theorem nodup_collect (v : ZV) : ((collect v).map Prod.fst).Nodup := by
  induction v with
  | nil => simp [collect]
  | cons e v ih => simp only [collect, List.foldr_cons] at ih ⊢; exact nodup_insert e ih

theorem val_eq_zero_of_not_mem {v : ZV} {r : ℕ} (h : r ∉ v.map Prod.fst) : val v r = 0 := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem val_map_div (m : ℤ) {v : ZV} (h : (v.map Prod.fst).Nodup) (r : ℕ) :
    val (v.map fun e => (e.1, e.2 / m)) r = val v r / m := by
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, val_cons]
    by_cases he : e.1 = r
    · subst he
      have h0 := val_eq_zero_of_not_mem h.1
      have h1 : val (v.map fun e => (e.1, e.2 / m)) e.1 = 0 :=
        val_eq_zero_of_not_mem (by simpa [List.map_map, Function.comp_def] using h.1)
      simp [h0, h1]
    · simp [he, ih h.2]

end ZV

/-! ### Reading the structure constants -/

/-- Whether the codes are listed in strictly increasing order of their keys `c / 16`. -/
def keysSorted : List ℕ → Bool
  | a :: b :: l => decide (a / 16 < b / 16) && keysSorted (b :: l)
  | _ => true

theorem keysSorted_lt {a : ℕ} {l : List ℕ} (h : keysSorted (a :: l) = true) :
    ∀ c ∈ l, a / 16 < c / 16 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [keysSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (ih h.2 c hc)

theorem keysSorted_tail {a : ℕ} {l : List ℕ} (h : keysSorted (a :: l) = true) :
    keysSorted l = true := by
  cases l with
  | nil => rfl
  | cons b l => simp only [keysSorted, Bool.and_eq_true] at h; exact h.2

/-- In a list of codes with distinct keys, the value found for a key is the sum of the values of
the codes with that key. -/
theorem find_eq_sum (f : ℕ → ℤ) (κ : ℕ) : ∀ {l : List ℕ}, keysSorted l = true →
    ((l.find? fun c => c / 16 == κ).map f).getD 0 =
      (l.map fun c => if c / 16 = κ then f c else 0).sum
  | [], _ => rfl
  | a :: l, h => by
    have ih := find_eq_sum f κ (keysSorted_tail h)
    by_cases ha : a / 16 = κ
    · have hz : (l.map fun c => if c / 16 = κ then f c else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have := keysSorted_lt h c hc
        rw [ite_eq_right_iff]
        intro h'
        omega
      simp [ha, hz]
    · simp [ha, ih]

/-- The entries `(k, c)` with `k < d` of column `j` of the matrix of `ad b_i`, read from a list of
codes in the format of `ChevalleyData`: `c` is the coefficient of `b_k` in `[b_i, b_j]`. -/
def adCol (d : ℕ) (l : List ℕ) (i j : ℕ) : ZV :=
  l.filterMap fun c =>
    if c / 4096 % 256 = j ∧ c / 1048576 = i ∧ c / 1048576 < c / 4096 % 256 ∧ c / 16 % 256 < d then
      some (c / 16 % 256, ((c % 16 : ℕ) : ℤ) - 8)
    else if c / 1048576 = j ∧ c / 4096 % 256 = i ∧ c / 1048576 < c / 4096 % 256 ∧
        c / 16 % 256 < d then
      some (c / 16 % 256, -(((c % 16 : ℕ) : ℤ) - 8))
    else none

/-- The codes of the structure constants `[b_i, b_j]` and `[b_j, b_i]` that involve `b_i`. -/
def codesOf (l : List ℕ) (i : ℕ) : List ℕ :=
  l.filter fun c => c / 1048576 == i || c / 4096 % 256 == i

theorem adCol_codesOf (d : ℕ) (l : List ℕ) (i j : ℕ) : adCol d (codesOf l i) i j = adCol d l i j := by
  unfold adCol codesOf
  rw [List.filterMap_filter]
  congr 1
  funext c
  by_cases h : (c / 1048576 == i || c / 4096 % 256 == i) = true
  · simp only [h, ite_true]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    have h1 : ¬ (c / 1048576 = i ∨ c / 4096 % 256 = i) := by tauto
    simp only [Bool.or_eq_true, beq_iff_eq, h1, ite_false]
    split_ifs <;> first | rfl | omega

theorem val_filterMap (g : ℕ → Option (ℕ × ℤ)) (l : List ℕ) (r : ℕ) :
    ZV.val (l.filterMap g) r =
      (l.map fun c => match g c with | some x => if x.1 = r then x.2 else 0 | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.filterMap_cons]
    cases hc : g c with
    | none => simp [hc, ih]
    | some x => simp [hc, ih]

theorem sum_map_neg (l : List ℕ) (g : ℕ → ℤ) : (l.map fun c => -g c).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]; ring

/-- Let the codes of a Chevalley datum have distinct keys and indices below `256`. Then `adCol`
lists the entries of column `j` of `ad b_i`. -/
theorem val_adCol (D : ChevalleyData) (hs : keysSorted D.codes = true) {d : ℕ} (hd : d ≤ 256)
    (i j r : ℕ) (hi : i < 256) (hj : j < 256) (hr : r < d) :
    ZV.val (adCol d D.codes i j) r = D.bracket i j r := by
  unfold adCol
  rw [val_filterMap]
  have key : ∀ c : ℕ, (match (if c / 4096 % 256 = j ∧ c / 1048576 = i ∧
      c / 1048576 < c / 4096 % 256 ∧ c / 16 % 256 < d then
        some (c / 16 % 256, ((c % 16 : ℕ) : ℤ) - 8)
    else if c / 1048576 = j ∧ c / 4096 % 256 = i ∧ c / 1048576 < c / 4096 % 256 ∧
        c / 16 % 256 < d then some (c / 16 % 256, -(((c % 16 : ℕ) : ℤ) - 8)) else none) with
      | some x => if x.1 = r then x.2 else 0 | none => 0) =
      (if i < j then (if c / 16 = (i * 256 + j) * 256 + r then ((c % 16 : ℕ) : ℤ) - 8 else 0)
        else if j < i then -(if c / 16 = (j * 256 + i) * 256 + r then ((c % 16 : ℕ) : ℤ) - 8 else 0)
        else 0) := by
    intro c
    split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> first | rfl | omega
  simp only [key]
  unfold ChevalleyData.bracket ChevalleyData.lookup
  split_ifs with hij hji
  · rw [find_eq_sum _ _ hs]
  · rw [find_eq_sum _ _ hs, ← sum_map_neg]
  · simp

/-! ### Powers of `ad b_i` and the columns of the root elements -/

/-- The sparse vector `A v` for the matrix `A` of `ad b_i` restricted to the indices below `d`,
read from the codes `l`. -/
def adApply (d : ℕ) (l : List ℕ) (i : ℕ) (v : ZV) : ZV :=
  ZV.collect (v.flatMap fun e =>
    if e.1 < d then (adCol d l i e.1).map fun x => (x.1, x.2 * e.2) else [])

theorem val_map_mul (w : ZV) (c : ℤ) (r : ℕ) :
    ZV.val (w.map fun x => (x.1, x.2 * c)) r = ZV.val w r * c := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.map_cons, ZV.val_cons, ih]; split_ifs <;> ring

theorem val_flatMap (v : ZV) (F : ℕ × ℤ → ZV) (r : ℕ) :
    ZV.val (v.flatMap F) r = (v.map fun e => ZV.val (F e) r).sum := by
  induction v with
  | nil => rfl
  | cons e v ih => simp [List.flatMap_cons, ZV.val_append, ih]

/-- A sum over `Fin d` of a function supported at one index. -/
theorem sum_fin_ite {M : Type*} [AddCommMonoid M] (d n : ℕ) (f : Fin d → M) :
    (∑ l : Fin d, if n = l.val then f l else 0) = if h : n < d then f ⟨n, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro e; exact absurd (Fin.ext e.symm) hb
    · simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right_iff]
    intro e; exact absurd (e ▸ l.isLt) h

theorem sum_mul_val {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (v : ZV) (r : Fin d) :
    (∑ l : Fin d, A r l * ZV.val v l) =
      (v.map fun e => if h : e.1 < d then A r ⟨e.1, h⟩ * e.2 else 0).sum := by
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [ZV.val_cons, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [← sum_fin_ite d e.1 (fun l => A r l * e.2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp

/-- The hypotheses under which the codes `l` describe `ad b_i`: the codes of the datum have
distinct keys, its dimension is at most `256`, and `l` lists the codes that involve `b_i`. -/
structure CodesFor (D : ChevalleyData) (i : ℕ) (l : List ℕ) : Prop where
  sorted : keysSorted D.codes = true
  dim_le : D.dim ≤ 256
  lt : i < 256
  eq : l = codesOf D.codes i

theorem val_adApply {D : ChevalleyData} {i : ℕ} {l : List ℕ} (h : CodesFor D i l) (v : ZV)
    (r : Fin D.dim) :
    ZV.val (adApply D.dim l i v) r = ∑ k : Fin D.dim, D.ad i r k * ZV.val v k := by
  rw [sum_mul_val, adApply, ZV.val_collect, val_flatMap]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs with he
  · rw [val_map_mul, h.eq, adCol_codesOf,
      val_adCol D h.sorted h.dim_le i e.1 r h.lt (by have := h.dim_le; omega) r.isLt]
    rfl
  · rfl

/-- The sparse vectors `A^k e_j` for the matrix `A` of `ad b_i`. -/
def adPow (d : ℕ) (l : List ℕ) (i j : ℕ) : ℕ → ZV
  | 0 => [(j, 1)]
  | k + 1 => adApply d l i (adPow d l i j k)

theorem val_adPow {D : ChevalleyData} {i : ℕ} {l : List ℕ} (h : CodesFor D i l) (j : Fin D.dim) :
    ∀ (k : ℕ) (r : Fin D.dim), ZV.val (adPow D.dim l i j k) r = (D.ad i ^ k) r j
  | 0, r => by
    simp only [adPow, ZV.val_cons, ZV.val_nil, add_zero, pow_zero, Matrix.one_apply]
    by_cases hr : (j : ℕ) = r
    · have hjr : j = r := Fin.ext hr
      subst hjr; simp
    · have hjr : r ≠ j := fun e => hr (congrArg Fin.val e).symm
      simp [hr, hjr]
  | k + 1, r => by
    rw [adPow, val_adApply h, pow_succ', Matrix.mul_apply]
    simp only [val_adPow h j k]

theorem nodup_adPow (d : ℕ) (l : List ℕ) (i j : ℕ) :
    ∀ k : ℕ, ((adPow d l i j k).map Prod.fst).Nodup
  | 0 => by simp [adPow]
  | k + 1 => ZV.nodup_collect _

/-- The triples `(r, k, c)` of the columns: from `w = A^k e_j` on, the triples `(r, k, w_r / k!)`
and those of the following powers, `n` powers in all. -/
def rcolAux (d : ℕ) (l : List ℕ) (i : ℕ) : ℕ → ℕ → ZV → List (ℕ × ℕ × ℤ)
  | 0, _, _ => []
  | n + 1, k, w => (w.map fun e => (e.1, k, e.2 / (k.factorial : ℤ))) ++
      rcolAux d l i n (k + 1) (adApply d l i w)

/-- The column `j` of the root element `x_i(s) = ∑_{k ≤ 3} s^k A^k / k!`, as triples `(r, k, c)`
standing for `c s^k` in the row `r`. -/
def rcol (d : ℕ) (l : List ℕ) (i j : ℕ) : List (ℕ × ℕ × ℤ) :=
  rcolAux d l i 4 0 [(j, 1)]

section Columns

variable {K : Type*} [Field K]

/-- The entry at `r` of a column given by triples: the sum of `c s^k` over its triples
`(r, k, c)`. -/
def cval (s : K) : List (ℕ × ℕ × ℤ) → ℕ → K
  | [], _ => 0
  | x :: c, r => (if x.1 = r then (x.2.2 : K) * s ^ x.2.1 else 0) + cval s c r

theorem cval_append (s : K) (a b : List (ℕ × ℕ × ℤ)) (r : ℕ) :
    cval s (a ++ b) r = cval s a r + cval s b r := by
  induction a with
  | nil => simp [cval]
  | cons x a ih => simp only [List.cons_append, cval, ih]; ring

theorem cval_map (s : K) (w : ZV) (k : ℕ) (m : ℤ) (r : ℕ) :
    cval s (w.map fun e => (e.1, k, e.2 / m)) r =
      (ZV.val (w.map fun e => (e.1, e.2 / m)) r : K) * s ^ k := by
  induction w with
  | nil => simp [cval]
  | cons e w ih =>
    simp only [List.map_cons, cval, ih, ZV.val_cons, Int.cast_add]
    split_ifs <;> push_cast <;> ring

theorem cval_rcolAux {D : ChevalleyData} {i : ℕ} {l : List ℕ} (h : CodesFor D i l) (s : K)
    (j r : Fin D.dim) : ∀ (n k : ℕ), cval s (rcolAux D.dim l i n k (adPow D.dim l i j k)) r =
      ∑ m ∈ Finset.range n, ((((D.ad i ^ (k + m)) r j) / ((k + m).factorial : ℤ) : ℤ) : K) *
        s ^ (k + m)
  | 0, k => by simp [rcolAux, cval]
  | n + 1, k => by
    rw [rcolAux, cval_append, cval_map, ZV.val_map_div _ (nodup_adPow _ _ _ _ k)]
    have hn := cval_rcolAux h s j r n (k + 1)
    rw [show adApply D.dim l i (adPow D.dim l i j k) = adPow D.dim l i j (k + 1) from rfl, hn,
      Finset.sum_range_succ', val_adPow h j k r]
    simp only [add_zero, Nat.add_succ, Nat.succ_add]
    ring_nf

theorem rootElement_apply (D : ChevalleyData) (i : ℕ) (s : K) (r j : Fin D.dim) :
    D.rootElement K i s r j = ∑ m ∈ Finset.range 4,
      ((((D.ad i ^ m) r j) / (m.factorial : ℤ) : ℤ) : K) * s ^ m := by
  simp only [ChevalleyData.rootElement, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The triples of `rcol` describe the column `j` of the root element `x_i(s)`. -/
theorem cval_rcol {D : ChevalleyData} {i : ℕ} {l : List ℕ} (h : CodesFor D i l) (s : K)
    (j r : Fin D.dim) : cval s (rcol D.dim l i j) r = D.rootElement K i s r j := by
  rw [rootElement_apply, rcol, show [((j : ℕ), (1 : ℤ))] = adPow D.dim l i j 0 from rfl,
    cval_rcolAux h s j r 4 0]
  simp

end Columns

/-! ### Sparse vectors of polynomials -/

/-- A sparse vector whose entries are polynomials in `t` and `u`: a list of pairs `(r, p)`; its
entry at `r` is the sum of the polynomials listed with the index `r`. -/
abbrev SV := List (ℕ × P2)

namespace SV

/-- Adds a pair to a sparse vector, merging it with the pair of the same index if there is one. -/
def insert (e : ℕ × P2) : SV → SV
  | [] => [e]
  | f :: v => if f.1 = e.1 then (f.1, P2.add f.2 e.2) :: v else f :: insert e v

/-- The sparse vector with the same entries and at most one pair for each index. -/
def collect (v : SV) : SV := v.foldr insert []

/-- The negative of a sparse vector. -/
def neg (v : SV) : SV := v.map fun e => (e.1, P2.smul (-1) e.2)

/-- Whether every coefficient of every entry is divisible by `m`. -/
def zeroMod (m : ℕ) (v : SV) : Bool := v.all fun e => P2.zeroMod m e.2

variable {K : Type*} [CommRing K]

/-- The vector of `K^d` with the entries of a sparse vector evaluated at `(t, u)`; the pairs of
index at least `d` are ignored. -/
def eval (d : ℕ) (t u : K) : SV → Fin d → K
  | [] => 0
  | e :: v => (fun r => if e.1 = r.val then P2.eval t u e.2 else 0) + eval d t u v

@[simp] theorem eval_nil (d : ℕ) (t u : K) : eval d t u [] = 0 := rfl

theorem eval_cons (d : ℕ) (t u : K) (e : ℕ × P2) (v : SV) (r : Fin d) :
    eval d t u (e :: v) r = (if e.1 = r.val then P2.eval t u e.2 else 0) + eval d t u v r := rfl

theorem eval_append (d : ℕ) (t u : K) (v w : SV) : eval d t u (v ++ w) = eval d t u v + eval d t u w := by
  induction v with
  | nil => simp
  | cons e v ih => simp only [List.cons_append, eval, ih]; abel

theorem eval_insert (d : ℕ) (t u : K) (e : ℕ × P2) (v : SV) :
    eval d t u (insert e v) = eval d t u [e] + eval d t u v := by
  induction v with
  | nil => simp [insert, eval]
  | cons f v ih =>
    funext r
    unfold insert
    split_ifs with h1
    · simp only [eval_cons, eval_nil, Pi.add_apply, Pi.zero_apply, P2.eval_add, h1]
      split_ifs <;> ring
    · have := congrFun ih r
      simp only [eval_cons, Pi.add_apply] at this ⊢
      rw [this]; simp only [eval_nil, Pi.zero_apply]; ring

theorem eval_collect (d : ℕ) (t u : K) (v : SV) : eval d t u (collect v) = eval d t u v := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    simp only [collect, List.foldr_cons] at ih ⊢
    rw [eval_insert, ih]
    funext r; simp [eval_cons]

theorem eval_neg (d : ℕ) (t u : K) (v : SV) : eval d t u (neg v) = -eval d t u v := by
  induction v with
  | nil => simp [neg]
  | cons e v ih =>
    funext r
    have := congrFun ih r
    simp only [neg, List.map_cons, eval_cons, Pi.neg_apply, P2.eval_smul] at this ⊢
    rw [this]; split_ifs <;> push_cast <;> ring

theorem eval_eq_zero (d m : ℕ) (hm : (m : K) = 0) (t u : K) :
    ∀ v : SV, zeroMod m v = true → eval d t u v = 0
  | [], _ => rfl
  | e :: v, h => by
    simp only [zeroMod, List.all_cons, Bool.and_eq_true] at h
    have hv := eval_eq_zero d m hm t u v (by simpa [zeroMod] using h.2)
    funext r
    simp [eval_cons, P2.eval_eq_zero m hm t u e.2 h.1, hv]

theorem eval_flatMap (d : ℕ) (t u : K) (v : SV) (F : ℕ × P2 → SV) (r : Fin d) :
    eval d t u (v.flatMap F) r = (v.map fun e => eval d t u (F e) r).sum := by
  induction v with
  | nil => rfl
  | cons e v ih => simp [List.flatMap_cons, eval_append, ih]

theorem mulVec_eval (d : ℕ) (t u : K) (M : Matrix (Fin d) (Fin d) K) (v : SV) (r : Fin d) :
    (M *ᵥ eval d t u v) r =
      (v.map fun e => if h : e.1 < d then M r ⟨e.1, h⟩ * P2.eval t u e.2 else 0).sum := by
  induction v with
  | nil => simp [Matrix.mulVec, dotProduct]
  | cons e v ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [Matrix.mulVec, dotProduct, eval_cons, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← sum_fin_ite d e.1 (fun l => M r l * P2.eval t u e.2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp

end SV

/-! ### Basis vectors -/

theorem eval_basis {K : Type*} [CommRing K] (d : ℕ) (t u : K) (j : Fin d) :
    SV.eval d t u [((j : ℕ), [[1]])] = Pi.single j 1 := by
  funext r
  simp only [SV.eval_cons, SV.eval_nil, Pi.zero_apply, add_zero, P2.eval_cons, P2.eval_nil,
    Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, Int.cast_one, Pi.single_apply]
  by_cases hr : (j : ℕ) = r
  · have hjr : j = r := Fin.ext hr
    subst hjr; simp
  · have hjr : r ≠ j := fun e => hr (congrArg Fin.val e).symm
    simp [hr, hjr]

/-! ### Tables of root elements -/

/-- A binary search tree of the columns `j` of a root element `x_i(s)` with `x_i(s) e_j ≠ e_j`:
each node holds the index `j` and the encoded terms of `x_i(s) e_j - e_j`. -/
inductive ColTree
  /-- The empty tree. -/
  | leaf
  /-- A node with the index `key` and its terms, between two subtrees. -/
  | node (left : ColTree) (key : ℕ) (terms : List ℕ) (right : ColTree)

/-- The terms stored at the index `j`, or none. -/
def ColTree.find (j : ℕ) : ColTree → List ℕ
  | leaf => []
  | node l k ts r => if j < k then find j l else if k < j then find j r else ts

/-- A term `c s^k` in the row `r`, encoded as the number `256 r + 64 k + (c + 32)`. -/
def decodeTerm (n : ℕ) : ℕ × ℕ × ℤ := (n / 256, n / 64 % 4, ((n % 64 : ℕ) : ℤ) - 32)

/-- The column `j` of the root element of a table, as triples `(r, k, c)` standing for `c s^k` in
the row `r`. -/
def ColTree.col (tab : ColTree) (j : ℕ) : List (ℕ × ℕ × ℤ) :=
  (j, 0, 1) :: (tab.find j).map decodeTerm

/-- Whether a table describes the root element `x_i(s)` read from the codes `l`: its column `j`
is `rcol` for every `j < d`. -/
def ColTree.ok (d : ℕ) (l : List ℕ) (i : ℕ) (tab : ColTree) : Bool :=
  (List.range d).all fun j => decide (rcol d l i j = tab.col j)

/-! ### Monomial parameters -/

/-- The value `c t^a u^b` of a monomial `(c, a, b)`. -/
def monoEval {K : Type*} [CommRing K] (t u : K) (m : ℤ × ℕ × ℕ) : K :=
  m.1 * t ^ m.2.1 * u ^ m.2.2

/-- The product `c t^a u^b q` of a monomial and a polynomial. -/
def mulMono (c : ℤ) (a b : ℕ) (q : P2) : P2 :=
  List.replicate a [] ++ q.map fun r => List.replicate b 0 ++ Poly.smul c r

theorem Poly.eval_replicate {K : Type*} [CommRing K] (u : K) (b : ℕ) (p : Poly) :
    Poly.eval u (List.replicate b 0 ++ p) = u ^ b * Poly.eval u p := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.replicate_succ, List.cons_append, Poly.eval_cons, ih]; push_cast; ring

theorem P2.eval_replicate {K : Type*} [CommRing K] (t u : K) (a : ℕ) (q : P2) :
    P2.eval t u (List.replicate a [] ++ q) = t ^ a * P2.eval t u q := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.cons_append, P2.eval_cons, ih]; simp; ring

theorem eval_mulMono {K : Type*} [CommRing K] (t u : K) (c : ℤ) (a b : ℕ) (q : P2) :
    P2.eval t u (mulMono c a b q) = c * t ^ a * u ^ b * P2.eval t u q := by
  rw [mulMono, P2.eval_replicate]
  have : ∀ q : P2, P2.eval t u (q.map fun r => List.replicate b 0 ++ Poly.smul c r) =
      c * u ^ b * P2.eval t u q := by
    intro q
    induction q with
    | nil => simp
    | cons r q ih =>
      simp only [List.map_cons, P2.eval_cons, ih, Poly.eval_replicate, Poly.eval_smul]; ring
  rw [this]; ring

/-- The sparse vector `x(c t^a u^b) v` for the root element `x(s)` of a table. -/
def applyRootT (d : ℕ) (tab : ColTree) (m : ℤ × ℕ × ℕ) (v : SV) : SV :=
  SV.collect (v.flatMap fun e => if e.1 < d then
    e :: (tab.find e.1).map fun n =>
      ((decodeTerm n).1, mulMono ((decodeTerm n).2.2 * m.1 ^ (decodeTerm n).2.1)
        ((decodeTerm n).2.1 * m.2.1) ((decodeTerm n).2.1 * m.2.2) e.2) else [])

theorem eval_terms {K : Type*} [Field K] (d : ℕ) (t u : K) (m : ℤ × ℕ × ℕ) (ts : List ℕ)
    (j : ℕ) (q : P2) (r : Fin d) :
    SV.eval d t u ((j, q) :: ts.map fun n =>
      ((decodeTerm n).1, mulMono ((decodeTerm n).2.2 * m.1 ^ (decodeTerm n).2.1)
        ((decodeTerm n).2.1 * m.2.1) ((decodeTerm n).2.1 * m.2.2) q)) r =
      cval (monoEval t u m) ((j, 0, 1) :: ts.map decodeTerm) r * P2.eval t u q := by
  rw [SV.eval_cons, cval]
  have : SV.eval d t u (ts.map fun n =>
      ((decodeTerm n).1, mulMono ((decodeTerm n).2.2 * m.1 ^ (decodeTerm n).2.1)
        ((decodeTerm n).2.1 * m.2.1) ((decodeTerm n).2.1 * m.2.2) q)) r =
      cval (monoEval t u m) (ts.map decodeTerm) r * P2.eval t u q := by
    induction ts with
    | nil => simp [cval]
    | cons n ts ih =>
      simp only [List.map_cons, SV.eval_cons, ih, cval, eval_mulMono, monoEval]
      split_ifs <;> push_cast <;> ring
  rw [this]
  split_ifs <;> simp [add_mul]

/-- Tables of the root elements `x_0(s), …, x_{n-1}(s)` of a Chevalley datum whose codes have
distinct keys and whose dimension is at most `256`. -/
structure TablesFor (D : ChevalleyData) (tabs : List ColTree) : Prop where
  sorted : keysSorted D.codes = true
  dim_le : D.dim ≤ 256
  len_le : tabs.length ≤ 256
  ok : ∀ i < tabs.length, ColTree.ok D.dim (codesOf D.codes i) i (tabs.getD i .leaf) = true

theorem eval_applyRootT {K : Type*} [Field K] {D : ChevalleyData} {tabs : List ColTree}
    (h : TablesFor D tabs) {i : ℕ} (hi : i < tabs.length) (t u : K) (m : ℤ × ℕ × ℕ) (v : SV) :
    SV.eval D.dim t u (applyRootT D.dim (tabs.getD i .leaf) m v) =
      D.rootElement K i (monoEval t u m) *ᵥ SV.eval D.dim t u v := by
  have hc : CodesFor D i (codesOf D.codes i) :=
    ⟨h.sorted, h.dim_le, lt_of_lt_of_le hi h.len_le, rfl⟩
  have hok := h.ok i hi
  simp only [ColTree.ok, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hok
  funext r
  rw [applyRootT, SV.eval_collect, SV.eval_flatMap, SV.mulVec_eval]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs with he
  · have h1 := eval_terms D.dim t u m ((tabs.getD i .leaf).find e.1) e.1 e.2 r
    rw [show ((e.1, e.2) : ℕ × P2) = e from rfl] at h1
    rw [h1, show ((e.1, 0, 1) :: ((tabs.getD i .leaf).find e.1).map decodeTerm) =
      (tabs.getD i .leaf).col e.1 from rfl, ← hok e.1 he, cval_rcol hc _ ⟨e.1, he⟩ r]
  · rfl

/-- The product of the root elements `x_{i_1}(m_1) ⋯ x_{i_n}(m_n)` of a list of pairs `(i, m)` of
an index and a monomial, evaluated at `(t, u)`. -/
def rootProdM (D : ChevalleyData) (K : Type*) [Field K] (t u : K) (fs : List (ℕ × ℤ × ℕ × ℕ)) :
    Matrix (Fin D.dim) (Fin D.dim) K :=
  (fs.map fun f => D.rootElement K f.1 (monoEval t u f.2)).prod

/-- The sparse vector `x_{i_1}(m_1) ⋯ x_{i_n}(m_n) v`, with the root elements read from the
tables. -/
def applyAllT (d : ℕ) (tabs : List ColTree) (fs : List (ℕ × ℤ × ℕ × ℕ)) (v : SV) : SV :=
  fs.foldr (fun f w => applyRootT d (tabs.getD f.1 .leaf) f.2 w) v

theorem eval_applyAllT {K : Type*} [Field K] {D : ChevalleyData} {tabs : List ColTree}
    (h : TablesFor D tabs) (t u : K) (v : SV) :
    ∀ fs : List (ℕ × ℤ × ℕ × ℕ), (∀ f ∈ fs, f.1 < tabs.length) →
      SV.eval D.dim t u (applyAllT D.dim tabs fs v) = rootProdM D K t u fs *ᵥ SV.eval D.dim t u v
  | [], _ => by simp [applyAllT, rootProdM]
  | f :: fs, hf => by
    have ih := eval_applyAllT h t u v fs fun g hg => hf g (List.mem_cons_of_mem _ hg)
    simp only [applyAllT, List.foldr_cons] at ih ⊢
    rw [eval_applyRootT h (hf f List.mem_cons_self), ih]
    simp only [rootProdM, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

/-- The check that `x_{i_1}(m_1) ⋯ x_{i_n}(m_n) = x_{j_1}(m'_1) ⋯ x_{j_k}(m'_k)` holds for all
values of `t` and `u` in every field of characteristic `m`, with the root elements read from
tables: both sides are applied to each basis vector, and the coefficients of the difference are
divisible by `m`. -/
def checkEqT (d : ℕ) (tabs : List ColTree) (m : ℕ) (lhs rhs : List (ℕ × ℤ × ℕ × ℕ)) : Bool :=
  (lhs ++ rhs).all (fun f => decide (f.1 < tabs.length)) &&
    (List.range d).all fun j => SV.zeroMod m (SV.collect
      (applyAllT d tabs lhs [(j, [[1]])] ++ SV.neg (applyAllT d tabs rhs [(j, [[1]])])))

/-- Let `tabs` be tables of the root elements of a Chevalley datum, and let `checkEqT` accept two
lists of root elements with monomial parameters. Then their products agree, for all values `t`
and `u` in every field `K` in which `m = 0`. -/
theorem rootProdM_eq {D : ChevalleyData} {tabs : List ColTree} (h : TablesFor D tabs)
    {m : ℕ} {lhs rhs : List (ℕ × ℤ × ℕ × ℕ)} (hc : checkEqT D.dim tabs m lhs rhs = true)
    (K : Type*) [Field K] (hm : (m : K) = 0) (t u : K) :
    rootProdM D K t u lhs = rootProdM D K t u rhs := by
  simp only [checkEqT, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlen, hcol⟩ := hc
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hz := SV.eval_eq_zero D.dim m hm t u _ (hcol j (List.mem_range.mpr j.isLt))
  rw [SV.eval_collect, SV.eval_append, SV.eval_neg, add_neg_eq_zero,
    eval_applyAllT h t u _ lhs fun f hf => hlen f (List.mem_append_left _ hf),
    eval_applyAllT h t u _ rhs fun f hf => hlen f (List.mem_append_right _ hf), eval_basis] at hz
  exact hz

end Catalogue.Properties.ChevalleyRootElements
