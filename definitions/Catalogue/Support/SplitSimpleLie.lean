import Catalogue.Support.CliffordLie

/-! Helpers for the split simple Lie algebras and their truncated current algebras.

* `SplitSimpleLie.coeff v c` is the coefficient at the index `c` of a formal integer combination
  `v`, a list of pairs `(index, coefficient)`, and `SplitSimpleLie.combine v f` is the combination
  `∑_{(m, x) ∈ v} x f(m)` of the combinations `f m`.
* `SplitSimpleLie.lieCheck d br` checks, for brackets `br a b` of basis elements given as formal
  combinations, that the indices are below `d`, that the bracket is alternating, and that the
  Jacobi identity holds on every triple of basis elements. `SplitSimpleLie.lie_tensor_of_lieCheck`
  turns a successful check into the alternation and the Jacobi equations of the structure constants
  `coeff (br a b) c`, over every commutative ring.
* `StructAlg.trace_mul_mul` computes `tr(L_x L_y)`, for the left multiplications `L_x` of
  `StructAlg R T`, in the standard basis, and `StructAlg.killingForm_eq_trace` identifies it with
  the Killing form when the product is a Lie bracket. -/

namespace Catalogue

open OpenTanuki Finset

namespace SplitSimpleLie

/-- The coefficient at the index `c` of the formal integer combination `v`, a list of pairs
`(index, coefficient)`: the sum of the coefficients listed with index `c`. -/
def coeff (v : List (ℕ × ℤ)) (c : ℕ) : ℤ :=
  (v.map fun p => if p.1 = c then p.2 else 0).sum

/-- The combination `∑_{(m, x) ∈ v} x f(m)` of the formal combinations `f m`. -/
def combine (v : List (ℕ × ℤ)) (f : ℕ → List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  v.flatMap fun p => (f p.1).map fun q => (q.1, p.2 * q.2)

/-- For brackets `br a b` of the basis elements with indices `a, b < d`, given as formal
combinations: every index that occurs is below `d`, `[b_a, b_a] = 0`, `[b_a, b_b] = -[b_b, b_a]`,
and `[b_a, [b_b, b_c]] = [[b_a, b_b], b_c] + [b_b, [b_a, b_c]]`. The combinations are compared at
the indices that occur in them, since all other coefficients are `0`. -/
def lieCheckWith (d : ℕ) (br : ℕ → ℕ → List (ℕ × ℤ)) : Bool :=
  (List.range d).all fun a => (List.range d).all fun b =>
    (br a b).all (fun p => decide (p.1 < d)) &&
    (br a a).all (fun p => decide (coeff (br a a) p.1 = 0)) &&
    (br a b ++ br b a).all (fun p => decide (coeff (br a b) p.1 = -coeff (br b a) p.1)) &&
    (List.range d).all fun c =>
      let l := combine (br b c) (br a)
      let r₁ := combine (br a b) fun m => br m c
      let r₂ := combine (br a c) (br b)
      (l ++ r₁ ++ r₂).all fun p => decide (coeff l p.1 = coeff r₁ p.1 + coeff r₂ p.1)

/-- The table of the brackets `br a b` for `a, b < d`, row by row. -/
def bracketTable (d : ℕ) (br : ℕ → ℕ → List (ℕ × ℤ)) : List (List (List (ℕ × ℤ))) :=
  (List.range d).map fun a => (List.range d).map fun b => br a b

/-- The entry of a table of brackets in row `a` and column `b`. -/
def tableEntry (tbl : List (List (List (ℕ × ℤ)))) (a b : ℕ) : List (ℕ × ℤ) :=
  (tbl.getD a []).getD b []

/-- `lieCheckWith` applied to the table of the brackets `br a b`, which is computed once. -/
def lieCheck (d : ℕ) (br : ℕ → ℕ → List (ℕ × ℤ)) : Bool :=
  lieCheckWith d (tableEntry (bracketTable d br))

/-- The entries of the table of brackets are the brackets. -/
theorem tableEntry_bracketTable {d : ℕ} (br : ℕ → ℕ → List (ℕ × ℤ)) {a b : ℕ} (ha : a < d)
    (hb : b < d) : tableEntry (bracketTable d br) a b = br a b := by
  simp only [tableEntry, bracketTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ha, List.getElem?_range hb, Option.map_some, Option.getD_some]

/-- The coefficient at an index that does not occur in a combination is `0`. -/
theorem coeff_eq_zero {v : List (ℕ × ℤ)} {c : ℕ} (h : ∀ p ∈ v, p.1 ≠ c) : coeff v c = 0 := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [coeff, List.map_cons, List.sum_cons] at ih ⊢
    have hp : ¬p.1 = c := h p (List.mem_cons_self ..)
    simp only [hp, ↓reduceIte, ih fun q hq => h q (List.mem_cons_of_mem _ hq), add_zero]

/-- A check of an equation between coefficients at the indices that occur in the combinations
proves it at every index. -/
theorem forall_of_all {v : List (ℕ × ℤ)} {P : ℕ → Prop} [DecidablePred P]
    (h : v.all (fun p => decide (P p.1)) = true) (h₀ : ∀ c, (∀ p ∈ v, p.1 ≠ c) → P c) (c : ℕ) :
    P c := by
  by_cases hc : ∃ p ∈ v, p.1 = c
  · obtain ⟨p, hp, rfl⟩ := hc
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · exact h₀ c fun p hp hpc => hc ⟨p, hp, hpc⟩

/-- The coefficients of a combination appended to another add up. -/
theorem coeff_append (v w : List (ℕ × ℤ)) (c : ℕ) : coeff (v ++ w) c = coeff v c + coeff w c := by
  simp only [coeff, List.map_append, List.sum_append]

/-- The coefficients of a combination multiplied by `x` are multiplied by `x`. -/
theorem coeff_map_mul (w : List (ℕ × ℤ)) (x : ℤ) (e : ℕ) :
    coeff (w.map fun q => (q.1, x * q.2)) e = x * coeff w e := by
  induction w with
  | nil => simp [coeff]
  | cons q w ih =>
    simp only [coeff, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    split_ifs <;> simp

/-- The coefficients of `combine v f`. -/
theorem coeff_combine (v : List (ℕ × ℤ)) (f : ℕ → List (ℕ × ℤ)) (e : ℕ) :
    coeff (combine v f) e = (v.map fun p => p.2 * coeff (f p.1) e).sum := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [combine, List.flatMap_cons, coeff_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih, coeff_map_mul]

/-- A sum over `Fin d` against the coefficients of a combination whose indices are below `d`. -/
theorem sum_coeff_mul {d : ℕ} (v : List (ℕ × ℤ)) (hv : ∀ p ∈ v, p.1 < d) (f : ℕ → ℤ) :
    ∑ m : Fin d, coeff v m * f m = (v.map fun p => p.2 * f p.1).sum := by
  induction v with
  | nil => simp [coeff]
  | cons p v ih =>
    have hp : p.1 < d := hv p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ v, q.1 < d := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    simp only [coeff, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [Finset.sum_add_distrib, ih hrest]
    congr 1
    rw [Finset.sum_eq_single ⟨p.1, hp⟩ (fun m _ hm => by
      simp only [show ¬p.1 = (m : ℕ) from fun h => hm (Fin.ext h.symm), ↓reduceIte, zero_mul])
      (by simp)]
    simp

/-- The structure constants `coeff (br a b) c` of brackets that pass `lieCheckWith` vanish on the
diagonal, are antisymmetric, and satisfy the Jacobi equations, over `ℤ`. -/
theorem lie_of_lieCheckWith {d : ℕ} {br : ℕ → ℕ → List (ℕ × ℤ)} (h : lieCheckWith d br = true) :
    (∀ a c : Fin d, coeff (br a a) c = 0) ∧
      (∀ a b c : Fin d, coeff (br a b) c = -coeff (br b a) c) ∧
      (∀ a b c e : Fin d, ∑ m : Fin d, coeff (br b c) m * coeff (br a m) e =
        ∑ m : Fin d, coeff (br a b) m * coeff (br m c) e +
          ∑ m : Fin d, coeff (br a c) m * coeff (br b m) e) := by
  simp only [lieCheckWith, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hr : ∀ a b : Fin d, ∀ p ∈ br a b, p.1 < d := fun a b p hp =>
    of_decide_eq_true ((h a a.2 b b.2).1.1.1 p hp)
  refine ⟨fun a c => ?_, fun a b c => ?_, fun a b c e => ?_⟩
  · refine forall_of_all (P := fun c => coeff (br a a) c = 0) ?_ (fun c hc => coeff_eq_zero hc) c
    exact List.all_eq_true.mpr (h a a.2 a a.2).1.1.2
  · refine forall_of_all (v := br a b ++ br b a)
      (P := fun c => coeff (br a b) c = -coeff (br b a) c) ?_ (fun c hc => ?_) c
    · exact List.all_eq_true.mpr (h a a.2 b b.2).1.2
    · rw [coeff_eq_zero fun p hp => hc p (List.mem_append_left _ hp),
        coeff_eq_zero fun p hp => hc p (List.mem_append_right _ hp), neg_zero]
  · have hj : coeff (combine (br b c) (br a)) e = coeff (combine (br a b) fun m => br m c) e +
        coeff (combine (br a c) (br b)) e := by
      refine forall_of_all (v := combine (br b c) (br a) ++ combine (br a b) (fun m => br m c) ++
        combine (br a c) (br b)) (P := fun e => coeff (combine (br b c) (br a)) e =
          coeff (combine (br a b) fun m => br m c) e + coeff (combine (br a c) (br b)) e) ?_
        (fun e he => ?_) e
      · exact List.all_eq_true.mpr ((h a a.2 b b.2).2 c c.2)
      · rw [coeff_eq_zero fun p hp => he p (List.mem_append_left _ (List.mem_append_left _ hp)),
          coeff_eq_zero fun p hp => he p (List.mem_append_left _ (List.mem_append_right _ hp)),
          coeff_eq_zero fun p hp => he p (List.mem_append_right _ hp), add_zero]
    rw [coeff_combine, coeff_combine, coeff_combine] at hj
    rw [sum_coeff_mul (f := fun m => coeff (br a m) e) _ (hr b c),
      sum_coeff_mul (f := fun m => coeff (br m c) e) _ (hr a b),
      sum_coeff_mul (f := fun m => coeff (br b m) e) _ (hr a c)]
    exact hj

/-- The structure constants `coeff (br a b) c` of brackets that pass `lieCheck` vanish on the
diagonal, are antisymmetric, and satisfy the Jacobi equations, over `ℤ`. -/
theorem lie_of_lieCheck {d : ℕ} {br : ℕ → ℕ → List (ℕ × ℤ)} (h : lieCheck d br = true) :
    (∀ a c : Fin d, coeff (br a a) c = 0) ∧
      (∀ a b c : Fin d, coeff (br a b) c = -coeff (br b a) c) ∧
      (∀ a b c e : Fin d, ∑ m : Fin d, coeff (br b c) m * coeff (br a m) e =
        ∑ m : Fin d, coeff (br a b) m * coeff (br m c) e +
          ∑ m : Fin d, coeff (br a c) m * coeff (br b m) e) := by
  have h' := lie_of_lieCheckWith h
  have e : ∀ a b : Fin d, tableEntry (bracketTable d br) a b = br a b := fun a b =>
    tableEntry_bracketTable br a.2 b.2
  simp only [e] at h'
  exact h'

/-- The structure constants `(coeff (br a b) c : R)` of brackets that pass `lieCheck`, over a
commutative ring `R`, vanish on the diagonal, are antisymmetric, and satisfy the Jacobi
equations. -/
theorem lie_tensor_of_lieCheck {d : ℕ} {br : ℕ → ℕ → List (ℕ × ℤ)} (h : lieCheck d br = true)
    (R : Type*) [CommRing R] {T : Tensor d d d R} (hT : ∀ a b c, T a b c = (coeff (br a b) c : R)) :
    (∀ a c, T a a c = 0) ∧ (∀ a b c, T a b c = -T b a c) ∧
      (∀ a b c e, ∑ m, T b c m * T a m e = ∑ m, T a b m * T m c e + ∑ m, T a c m * T b m e) :=
  StructAlg.lie_tensor_of_map (Ts := fun a b c : Fin d => coeff (br a b) c) (Int.castRingHom R) 1
    (fun a b c => by rw [hT, one_mul, eq_intCast]) (lie_of_lieCheck h).1 (lie_of_lieCheck h).2.1
    (lie_of_lieCheck h).2.2

end SplitSimpleLie

/-! ### Traces of left multiplications -/

/-- The trace of `L_x L_y`, for the left multiplications `L_x z = x z` of `StructAlg R T`, in the
standard basis: `∑ c, (x (y e_c))_c`. -/
theorem StructAlg.trace_mul_mul {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (x y : StructAlg R T) :
    LinearMap.trace R (StructAlg R T) (LinearMap.mul R (StructAlg R T) x ∘ₗ
      LinearMap.mul R (StructAlg R T) y) =
      ∑ c, (x * (y * (StructAlg.equivFun.symm (Pi.single c 1) : StructAlg R T))) c := by
  rw [LinearMap.trace_eq_matrix_trace R StructAlg.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, StructAlg.basis_repr]
  simp only [StructAlg.basis, Module.Basis.coe_ofEquivFun, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mul_apply']

/-- When the product of `StructAlg R T` is a Lie bracket, the Killing form `tr(ad_x ad_y)` is the
trace of the composite of the left multiplications. -/
theorem StructAlg.killingForm_eq_trace {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}
    (h₁ : ∀ x : StructAlg R T, x * x = 0)
    (h₂ : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z)) (x y : StructAlg R T) :
    @killingForm R (StructAlg R T) _ (StructAlg.lieRing h₁ h₂) (StructAlg.lieAlgebra h₁ h₂) x y =
      LinearMap.trace R (StructAlg R T) (LinearMap.mul R (StructAlg R T) x ∘ₗ
        LinearMap.mul R (StructAlg R T) y) := by
  rw [StructAlg.killingForm_eq, StructAlg.trace_mul_mul]

end Catalogue
