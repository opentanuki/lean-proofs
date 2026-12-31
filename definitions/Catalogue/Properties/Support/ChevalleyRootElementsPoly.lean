import Catalogue.Properties.Support.ChevalleyRootElements

/-! Products of root elements `x_i(p)` whose parameters `p` are polynomials in two variables `t`
and `u`, checked on every basis vector with the tables of `ChevalleyRootElements`
(`checkEqP`, sound by `rootProdP_eq`). -/

namespace Catalogue.Properties.ChevalleyRootElementsPoly

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements Matrix

/-! ### Polynomial parameters -/

/-- The sparse vector `x(p) v` for the root element `x(s)` of a table, with a polynomial
parameter `p`. -/
def applyRootP (d : ℕ) (tab : ColTree) (p : P2) (v : SV) : SV :=
  SV.collect (v.flatMap fun e => if e.1 < d then
    e :: (tab.find e.1).map fun n =>
      ((decodeTerm n).1, P2.smul (decodeTerm n).2.2 (P2.mul (P2.pow p (decodeTerm n).2.1) e.2))
    else [])

theorem eval_termsP {K : Type*} [Field K] (d : ℕ) (t u : K) (p : P2) (ts : List ℕ) (j : ℕ)
    (q : P2) (r : Fin d) :
    SV.eval d t u ((j, q) :: ts.map fun n =>
      ((decodeTerm n).1, P2.smul (decodeTerm n).2.2 (P2.mul (P2.pow p (decodeTerm n).2.1) q))) r =
      cval (P2.eval t u p) ((j, 0, 1) :: ts.map decodeTerm) r * P2.eval t u q := by
  rw [SV.eval_cons, cval]
  have : SV.eval d t u (ts.map fun n =>
      ((decodeTerm n).1, P2.smul (decodeTerm n).2.2 (P2.mul (P2.pow p (decodeTerm n).2.1) q))) r =
      cval (P2.eval t u p) (ts.map decodeTerm) r * P2.eval t u q := by
    induction ts with
    | nil => simp [cval]
    | cons n ts ih =>
      simp only [List.map_cons, SV.eval_cons, ih, cval, P2.eval_smul, P2.eval_mul, P2.eval_pow]
      split_ifs <;> ring
  rw [this]
  split_ifs <;> simp [add_mul]

theorem eval_applyRootP {K : Type*} [Field K] {D : ChevalleyData} {tabs : List ColTree}
    (h : TablesFor D tabs) {i : ℕ} (hi : i < tabs.length) (t u : K) (p : P2) (v : SV) :
    SV.eval D.dim t u (applyRootP D.dim (tabs.getD i .leaf) p v) =
      D.rootElement K i (P2.eval t u p) *ᵥ SV.eval D.dim t u v := by
  have hc : CodesFor D i (codesOf D.codes i) :=
    ⟨h.sorted, h.dim_le, lt_of_lt_of_le hi h.len_le, rfl⟩
  have hok := h.ok i hi
  simp only [ColTree.ok, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hok
  funext r
  rw [applyRootP, SV.eval_collect, SV.eval_flatMap, SV.mulVec_eval]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs with he
  · have h1 := eval_termsP D.dim t u p ((tabs.getD i .leaf).find e.1) e.1 e.2 r
    rw [show ((e.1, e.2) : ℕ × P2) = e from rfl] at h1
    rw [h1, show ((e.1, 0, 1) :: ((tabs.getD i .leaf).find e.1).map decodeTerm) =
      (tabs.getD i .leaf).col e.1 from rfl, ← hok e.1 he, cval_rcol hc _ ⟨e.1, he⟩ r]
  · rfl

/-- The product of the root elements `x_{i_1}(p_1) ⋯ x_{i_n}(p_n)` of a list of pairs `(i, p)` of
an index and a polynomial, evaluated at `(t, u)`. -/
def rootProdP (D : ChevalleyData) (K : Type*) [Field K] (t u : K) (fs : List (ℕ × P2)) :
    Matrix (Fin D.dim) (Fin D.dim) K :=
  (fs.map fun f => D.rootElement K f.1 (P2.eval t u f.2)).prod

/-- The sparse vector `x_{i_1}(p_1) ⋯ x_{i_n}(p_n) v`, with the root elements read from the
tables. -/
def applyAllP (d : ℕ) (tabs : List ColTree) (fs : List (ℕ × P2)) (v : SV) : SV :=
  fs.foldr (fun f w => applyRootP d (tabs.getD f.1 .leaf) f.2 w) v

theorem eval_applyAllP {K : Type*} [Field K] {D : ChevalleyData} {tabs : List ColTree}
    (h : TablesFor D tabs) (t u : K) (v : SV) :
    ∀ fs : List (ℕ × P2), (∀ f ∈ fs, f.1 < tabs.length) →
      SV.eval D.dim t u (applyAllP D.dim tabs fs v) = rootProdP D K t u fs *ᵥ SV.eval D.dim t u v
  | [], _ => by simp [applyAllP, rootProdP]
  | f :: fs, hf => by
    have ih := eval_applyAllP h t u v fs fun g hg => hf g (List.mem_cons_of_mem _ hg)
    simp only [applyAllP, List.foldr_cons] at ih ⊢
    rw [eval_applyRootP h (hf f List.mem_cons_self), ih]
    simp only [rootProdP, List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

/-- The check that `x_{i_1}(p_1) ⋯ x_{i_n}(p_n) = x_{j_1}(q_1) ⋯ x_{j_k}(q_k)` holds for all values
of `t` and `u` in every field in which `m = 0`, for polynomial parameters. -/
def checkEqP (d : ℕ) (tabs : List ColTree) (m : ℕ) (lhs rhs : List (ℕ × P2)) : Bool :=
  (lhs ++ rhs).all (fun f => decide (f.1 < tabs.length)) &&
    (List.range d).all fun j => SV.zeroMod m (SV.collect
      (applyAllP d tabs lhs [(j, [[1]])] ++ SV.neg (applyAllP d tabs rhs [(j, [[1]])])))

/-- Let `tabs` be tables of the root elements of a Chevalley datum, and let `checkEqP` accept two
lists of root elements with polynomial parameters. Then their products agree, for all values `t`
and `u` in every field `K` in which `m = 0`. -/
theorem rootProdP_eq {D : ChevalleyData} {tabs : List ColTree} (h : TablesFor D tabs)
    {m : ℕ} {lhs rhs : List (ℕ × P2)} (hc : checkEqP D.dim tabs m lhs rhs = true)
    (K : Type*) [Field K] (hm : (m : K) = 0) (t u : K) :
    rootProdP D K t u lhs = rootProdP D K t u rhs := by
  simp only [checkEqP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlen, hcol⟩ := hc
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hz := SV.eval_eq_zero D.dim m hm t u _ (hcol j (List.mem_range.mpr j.isLt))
  rw [SV.eval_collect, SV.eval_append, SV.eval_neg, add_neg_eq_zero,
    eval_applyAllP h t u _ lhs fun f hf => hlen f (List.mem_append_left _ hf),
    eval_applyAllP h t u _ rhs fun f hf => hlen f (List.mem_append_right _ hf), eval_basis] at hz
  exact hz

end Catalogue.Properties.ChevalleyRootElementsPoly
