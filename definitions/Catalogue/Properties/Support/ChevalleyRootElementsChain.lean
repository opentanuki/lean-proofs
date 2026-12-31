import Catalogue.Properties.Support.ExceptionalAutomorphisms

/-! A long product of root elements `S_1 S_2 ⋯ S_r` applied to a vector, checked in steps through
given intermediate vectors: if each segment `S_k` maps `u_k` to `u_{k-1}` modulo `m`
(`stepCheck`), then the whole product maps `u_r` to `u_0` (`rootProdM_chain`). With `u_r = u_0 = e_j`
for every basis vector `e_j` this shows that the product is `1` (`rootProdM_eq_one_of_chains`). -/

namespace Catalogue.Properties.ChevalleyRootElementsChain

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.Properties.ExceptionalAutomorphisms Matrix

/-- The check that the product `fs` of root elements maps `v` to `w` modulo `m`. -/
def stepCheck (d : ℕ) (tabs : List ColTree) (m : ℕ) (fs : List (ℕ × ℤ × ℕ × ℕ)) (v w : SV) : Bool :=
  SV.zeroMod m (SV.collect (applyAllT d tabs fs v ++ SV.neg w))

variable {D : ChevalleyData} {K : Type*} [Field K]

theorem step_eval {tabs : List ColTree} (h : TablesFor D tabs) {m : ℕ} (hm : (m : K) = 0)
    (t u : K) {fs : List (ℕ × ℤ × ℕ × ℕ)} {v w : SV} (hb : ∀ f ∈ fs, f.1 < tabs.length)
    (hc : stepCheck D.dim tabs m fs v w = true) :
    rootProdM D K t u fs *ᵥ SV.eval D.dim t u v = SV.eval D.dim t u w := by
  have hz := SV.eval_eq_zero D.dim m hm t u _ hc
  rw [SV.eval_collect, SV.eval_append, SV.eval_neg, add_neg_eq_zero, eval_applyAllT h t u v fs hb]
    at hz
  exact hz

theorem rootProdM_append (t u : K) (fs gs : List (ℕ × ℤ × ℕ × ℕ)) :
    rootProdM D K t u (fs ++ gs) = rootProdM D K t u fs * rootProdM D K t u gs := by
  simp [rootProdM, List.map_append, List.prod_append]

/-- Let each segment `S_k` of a list map the vector `u_k` to `u_{k-1}` modulo `m`. Then the product
`S_1 ⋯ S_r` maps `u_r` to `u_0`. -/
theorem rootProdM_chain {tabs : List ColTree} (h : TablesFor D tabs) {m : ℕ} (hm : (m : K) = 0)
    (t u : K) : ∀ (segs : List (List (ℕ × ℤ × ℕ × ℕ))) (vs : List SV),
    (∀ s ∈ segs, ∀ f ∈ s, f.1 < tabs.length) →
    (∀ k < segs.length, stepCheck D.dim tabs m (segs.getD k []) (vs.getD (k + 1) []) (vs.getD k []) =
      true) →
    rootProdM D K t u segs.flatten *ᵥ SV.eval D.dim t u (vs.getD segs.length []) =
      SV.eval D.dim t u (vs.getD 0 [])
  | [], vs, _, _ => by simp [rootProdM]
  | s :: segs, vs, hb, hc => by
    have h0 := step_eval h hm t u (hb s List.mem_cons_self) (hc 0 (by simp))
    have ih := rootProdM_chain h hm t u segs vs.tail (fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'))
      (fun k hk => by
        have := hc (k + 1) (by simp; omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_tail] using this)
    have e1 : vs.tail.getD segs.length [] = vs.getD (segs.length + 1) [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_tail]
    have e2 : vs.tail.getD 0 [] = vs.getD 1 [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_tail]
    rw [e1, e2] at ih
    simp only [List.flatten_cons, rootProdM_append, List.length_cons, ← Matrix.mulVec_mulVec, ih]
    simpa using h0

/-- Let `P` be a list of root elements, and for every basis vector `e_j` let a chain of segments
whose concatenation is `P` map `e_j` to `e_j` through given vectors. Then the product of `P` is
`1` over every field in which `m = 0`. -/
theorem rootProdM_eq_one_of_chains {tabs : List ColTree} (h : TablesFor D tabs) {m : ℕ}
    (hm : (m : K) = 0) (t u : K) (P : List (ℕ × ℤ × ℕ × ℕ))
    (segs : List (List (ℕ × ℤ × ℕ × ℕ))) (hP : segs.flatten = P)
    (hb : ∀ s ∈ segs, ∀ f ∈ s, f.1 < tabs.length) (vs : ℕ → List SV)
    (hend : ∀ j < D.dim, (vs j).getD segs.length [] = [(j, [[1]])] ∧ (vs j).getD 0 [] = [(j, [[1]])])
    (hc : ∀ j < D.dim, ∀ k < segs.length,
      stepCheck D.dim tabs m (segs.getD k []) ((vs j).getD (k + 1) []) ((vs j).getD k []) = true) :
    rootProdM D K t u P = 1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have := rootProdM_chain h hm t u segs (vs j) hb (hc j j.isLt)
  rw [(hend j j.isLt).1, (hend j j.isLt).2, eval_basis, hP] at this
  rw [this, Matrix.one_mulVec]

end Catalogue.Properties.ChevalleyRootElementsChain
