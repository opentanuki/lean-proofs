import Catalogue.Support.CliffordLie

/-! The rotor sandwich product of the Clifford algebras `Cl_{p,q}(R)`: M001215 (Clifford rotor
sandwich product).

The even element `V` is given by its coordinates in the blades `e_S` with `|S|` even, in increasing
order of `∑ s ∈ S, 2^(s-1)`; the `k`-th of them has the index `Blade.even (p + q) k` among all
blades. The variables of the polynomial map are the coordinates of `V` followed by those of the
vector `x` in `e_1, …, e_{p+q}`, and the product is computed in `Cl_{p,q}` over the polynomial ring.
The record asks for `p + q ≥ 1`; the definition also covers `p + q = 0`, where there is no vector
coordinate. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The sandwich product `w := ⟨V x Ṽ⟩_1` of `Cl_{p,q}(R)` for an even element
`V = ∑_k V_k e_{S_k}`, where `S_k` is the `k`-th subset of even size in increasing order of
`∑ s ∈ S, 2^(s-1)` and a vector `x = ∑_i x_i e_i`, where `Ṽ` is the reversion of `V` and `⟨y⟩_1`
keeps the coordinates of `y` at the generators: the coordinates of `w` in `e_1, …, e_{p+q}` as
polynomials in the coordinates of `V` followed by those of `x`. -/
noncomputable def cliffordRotorSandwichProduct (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (p + q) → MvPolynomial (Fin (2 ^ (p + q - 1) + (p + q))) R :=
  let S := MvPolynomial (Fin (2 ^ (p + q - 1) + (p + q))) R
  let V : CliffordAlgebras p q S := ∑ k, (X (Fin.castAdd (p + q) k) : S) •
    CliffordAlgebras.basis p q S (Blade.evenIndex (p + q) k)
  let x : CliffordAlgebras p q S := ∑ i, (X (Fin.natAdd (2 ^ (p + q - 1)) i) : S) •
    CliffordAlgebras.basis p q S (Blade.vector (p + q) i)
  fun i => (CliffordAlgebras.basis p q S).repr (V * x * cliffordReversion p q S V)
    (Blade.vector (p + q) i)

/-- Evaluating the sandwich product at the coordinates `v` of `V` and `x` over `R` gives the
coordinates of `⟨V x Ṽ⟩_1` computed in `Cl_{p,q}(R)`, where `V` and `x` are given by their
coordinates in the basis of blades and `Ṽ` multiplies the coordinate of `V` at `e_S` by
`(-1)^(|S|(|S|-1)/2)`. -/
theorem eval_cliffordRotorSandwichProduct {p q : ℕ} {R : Type*} [CommRing R]
    (v : Fin (2 ^ (p + q - 1) + (p + q)) → R) (i : Fin (p + q)) :
    eval v (cliffordRotorSandwichProduct p q R i) =
      let V : CliffordAlgebras p q R := StructAlg.equivFun.symm fun a =>
        ∑ k, if Blade.evenIndex (p + q) k = a then v (Fin.castAdd (p + q) k) else 0
      let x : CliffordAlgebras p q R := StructAlg.equivFun.symm fun a =>
        ∑ j, if Blade.vector (p + q) j = a then v (Fin.natAdd (2 ^ (p + q - 1)) j) else 0
      let W : CliffordAlgebras p q R := StructAlg.equivFun.symm fun a =>
        (-1) ^ ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card *
          ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card - 1) / 2) * V a
      (V * x * W) (Blade.vector (p + q) i) := by
  have hT := CliffordAlgebras.map_tensor (p := p) (q := q) (eval v)
  have hsum : ∀ {ι : Type} [Fintype ι] (c : ι → MvPolynomial (Fin (2 ^ (p + q - 1) + (p + q))) R)
      (c' : ι → R) (e : ι → Fin (2 ^ (p + q))), (∀ j, eval v (c j) = c' j) →
      ∀ k : Fin (2 ^ (p + q)), eval v ((∑ j, c j • CliffordAlgebras.basis p q _ (e j) :
        CliffordAlgebras p q _) k) = ∑ j, if e j = k then c' j else 0 := by
    intro ι _ c c' e hc k
    simp only [StructAlg.sum_apply, StructAlg.smul_apply, CliffordAlgebras.basis,
      StructAlg.basis_apply, map_sum, apply_ite (eval v), map_zero, hc, mul_ite, mul_one,
      mul_zero]
  have hV := hsum (fun k => X (Fin.castAdd (p + q) k)) (fun k => v (Fin.castAdd (p + q) k))
    (fun k => Blade.evenIndex (p + q) k) (fun _ => eval_X _)
  have hx := hsum (fun k => X (Fin.natAdd (2 ^ (p + q - 1)) k))
    (fun k => v (Fin.natAdd (2 ^ (p + q - 1)) k))
    (fun k => Blade.vector _ k) (fun _ => eval_X _)
  simp only [cliffordRotorSandwichProduct, CliffordAlgebras.basis_repr]
  refine StructAlg.map_mul_apply _ hT (StructAlg.map_mul_apply _ hT hV hx) (fun k => ?_) _
  rw [CliffordAlgebras.cliffordReversion_apply, map_mul, hV]
  simp only [map_pow, map_neg, map_one]
  rfl

end Catalogue
