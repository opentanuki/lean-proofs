import Catalogue.QuantumCompleteIntersections
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the quantum complete intersections `K⟨x, y⟩/(x^n, y^n, yx - qxy)` that the
record O000122 asserts.

* The algebra is unital, with identity `x^0 y^0` (`isUnital`), and associative (`isAssociative`),
  over every field `K` and for every `q ∈ K`.
* For `n ≥ 1` it is local (`isLocal`): the degree `i + j` of `x^i y^j` is a weight that the product
  does not lower, and `1` is the only monomial of degree `0`.
* For `q ≠ 0` it is Frobenius (`isFrobenius`): the coefficient of `x^{n-1} y^{n-1}` pairs `x^i y^j`
  with `x^{n-1-i} y^{n-1-j}` to `q^{j(n-1-i)} ≠ 0`, and every other monomial `x^{i'} y^{j'}` with
  `x^{n-1-i} y^{n-1-j}` to `0`.
* For `n ≥ 2` and `q ≠ 1` it is not commutative (`not_isCommutative`): `xy` is a basis element and
  `yx = q xy`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace QuantumCompleteIntersections

/-- The algebra is unital, with identity `x^0 y^0`, over every field `K` and for every `q`. -/
theorem isUnital (n : ℕ) (K : Type*) [Field K] (q : K) :
    Properties.IsUnital (QuantumCompleteIntersections n K q) :=
  isUnital_ring

/-- The algebra is associative over every field `K` and for every `q`. -/
theorem isAssociative (n : ℕ) (K : Type*) [Field K] (q : K) :
    IsAssociative (QuantumCompleteIntersections n K q) :=
  isAssociative_ring

/-- The structure constants of the monomials `x^i y^j`, indexed by the pairs `(i, j)`:
`(x^i y^j)(x^k y^l) = q^{jk} x^{i+k} y^{j+l}`. -/
theorem tensor_apply {n : ℕ} {K : Type*} [Field K] {q : K} (a b c : Fin n × Fin n) :
    tensor n K q (finProdFinEquiv a) (finProdFinEquiv b) (finProdFinEquiv c) =
      if (a.1 : ℕ) + b.1 = c.1 ∧ (a.2 : ℕ) + b.2 = c.2 then q ^ ((a.2 : ℕ) * b.1) else 0 := by
  simp only [tensor, numbered, Equiv.symm_apply_apply, relTensor]

/-- For `n ≥ 1` the algebra is local over every field `K` and for every `q`: the monomials other
than `1` span a nilpotent ideal whose quotient is `K`. -/
theorem isLocal {n : ℕ} (hn : 0 < n) (K : Type*) [Field K] (q : K) :
    IsLocal (QuantumCompleteIntersections n K q) := by
  refine isLocal_of_weight_field _ _ _ _ (finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩)) (fun k => ?_)
    (fun a => ((finProdFinEquiv.symm a).1 : ℕ) + (finProdFinEquiv.symm a).2) (fun k => ?_)
    (fun a b c h => ?_)
  · show (if ((finProdFinEquiv.symm k).1 : ℕ) = 0 ∧ ((finProdFinEquiv.symm k).2 : ℕ) = 0 then
      (1 : K) else 0) = _
    congr 1
    rw [eq_iff_iff, ← Equiv.symm_apply_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  · rw [← Equiv.symm_apply_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    simp only
    omega
  · obtain ⟨a, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
    rw [tensor_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    simp only [Equiv.symm_apply_apply]
    omega

/-- For `q ≠ 0` the algebra is Frobenius over every field `K`: the linear form taking the
coefficient of `x^{n-1} y^{n-1}` gives a nondegenerate pairing. -/
theorem isFrobenius (n : ℕ) (K : Type*) [Field K] {q : K} (hq : q ≠ 0) :
    IsFrobenius K (QuantumCompleteIntersections n K q) := by
  let c : Fin n × Fin n → K := fun k => if (k.1 : ℕ) = n - 1 ∧ (k.2 : ℕ) = n - 1 then 1 else 0
  let p : Fin n × Fin n → Fin n × Fin n :=
    fun a => (⟨n - 1 - a.1, by have := a.1.isLt; omega⟩, ⟨n - 1 - a.2, by have := a.2.isLt; omega⟩)
  refine isFrobenius_of_partner_numbered finProdFinEquiv.symm _ c p (fun a => ?_)
    (fun a a' ha' => ?_)
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
    let top : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
    rw [sum_eq_single top (fun k _ hk => ?_) (fun h => absurd (mem_univ top) h)]
    · have hP : (a.1 : ℕ) + (p a).1 = top.1 ∧ (a.2 : ℕ) + (p a).2 = top.2 :=
        ⟨by simp only [p, top]; omega, by simp only [p, top]; omega⟩
      rw [relTensor, ite_eq_left hP]
      simp only [c, top, and_self, ite_true, one_mul]
      exact pow_ne_zero _ hq
    · have hc : ¬((k.1 : ℕ) = n - 1 ∧ (k.2 : ℕ) = n - 1) := fun h =>
        hk (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      simp only [c, hc, ite_false, zero_mul]
  · refine sum_eq_zero fun k _ => ?_
    by_cases hc : (k.1 : ℕ) = n - 1 ∧ (k.2 : ℕ) = n - 1
    · have hP : ¬((a'.1 : ℕ) + (p a).1 = k.1 ∧ (a'.2 : ℕ) + (p a).2 = k.2) := by
        rintro ⟨h1, h2⟩
        simp only [p] at h1 h2
        have := a.1.isLt
        have := a.2.isLt
        exact ha' (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      rw [relTensor, ite_eq_right hP, mul_zero]
    · simp only [c, hc, ite_false, zero_mul]

/-- For `n ≥ 2` and `q ≠ 1` the algebra is not commutative over every field `K`: `xy` is a basis
element and `yx = q xy`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K] {q : K} (hq : q ≠ 1) :
    ¬IsCommutative (QuantumCompleteIntersections n K q) := by
  let x : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let y : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let xy : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  refine not_isCommutative_of_tensor (i := finProdFinEquiv x) (j := finProdFinEquiv y)
    (k := finProdFinEquiv xy) ?_
  rw [tensor_apply, tensor_apply]
  simp only [x, y, xy, add_zero, zero_add, and_self, ite_true, mul_zero, pow_zero, mul_one,
    pow_one]
  exact fun h => hq h.symm

end QuantumCompleteIntersections

end Catalogue
