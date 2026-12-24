import OpenTanuki.Standard.Quotient
import Catalogue.Properties.Support.Hypercomplex
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Exact arithmetic in the power basis of a rational cyclotomic field. The coordinates use
the cyclotomic quotient tensor, with its coefficients computed by rational polynomial division. -/

namespace OpenTanuki.FieldTheory

open Polynomial Finset Catalogue

private def ofCoeffs (n : ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  ⟨⟨(range n).filter (fun i => a i ≠ 0), fun i => if i < n then a i else 0,
    fun i => by by_cases hi : i < n <;> simp [hi]⟩⟩

private theorem coeff_ofCoeffs (n : ℕ) (a : ℕ → ℚ) (i : ℕ) :
    (ofCoeffs n a).coeff i = if i < n then a i else 0 := rfl

private theorem ofCoeffs_eq {n : ℕ} {p : ℚ[X]} (h : p.natDegree < n) :
    ofCoeffs n p.coeff = p := by
  ext i
  rw [coeff_ofCoeffs]
  split_ifs with hi
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.le_of_not_lt hi))).symm

private theorem degree_ofCoeffs_lt (n : ℕ) (a : ℕ → ℚ) :
    (ofCoeffs n a).degree < n :=
  (degree_lt_iff_coeff_zero _ _).mpr fun i hi => by
    rw [coeff_ofCoeffs, ite_eq_right (Nat.not_lt_of_ge hi)]

private def polyZero : ℚ[X] := ofCoeffs 0 fun _ => 0

@[simp] private theorem polyZero_eq : polyZero = 0 := by
  ext i
  simp [polyZero, coeff_ofCoeffs]

private def polyTerm (i : ℕ) (a : ℚ) : ℚ[X] :=
  ofCoeffs (i + 1) fun j => if j = i then a else 0

@[simp] private theorem polyTerm_eq (i : ℕ) (a : ℚ) :
    polyTerm i a = C a * X ^ i := by
  rw [C_mul_X_pow_eq_monomial]
  ext j
  by_cases h : j = i
  · subst j
    simp [polyTerm, coeff_ofCoeffs]
  · rw [coeff_monomial_of_ne _ h]
    simp [polyTerm, coeff_ofCoeffs, h]

private def polyAdd (p q : ℚ[X]) : ℚ[X] :=
  ofCoeffs (max p.natDegree q.natDegree + 1) fun i => p.coeff i + q.coeff i

@[simp] private theorem polyAdd_eq (p q : ℚ[X]) : polyAdd p q = p + q := by
  simp only [polyAdd, ← coeff_add]
  exact ofCoeffs_eq ((natDegree_add_le p q).trans_lt (Nat.lt_succ_self _))

private def polySub (p q : ℚ[X]) : ℚ[X] :=
  ofCoeffs (max p.natDegree q.natDegree + 1) fun i => p.coeff i - q.coeff i

@[simp] private theorem polySub_eq (p q : ℚ[X]) : polySub p q = p - q := by
  simp only [polySub, ← coeff_sub]
  exact ofCoeffs_eq ((natDegree_sub_le p q).trans_lt (Nat.lt_succ_self _))

private def polyMul (p q : ℚ[X]) : ℚ[X] :=
  ofCoeffs (p.natDegree + q.natDegree + 1) fun i =>
    ∑ k ∈ antidiagonal i, p.coeff k.1 * q.coeff k.2

@[simp] private theorem polyMul_eq (p q : ℚ[X]) : polyMul p q = p * q := by
  simp only [polyMul, ← coeff_mul]
  exact ofCoeffs_eq (natDegree_mul_le.trans_lt (Nat.lt_succ_self _))

private def monicDivAux (q : ℚ[X]) : ℕ → ℚ[X] → ℚ[X] × ℚ[X]
  | 0, p => (polyZero, p)
  | k + 1, p =>
    if q.degree ≤ p.degree ∧ p.leadingCoeff ≠ 0 then
      let z := polyTerm (p.natDegree - q.natDegree) p.leadingCoeff
      let d := monicDivAux q k (polySub p (polyMul q z))
      (polyAdd z d.1, d.2)
    else (polyZero, p)

private theorem monicDivAux_eq {q : ℚ[X]} (hq : q.Monic) (k : ℕ) (p : ℚ[X])
    (hp : p.degree < k) : monicDivAux q k p = divModByMonicAux p hq := by
  induction k generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hp
      exact (Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hp))
    subst p
    simp [monicDivAux, divModByMonicAux]
  | succ k ih =>
    rw [monicDivAux, divModByMonicAux]
    simp only [Ne, leadingCoeff_eq_zero]
    split_ifs with h
    · simp only [polyAdd_eq, polySub_eq, polyMul_eq, polyTerm_eq]
      have hle : p.degree ≤ (k : WithBot ℕ) := by
        rw [degree_eq_natDegree h.2]
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h.2).mpr hp))
      rw [ih _ ((div_wf_lemma h hq).trans_le hle)]
    · simp only [polyZero_eq]

private def monicDiv (p q : ℚ[X]) : ℚ[X] × ℚ[X] :=
  if q.Monic then monicDivAux q (p.natDegree + 1) p else (polyZero, p)

private theorem monicDiv_eq (p q : ℚ[X]) : monicDiv p q = (p /ₘ q, p %ₘ q) := by
  by_cases h : q.Monic
  · have hp : p.degree < (p.natDegree + 1 : ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    simp only [monicDiv, ite_eq_left h, divByMonic, modByMonic, dite_eq_left h,
      monicDivAux_eq h _ p hp, Prod.eta]
  · simp only [monicDiv, ite_eq_right h, divByMonic, modByMonic, dite_eq_right h, polyZero_eq]

private def polyDivMod (p q : ℚ[X]) : ℚ[X] × ℚ[X] :=
  let scale := polyTerm 0 q.leadingCoeff⁻¹
  let d := monicDiv p (polyMul q scale)
  (polyMul scale d.1, d.2)

private theorem polyDivMod_eq (p q : ℚ[X]) : polyDivMod p q = (p / q, p % q) := by
  simp only [polyDivMod, polyTerm_eq, pow_zero, mul_one, polyMul_eq, monicDiv_eq,
    Polynomial.div_def, Polynomial.mod_def]

private def extendedGcdAux : ℕ → ℚ[X] → ℚ[X] → ℚ[X] → ℚ[X] → ℚ[X] → ℚ[X] →
    ℚ[X] × ℚ[X] × ℚ[X]
  | 0, _, _, _, r', s', t' => (r', s', t')
  | k + 1, r, s, t, r', s', t' =>
    if r.leadingCoeff = 0 then (r', s', t') else
      let d := polyDivMod r' r
      extendedGcdAux k d.2 (polySub s' (polyMul d.1 s)) (polySub t' (polyMul d.1 t)) r s t

private theorem extendedGcdAux_eq (k : ℕ) (r s t r' s' t' : ℚ[X]) (hr : r.degree < k) :
    extendedGcdAux k r s t r' s' t' = EuclideanDomain.xgcdAux r s t r' s' t' := by
  induction k generalizing r s t r' s' t' with
  | zero =>
    have hz : r = 0 := by
      ext i
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero _ _).mp hr i (Nat.zero_le _)
    rw [hz, extendedGcdAux, EuclideanDomain.xgcd_zero_left]
  | succ k ih =>
    rw [extendedGcdAux]
    split_ifs with h
    · rw [leadingCoeff_eq_zero.mp h, EuclideanDomain.xgcd_zero_left]
    · have hr0 := leadingCoeff_ne_zero.mp h
      have hle : r.degree ≤ (k : WithBot ℕ) := by
        rw [degree_eq_natDegree hr0]
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hr0).mpr hr))
      dsimp only
      rw [polyDivMod_eq, EuclideanDomain.xgcdAux_rec hr0]
      simp only [polySub_eq, polyMul_eq]
      exact ih _ _ _ _ _ _ ((Polynomial.degree_mod_lt r' hr0).trans_le hle)

private def extendedGcd (p q : ℚ[X]) : ℚ[X] × ℚ[X] × ℚ[X] :=
  extendedGcdAux (p.natDegree + 1) p (polyTerm 0 1) polyZero q polyZero (polyTerm 0 1)

private theorem extendedGcd_eq (p q : ℚ[X]) :
    extendedGcd p q = (EuclideanDomain.gcd p q, EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q) := by
  have hp : p.degree < (p.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  simp only [extendedGcd, polyTerm_eq, map_one, pow_zero, mul_one, polyZero_eq,
    extendedGcdAux_eq _ _ _ _ _ _ _ hp, EuclideanDomain.xgcdAux_val, EuclideanDomain.xgcd_val]

private def cyclotomicLoop : ℕ → ℕ → ℚ[X]
  | 0, _ => polyTerm 0 1
  | k + 1, m =>
    if m = 0 then polyTerm 0 1 else
      let factors := (List.range m).filter (fun d => decide (d ∣ m))
      let product := factors.foldr (fun d p => polyMul (cyclotomicLoop k d) p) (polyTerm 0 1)
      (monicDiv (polySub (polyTerm m 1) (polyTerm 0 1)) product).1

private theorem cyclotomicLoop_eq (k m : ℕ) (hm : m ≤ k) :
    cyclotomicLoop k m = cyclotomic m ℚ := by
  induction k generalizing m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    simp [cyclotomicLoop]
  | succ k ih =>
    by_cases h : m = 0
    · subst m
      simp [cyclotomicLoop]
    · rw [cyclotomicLoop, ite_eq_right h]
      dsimp only
      rw [monicDiv_eq, cyclotomic_eq_X_pow_sub_one_div (Nat.pos_of_ne_zero h)]
      have hv : polySub (polyTerm m 1) (polyTerm 0 1) = (X ^ m - 1 : ℚ[X]) := by simp
      rw [hv]
      have hfactors (l : List ℕ) (hl : ∀ d ∈ l, d < m) :
          l.foldr (fun d p => polyMul (cyclotomicLoop k d) p) (polyTerm 0 1) =
            (l.map fun d => cyclotomic d ℚ).prod := by
        induction l with
        | nil => simp
        | cons d l ihl =>
          have hd : d ≤ k := Nat.lt_succ_iff.mp ((hl d List.mem_cons_self).trans_le hm)
          rw [List.foldr_cons, polyMul_eq, List.map_cons, List.prod_cons, ih d hd,
            ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      let factors := (List.range m).filter (fun d => decide (d ∣ m))
      have hd : ∀ d ∈ factors, d < m := fun _ hd =>
        List.mem_range.mp (List.mem_of_mem_filter hd)
      have hset : factors.toFinset = m.properDivisors := by
        ext d
        simp only [factors, List.mem_toFinset, List.mem_filter, List.mem_range,
          decide_eq_true_eq, Nat.mem_properDivisors, and_comm]
      rw [hfactors factors hd, ← List.prod_toFinset _ (List.nodup_range.filter _), hset]

/-- The rational cyclotomic polynomial computed by division over its proper divisors. -/
def cyclotomicPolynomial (m : ℕ) : ℚ[X] := cyclotomicLoop m m

/-- The computed polynomial agrees with the cyclotomic polynomial. -/
theorem cyclotomicPolynomial_eq (m : ℕ) : cyclotomicPolynomial m = cyclotomic m ℚ :=
  cyclotomicLoop_eq m m le_rfl

namespace CycModel

/-- The product tensor in the power basis, computed by reducing the products of monomials. -/
def tensor (m : ℕ) : Tensor m.totient m.totient m.totient ℚ :=
  fun i j o => (monicDiv (polyTerm (i.val + j.val) 1) (cyclotomicPolynomial m)).2.coeff o

/-- The power basis of the cyclotomic quotient indexed by the totient. -/
noncomputable def quotientBasis (m : ℕ) :
    Module.Basis (Fin m.totient) ℚ (AdjoinRoot (cyclotomic m ℚ)) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic m ℚ)).basis.reindex
    (finCongr (natDegree_cyclotomic m ℚ))

/-- An element of the quotient power basis is the corresponding power of the root. -/
@[simp] theorem quotientBasis_apply (m : ℕ) (i : Fin m.totient) :
    quotientBasis m i = AdjoinRoot.root (cyclotomic m ℚ) ^ i.val := by
  rw [quotientBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- The power basis represents a polynomial class by its remainder coefficients. -/
@[simp] theorem quotientBasis_repr_mk (m : ℕ) (p : ℚ[X]) (i : Fin m.totient) :
    (quotientBasis m).repr (AdjoinRoot.mk (cyclotomic m ℚ) p) i =
      (p %ₘ cyclotomic m ℚ).coeff i := by
  rw [quotientBasis, Module.Basis.repr_reindex_apply]
  rfl

/-- The computed tensor is the multiplication tensor in the quotient power basis. -/
theorem structureTensor_quotientBasis (m : ℕ) :
    structureTensor (quotientBasis m) = tensor m := by
  funext i j o
  simp only [structureTensor_apply, quotientBasis_apply, ← pow_add]
  rw [← AdjoinRoot.mk_X, ← map_pow, quotientBasis_repr_mk]
  simp only [tensor, monicDiv_eq, cyclotomicPolynomial_eq, polyTerm_eq, map_one, one_mul]

/-- The computed structure constants agree with the quotient tensor after casting the indices
along the degree formula. -/
theorem tensor_apply_eq_quotientTensor (m : ℕ) (i j o : Fin m.totient) :
    tensor m i j o = quotientTensor (cyclotomic m ℚ) (cyclotomic.monic m ℚ)
      (Fin.cast (natDegree_cyclotomic m ℚ).symm i)
      (Fin.cast (natDegree_cyclotomic m ℚ).symm j)
      (Fin.cast (natDegree_cyclotomic m ℚ).symm o) := by
  rw [← structureTensor_quotientBasis]
  simp only [structureTensor_apply, quotientBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.reindex_apply, quotientTensor_apply]
  rfl

end CycModel

/-- The rational cyclotomic model in power-basis coordinates. -/
abbrev CycModel (m : ℕ) : Type := StructAlg ℚ (CycModel.tensor m)

namespace CycModel

variable {m : ℕ}

instance : DecidableEq (CycModel m) := inferInstanceAs (DecidableEq (Fin m.totient → ℚ))

/-- The coordinates of a polynomial modulo the cyclotomic polynomial. -/
def ofPolynomial (m : ℕ) (p : ℚ[X]) : CycModel m :=
  fun i => (monicDiv p (cyclotomicPolynomial m)).2.coeff i

/-- The representative polynomial of an element in the power basis. -/
def toPolynomial (x : CycModel m) : ℚ[X] :=
  ofCoeffs m.totient fun i => if h : i < m.totient then x ⟨i, h⟩ else 0

@[simp] theorem coeff_toPolynomial (x : CycModel m) (i : Fin m.totient) :
    x.toPolynomial.coeff i = x i := by
  simp [toPolynomial, coeff_ofCoeffs, i.isLt]

@[simp] theorem ofPolynomial_apply (p : ℚ[X]) (i : Fin m.totient) :
    ofPolynomial m p i = (p %ₘ cyclotomic m ℚ).coeff i := by
  simp only [ofPolynomial, monicDiv_eq, cyclotomicPolynomial_eq]

@[simp] theorem ofPolynomial_toPolynomial (x : CycModel m) :
    ofPolynomial m x.toPolynomial = x := by
  have hd : x.toPolynomial.degree < (cyclotomic m ℚ).degree := by
    rw [degree_cyclotomic]
    exact degree_ofCoeffs_lt _ _
  apply StructAlg.ext
  intro i
  rw [ofPolynomial_apply, (modByMonic_eq_self_iff (cyclotomic.monic m ℚ)).mpr hd, coeff_toPolynomial]

/-- The exact model is isomorphic to the quotient by the cyclotomic polynomial. -/
noncomputable def equivAdjoinRoot (m : ℕ) :
    CycModel m ≃+* AdjoinRoot (cyclotomic m ℚ) :=
  Catalogue.Properties.ringEquivOfBasis (quotientBasis m) (structureTensor_quotientBasis m)

/-- A polynomial maps to its class in the cyclotomic quotient. -/
@[simp] theorem equivAdjoinRoot_ofPolynomial (p : ℚ[X]) :
    equivAdjoinRoot m (ofPolynomial m p) = AdjoinRoot.mk (cyclotomic m ℚ) p := by
  apply (quotientBasis m).equivFun.injective
  funext i
  let coordinates : Fin m.totient → ℚ := ofPolynomial m p
  change (quotientBasis m).equivFun
      ((quotientBasis m).equivFun.symm coordinates) i =
    (quotientBasis m).repr (AdjoinRoot.mk (cyclotomic m ℚ) p) i
  rw [LinearEquiv.apply_symm_apply, quotientBasis_repr_mk]
  exact ofPolynomial_apply p i

/-- The representative polynomial maps to the original element of the quotient. -/
theorem equivAdjoinRoot_eq_mk (x : CycModel m) :
    equivAdjoinRoot m x = AdjoinRoot.mk (cyclotomic m ℚ) x.toPolynomial := by
  rw [← equivAdjoinRoot_ofPolynomial, ofPolynomial_toPolynomial]

/-- The class of the variable in the exact power basis. -/
def root (m : ℕ) : CycModel m := ofPolynomial m (polyTerm 1 1)

@[simp] theorem equivAdjoinRoot_root (m : ℕ) :
    equivAdjoinRoot m (root m) = AdjoinRoot.root (cyclotomic m ℚ) := by
  simp [root]

instance : One (CycModel m) := ⟨ofPolynomial m (polyTerm 0 1)⟩

private theorem equivAdjoinRoot_map_one (m : ℕ) :
    equivAdjoinRoot m (1 : CycModel m) = 1 := by
  change equivAdjoinRoot m (ofPolynomial m (polyTerm 0 1)) = 1
  simp

instance instCommRing (m : ℕ) : CommRing (CycModel m) :=
  { StructAlg.ring (1 : CycModel m)
      (fun x => by
        apply (equivAdjoinRoot m).injective
        rw [map_mul, equivAdjoinRoot_map_one, one_mul])
      (fun x => by
        apply (equivAdjoinRoot m).injective
        rw [map_mul, equivAdjoinRoot_map_one, mul_one])
      (fun x y z => by
        apply (equivAdjoinRoot m).injective
        simp only [map_mul, mul_assoc]) with
    mul_comm := by
      intro x y
      apply (equivAdjoinRoot m).injective
      simp only [map_mul, mul_comm] }

/-- The inverse calculated by the extended Euclidean algorithm on representative polynomials. -/
def inverse (x : CycModel m) : CycModel m :=
  if x = 0 then 0 else
    let d := extendedGcd x.toPolynomial (cyclotomicPolynomial m)
    ofPolynomial m (polyMul (polyTerm 0 (d.1.coeff 0)⁻¹) d.2.1)

@[simp] theorem inverse_zero (m : ℕ) : inverse (0 : CycModel m) = 0 := by
  simp [inverse]

/-- The quotient is irreducible at every positive cyclotomic index. -/
theorem irreducible [NeZero m] : Irreducible (cyclotomic m ℚ) :=
  cyclotomic.irreducible_rat (NeZero.pos m)

local instance [NeZero m] : Fact (Irreducible (cyclotomic m ℚ)) := ⟨irreducible⟩

private theorem mul_inverse_cancel [NeZero m] (x : CycModel m) (hx : x ≠ 0) :
    x * inverse x = 1 := by
  let p := x.toPolynomial
  let f := cyclotomic m ℚ
  let g := EuclideanDomain.gcd p f
  let a := EuclideanDomain.gcdA p f
  let c := g.coeff 0
  let q := AdjoinRoot.mk f
  have hndvd : ¬f ∣ p := fun hd => hx <| (equivAdjoinRoot m).injective <| by
    rw [equivAdjoinRoot_eq_mk, map_zero]
    exact AdjoinRoot.mk_eq_zero.mpr hd
  have hcop : IsCoprime p f := (irreducible.coprime_iff_not_dvd.mpr hndvd).symm
  have hg : IsUnit g := EuclideanDomain.gcd_isUnit_iff.mpr hcop
  have hgc : g = C c := eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.mp hg)
  have hc : c ≠ 0 := by
    intro hc
    exact hg.ne_zero (by rw [hgc, hc, map_zero])
  have hb : q (C c) = q p * q a := by
    rw [← hgc]
    change q (EuclideanDomain.gcd p f) = _
    rw [EuclideanDomain.gcd_eq_gcd_ab p f]
    simp only [map_add, map_mul, q, a, AdjoinRoot.mk_self, zero_mul, add_zero]
  apply (equivAdjoinRoot m).injective
  rw [map_mul, map_one, equivAdjoinRoot_eq_mk x, inverse, ite_eq_right hx]
  simp only [cyclotomicPolynomial_eq, extendedGcd_eq, polyMul_eq, polyTerm_eq, pow_zero,
    mul_one, equivAdjoinRoot_ofPolynomial, map_mul]
  change q p * (q (C c⁻¹) * q a) = 1
  rw [mul_left_comm, ← hb, ← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]

private theorem equivAdjoinRoot_inverse [NeZero m] (x : CycModel m) :
    equivAdjoinRoot m (inverse x) = (equivAdjoinRoot m x)⁻¹ := by
  by_cases hx : x = 0
  · simp only [hx, inverse_zero, map_zero, inv_zero]
  · have hne : equivAdjoinRoot m x ≠ 0 := by
      rw [← map_zero (equivAdjoinRoot m)]
      exact (equivAdjoinRoot m).injective.ne hx
    rw [← one_div]
    apply (eq_div_iff hne).mpr
    rw [mul_comm, ← map_mul, mul_inverse_cancel x hx, map_one]

private theorem equivAdjoinRoot_smul (q : ℚ) (x : CycModel m) :
    equivAdjoinRoot m (q • x) = q • equivAdjoinRoot m x :=
  Catalogue.Properties.ringEquivOfBasis_smul _ _ q x

private theorem equivAdjoinRoot_rat [NeZero m] (q : ℚ) :
    equivAdjoinRoot m (q • (1 : CycModel m)) = (q : AdjoinRoot (cyclotomic m ℚ)) := by
  rw [equivAdjoinRoot_smul, map_one, Algebra.smul_def, mul_one, eq_ratCast]

instance instField [NeZero m] : Field (CycModel m) where
  __ := instCommRing m
  inv := inverse
  inv_zero := inverse_zero m
  mul_inv_cancel := mul_inverse_cancel
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg (equivAdjoinRoot m) h)⟩
  nnratCast := fun q => (q : ℚ) • (1 : CycModel m)
  ratCast := fun q => q • (1 : CycModel m)
  nnqsmul := fun q x => (q : ℚ) • x
  qsmul := (· • ·)
  nnratCast_def q := by
    change (q : ℚ) • (1 : CycModel m) = (q.num : CycModel m) * inverse (q.den : CycModel m)
    apply (equivAdjoinRoot m).injective
    rw [equivAdjoinRoot_rat, Rat.cast_nnratCast, map_mul, equivAdjoinRoot_inverse,
      map_natCast, map_natCast, NNRat.cast_def, div_eq_mul_inv]
  ratCast_def q := by
    change q • (1 : CycModel m) = (q.num : CycModel m) * inverse (q.den : CycModel m)
    apply (equivAdjoinRoot m).injective
    rw [equivAdjoinRoot_rat, map_mul, equivAdjoinRoot_inverse, map_intCast, map_natCast,
      Rat.cast_def, div_eq_mul_inv]
  nnqsmul_def q x := by
    change (q : ℚ) • x = ((q : ℚ) • (1 : CycModel m)) * x
    rw [smul_mul_assoc, one_mul]
  qsmul_def q x := by
    change q • x = (q • (1 : CycModel m)) * x
    rw [smul_mul_assoc, one_mul]

instance [NeZero m] : CharZero (CycModel m) := by
  have : CharZero (AdjoinRoot (cyclotomic m ℚ)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (cyclotomic m ℚ))).injective
  constructor
  intro a b h
  apply Nat.cast_injective (R := AdjoinRoot (cyclotomic m ℚ))
  simpa only [map_natCast] using congrArg (equivAdjoinRoot m) h

/-- The zero-index coordinate model is the trivial quotient by the polynomial one. -/
instance : Subsingleton (CycModel 0) where
  allEq _ _ := StructAlg.ext fun i => Fin.elim0 (Fin.cast Nat.totient_zero i)

/-- The exact cyclotomic coordinates identify with the rational polynomial quotient as algebras. -/
noncomputable def algEquivAdjoinRoot (m : ℕ) [NeZero m] :
    CycModel m ≃ₐ[ℚ] AdjoinRoot (cyclotomic m ℚ) :=
  (equivAdjoinRoot m).toRatAlgEquiv

@[simp] theorem algEquivAdjoinRoot_apply [NeZero m] (x : CycModel m) :
    algEquivAdjoinRoot m x = equivAdjoinRoot m x := rfl

/-- The standard coordinate basis is the power basis of the cyclotomic root. -/
noncomputable def powerBasis (m : ℕ) [NeZero m] : PowerBasis ℚ (CycModel m) where
  gen := root m
  dim := m.totient
  basis := StructAlg.basis
  basis_eq_pow i := by
    apply (equivAdjoinRoot m).injective
    rw [map_pow, equivAdjoinRoot_root]
    change Catalogue.Properties.structAlgEquiv (tensor m) (quotientBasis m) (StructAlg.basis i) = _
    rw [Catalogue.Properties.structAlgEquiv_basis, quotientBasis_apply]

/-- The multiplication tensor of the exact power basis is the computed cyclotomic tensor. -/
theorem structureTensor_powerBasis (m : ℕ) [NeZero m] :
    structureTensor (powerBasis m).basis = tensor m :=
  StructAlg.structureTensor_basis

private noncomputable def quotientEquivCyclotomicField (m : ℕ) [NeZero m] :
    letI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
    { e : AdjoinRoot (cyclotomic m ℚ) ≃ₐ[ℚ] CyclotomicField m ℚ //
      e (AdjoinRoot.root (cyclotomic m ℚ)) = IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) } := by
  letI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
  let hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  let b := hζ.powerBasis ℚ
  have hmin : minpoly ℚ b.gen = cyclotomic m ℚ :=
    (congrArg (minpoly ℚ) (hζ.powerBasis_gen ℚ)).trans
      (hζ.minpoly_eq_cyclotomic_of_irreducible irreducible).symm
  have hroot : aeval (AdjoinRoot.root (cyclotomic m ℚ)) (minpoly ℚ b.gen) = 0 := by
    rw [hmin]
    exact (AdjoinRoot.aeval_eq (f := cyclotomic m ℚ) _).trans AdjoinRoot.mk_self
  have hgen : aeval b.gen (cyclotomic m ℚ) = 0 := by
    rw [← hmin]
    exact minpoly.aeval ℚ b.gen
  exact ⟨AdjoinRoot.equiv' (cyclotomic m ℚ) b hroot hgen,
    (AdjoinRoot.liftAlgHom_root (cyclotomic m ℚ) (Algebra.ofId ℚ _) b.gen hgen).trans
      (hζ.powerBasis_gen ℚ)⟩

/-- The exact model is isomorphic to Mathlib's rational cyclotomic field. -/
noncomputable def equivCyclotomicField (m : ℕ) [NeZero m] :
    CycModel m ≃ₐ[ℚ] CyclotomicField m ℚ :=
  (algEquivAdjoinRoot m).trans (quotientEquivCyclotomicField m).val

/-- The field isomorphism sends the coordinate root to Mathlib's chosen primitive root. -/
@[simp] theorem equivCyclotomicField_root (m : ℕ) [NeZero m] :
    letI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
    equivCyclotomicField m (root m) = IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) := by
  change (quotientEquivCyclotomicField m).val (algEquivAdjoinRoot m (root m)) = _
  rw [algEquivAdjoinRoot_apply, equivAdjoinRoot_root]
  exact (quotientEquivCyclotomicField m).property

/-- The chosen complex root has argument `2π/m`. -/
noncomputable def complexRoot (m : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)

/-- The chosen complex root is primitive at every positive index. -/
theorem complexRoot_isPrimitive (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (complexRoot m) m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)

private theorem aeval_complexRoot (m : ℕ) [NeZero m] :
    aeval (complexRoot m) (cyclotomic m ℚ) = 0 := by
  rw [← eval_map_algebraMap, ← IsRoot.def, map_cyclotomic]
  exact (isRoot_cyclotomic_iff_charZero (NeZero.pos m)).mpr (complexRoot_isPrimitive m)

/-- The complex embedding sends the cyclotomic variable to the chosen primitive complex root. -/
noncomputable def complexEmbedding (m : ℕ) [NeZero m] : CycModel m →ₐ[ℚ] ℂ :=
  (AdjoinRoot.liftAlgHom (cyclotomic m ℚ) (Algebra.ofId ℚ ℂ)
    (complexRoot m) (aeval_complexRoot m)).comp (algEquivAdjoinRoot m).toAlgHom

/-- The cyclotomic embedding into the complex numbers is injective. -/
theorem complexEmbedding_injective (m : ℕ) [NeZero m] :
    Function.Injective (complexEmbedding m) := (complexEmbedding m).injective

/-- The image of a polynomial class is its evaluation at the chosen complex root. -/
@[simp] theorem complexEmbedding_ofPolynomial [NeZero m] (p : ℚ[X]) :
    complexEmbedding m (ofPolynomial m p) = aeval (complexRoot m) p := by
  let f := AdjoinRoot.liftAlgHom (cyclotomic m ℚ) (Algebra.ofId ℚ ℂ)
    (complexRoot m) (aeval_complexRoot m)
  change f (algEquivAdjoinRoot m (ofPolynomial m p)) = _
  rw [algEquivAdjoinRoot_apply, equivAdjoinRoot_ofPolynomial]
  rfl

@[simp] theorem complexEmbedding_root (m : ℕ) [NeZero m] :
    complexEmbedding m (root m) = complexRoot m := by simp [root]

/-- The Gaussian model embeds with the variable mapped to the positive imaginary unit. -/
@[simp] theorem complexEmbedding_root_four : complexEmbedding 4 (root 4) = Complex.I := by
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [complexEmbedding_root, complexRoot, h, Complex.exp_pi_div_two_mul_I]

/-- The representative of the variable is a primitive root of unity in the exact model. -/
theorem root_isPrimitive (m : ℕ) [NeZero m] : IsPrimitiveRoot (root m) m := by
  apply (IsPrimitiveRoot.map_iff_of_injective (f := complexEmbedding m) (complexEmbedding_injective m)).mp
  rw [complexEmbedding_root]
  exact complexRoot_isPrimitive m

private theorem complexEmbedding_smul [NeZero m] (q : ℚ) (x : CycModel m) :
    complexEmbedding m (q • x) = q • complexEmbedding m x :=
  (complexEmbedding m).toLinearMap.map_smul q x

/-- In the complex embedding the coefficients of the exact model multiply powers of the root. -/
theorem complexEmbedding_apply [NeZero m] (x : CycModel m) :
    complexEmbedding m x = ∑ i : Fin m.totient, x i • complexRoot m ^ i.val := by
  have hx : ∑ i : Fin m.totient, x i • (powerBasis m).basis i = x :=
    (powerBasis m).basis.sum_repr x
  calc
    _ = complexEmbedding m (∑ i : Fin m.totient, x i • (powerBasis m).basis i) :=
      congrArg (complexEmbedding m) hx.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hb : (powerBasis m).basis i = root m ^ i.val := (powerBasis m).basis_eq_pow i
      have he : complexEmbedding m ((powerBasis m).basis i) = complexRoot m ^ i.val := by
        rw [hb, map_pow, complexEmbedding_root]
      exact (complexEmbedding_smul _ _).trans (congrArg (fun y : ℂ => x i • y) he)

/-- Complex conjugation on exact coordinates sends each basis power `ζ^i` to `ζ^(m-i)`. -/
def conjugate (x : CycModel m) : CycModel m :=
  ∑ i : Fin m.totient, x i • ofPolynomial m (polyTerm (m - i.val) 1)

private theorem complexRoot_inv (m : ℕ) [NeZero m] :
    (complexRoot m)⁻¹ = star (complexRoot m) :=
  Complex.inv_eq_conj ((complexRoot_isPrimitive m).norm'_eq_one (NeZero.ne m))

private theorem complexRoot_pow_sub [NeZero m] (i : Fin m.totient) :
    complexRoot m ^ (m - i.val) = star (complexRoot m ^ i.val) := by
  have hi : i.val ≤ m := i.isLt.le.trans (Nat.totient_le m)
  have hpos := complexRoot_isPrimitive m
  rw [pow_sub₀ _ (hpos.ne_zero (NeZero.ne m)) hi, hpos.pow_eq_one, one_mul,
    ← inv_pow, complexRoot_inv, star_pow]

/-- The computed conjugation agrees with conjugation on the complex embedding. -/
theorem complexEmbedding_conjugate [NeZero m] (x : CycModel m) :
    complexEmbedding m (conjugate x) = star (complexEmbedding m x) := by
  calc
    _ = ∑ i : Fin m.totient, x i • complexRoot m ^ (m - i.val) := by
      simp only [conjugate, map_sum, complexEmbedding_smul, complexEmbedding_ofPolynomial,
        polyTerm_eq, map_pow, aeval_X, map_one, one_mul]
    _ = _ := by
      rw [complexEmbedding_apply]
      change _ = starRingEnd ℂ (∑ i : Fin m.totient, x i • complexRoot m ^ i.val)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      simp only [starRingEnd_apply, eq_ratCast, star_ratCast, complexRoot_pow_sub]

@[simp] theorem conjugate_conjugate [NeZero m] (x : CycModel m) : conjugate (conjugate x) = x := by
  apply complexEmbedding_injective m
  simp only [complexEmbedding_conjugate, star_star]

/-- Complex conjugation is an involutive rational algebra automorphism of the exact model. -/
def conjugation (m : ℕ) [NeZero m] : CycModel m ≃ₐ[ℚ] CycModel m where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  map_mul' x y := by
    apply complexEmbedding_injective m
    simp only [map_mul, complexEmbedding_conjugate, star_mul, mul_comm]
  map_add' x y := by
    apply complexEmbedding_injective m
    simp only [map_add, complexEmbedding_conjugate, star_add]
  commutes' q := by
    apply complexEmbedding_injective m
    simp only [complexEmbedding_conjugate, eq_ratCast, map_ratCast, star_ratCast]

/-- Conjugation sends the cyclotomic root to its inverse. -/
@[simp] theorem conjugate_root (m : ℕ) [NeZero m] : conjugate (root m) = (root m)⁻¹ := by
  apply complexEmbedding_injective m
  rw [complexEmbedding_conjugate, map_inv₀, complexEmbedding_root, complexRoot_inv]

end CycModel

end OpenTanuki.FieldTheory
