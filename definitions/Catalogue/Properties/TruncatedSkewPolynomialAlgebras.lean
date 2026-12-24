import Catalogue.TruncatedSkewPolynomialAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf
import Mathlib.FieldTheory.Finite.Basic

/-! The properties of the truncated skew polynomial algebras `L[x; σ]/(x^n)` that the record
O000123 asserts, for `L := K[y]/(g)` over a finite field `K` with `q` elements and `σ(a) := a^q`.

The basis element `y^a x^i` is the pair `(i, a)`, and the coefficient of `y^e x^k` in
`(y^a x^i)(y^c x^j)` is the coordinate `e` of `y^a σ^i(y^c)` in the basis `1, y, …, y^{m-1}` of `L`
when `i + j = k` (`tensor_eq`). The map `σ^i(a) = a^{q^i}` is a `K`-algebra endomorphism of `L`
(`exists_frobenius`), so that coordinates of products can be expanded in the basis
(`repr_mul_eq_sum`, `repr_mul_pow_eq_sum`).

* The structure constants satisfy the associativity equations (`tensor_assoc`), because
  `y^a σ^i(y^c) σ^{i+j}(y^e) = y^a σ^i(y^c σ^j(y^e))`, and `y^0 x^0` is an identity, for every monic
  `g` of degree `m`; so the algebra is associative (`isAssociative`) and unital (`isUnital`), with
  the ring structure `instRing` that the definition module leaves out.
* For `g` irreducible, so that `L` is a field, the algebra is local (`isLocal`): the power of `x`
  is a weight that the product does not lower, and the elements of weight `0` form a copy of the
  field `L` (`iota_mul`).
* For `g` irreducible of degree `m ≥ 2` and `n ≥ 2` the algebra is not commutative
  (`not_isCommutative`): `y^q ≠ y` in `L` (`root_pow_card_ne`), since otherwise `σ` would fix `L`
  and `L` would have at most `q` elements, and `x y = σ(y) x = y^q x` while `y x` is a basis
  element. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal Polynomial

namespace TruncatedSkewPolynomialAlgebras

variable {m n : ℕ} {K : Type*} [Field K] [Fintype K] {g : K[X]} (hg : g.Monic)
  (hdeg : g.natDegree = m)

/-- The basis `1, y, …, y^{m-1}` of `L = K[y]/(g)`. -/
noncomputable abbrev basisL (hg : g.Monic) (hdeg : g.natDegree = m) :
    Module.Basis (Fin m) K (AdjoinRoot g) :=
  monicQuotientBasis g m (hdeg ▸ degree_le_natDegree) (hdeg ▸ hg.coeff_natDegree)

omit [Fintype K] in
/-- The `a`-th element of the basis of `L` is `y^a`. -/
theorem basisL_apply (a : Fin m) : basisL hg hdeg a = AdjoinRoot.root g ^ (a : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ a

/-- The structure constants on the pairs `(i, a)` standing for `y^a x^i`. -/
noncomputable def T' (hg : g.Monic) (hdeg : g.natDegree = m) (x x' x'' : Fin n × Fin m) : K :=
  if (x.1 : ℕ) + x'.1 = x''.1 then
    (basisL hg hdeg).repr (AdjoinRoot.root g ^ (x.2 : ℕ) *
      (AdjoinRoot.root g ^ (x'.2 : ℕ)) ^ (Fintype.card K ^ (x.1 : ℕ))) x''.2
  else 0

/-- The structure constants of the algebra are those of `T'`, numbered by `indexEquiv m n`. -/
theorem tensor_eq : tensor m n K g hg hdeg = numbered (indexEquiv m n) (T' hg hdeg) := rfl

/-- The `i`-th power of the Frobenius `σ(a) := a^q` is a `K`-algebra endomorphism of `L`. -/
theorem exists_frobenius (i : ℕ) :
    ∃ φ : AdjoinRoot g →ₐ[K] AdjoinRoot g, ∀ a, φ a = a ^ (Fintype.card K ^ i) := by
  induction i with
  | zero => exact ⟨AlgHom.id K _, fun a => by simp⟩
  | succ i ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨(FiniteField.frobeniusAlgHom K (AdjoinRoot g)).comp φ, fun a => ?_⟩
    simp only [AlgHom.comp_apply, hφ, FiniteField.coe_frobeniusAlgHom, ← pow_mul, pow_succ]

omit [Fintype K] in
/-- The coordinates of a product: `[zw]_k = ∑_a [z]_a [y^a w]_k`. -/
theorem repr_mul_eq_sum (z w : AdjoinRoot g) (k : Fin m) :
    (basisL hg hdeg).repr (z * w) k =
      ∑ a, (basisL hg hdeg).repr z a * (basisL hg hdeg).repr (basisL hg hdeg a * w) k := by
  conv_lhs => rw [← (basisL hg hdeg).sum_repr z]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates of a product with a power of the Frobenius:
`[z σ^i(w)]_k = ∑_c [w]_c [z σ^i(y^c)]_k`. -/
theorem repr_mul_pow_eq_sum (i : ℕ) (z w : AdjoinRoot g) (k : Fin m) :
    (basisL hg hdeg).repr (z * w ^ (Fintype.card K ^ i)) k =
      ∑ c, (basisL hg hdeg).repr w c *
        (basisL hg hdeg).repr (z * basisL hg hdeg c ^ (Fintype.card K ^ i)) k := by
  obtain ⟨φ, hφ⟩ := exists_frobenius (g := g) i
  simp only [← hφ]
  conv_lhs => rw [← (basisL hg hdeg).sum_repr w]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The structure constants satisfy the associativity equations, for every monic `g`. -/
theorem T'_assoc : IsAssoc (T' (n := n) hg hdeg) := by
  rintro ⟨i, a⟩ ⟨j, c⟩ ⟨k, e⟩ ⟨s, f⟩
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [T']
  by_cases hs : (i : ℕ) + j + k = s
  · have hij : (i : ℕ) + j < n := by omega
    have hjk : (j : ℕ) + k < n := by omega
    have hs' : (i : ℕ) + (j + k) = s := by omega
    rw [sum_eq_single ⟨i + j, hij⟩ (fun t _ ht => sum_eq_zero fun a' _ => by
        rw [ite_eq_right (fun h => ht (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (mem_univ _) h),
      sum_eq_single ⟨j + k, hjk⟩ (fun t _ ht => sum_eq_zero fun c' _ => by
        rw [ite_eq_right (fun h => ht (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (mem_univ _) h)]
    simp only [hs, hs', ↓reduceIte]
    have e1 := repr_mul_eq_sum (hg := hg) (hdeg := hdeg)
      (AdjoinRoot.root g ^ (a : ℕ) * (AdjoinRoot.root g ^ (c : ℕ)) ^ (Fintype.card K ^ (i : ℕ)))
      ((AdjoinRoot.root g ^ (e : ℕ)) ^ (Fintype.card K ^ ((i : ℕ) + j))) f
    have e2 := repr_mul_pow_eq_sum (hg := hg) (hdeg := hdeg) i (AdjoinRoot.root g ^ (a : ℕ))
      (AdjoinRoot.root g ^ (c : ℕ) * (AdjoinRoot.root g ^ (e : ℕ)) ^ (Fintype.card K ^ (j : ℕ))) f
    simp only [basisL_apply hg hdeg] at e1 e2
    rw [← e1, ← e2]
    congr 2
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  · rw [sum_eq_zero fun t _ => sum_eq_zero fun a' _ => ?_, sum_eq_zero fun t _ => sum_eq_zero
      fun c' _ => ?_]
    · split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
    · split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

/-- The structure constants of the algebra satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor m n K g hg hdeg) :=
  numbered_assoc _ (T'_assoc hg hdeg)

/-- The coordinates of `1 = y^0 x^0` on the pairs. -/
def unitVec (K : Type*) [Field K] (x : Fin n × Fin m) : K :=
  if (x.1 : ℕ) = 0 ∧ (x.2 : ℕ) = 0 then 1 else 0

omit [Fintype K] in
/-- The coordinates of a basis element `y^c` of `L`. -/
theorem repr_root_pow (c e : Fin m) :
    (basisL hg hdeg).repr (AdjoinRoot.root g ^ (c : ℕ)) e = if c = e then 1 else 0 := by
  rw [← basisL_apply hg hdeg, Module.Basis.repr_self, Finsupp.single_apply]

/-- `1 = y^0 x^0` is a left identity. -/
theorem unit_isLeftUnit : IsLeftUnit (T' (n := n) hg hdeg) (unitVec K) := by
  rintro ⟨j, c⟩ ⟨k, e⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  rw [sum_eq_single (⟨0, hn⟩, ⟨0, hm⟩) (fun p _ hp => ?_) (fun h => absurd (mem_univ _) h)]
  · simp only [unitVec, T', and_self, ↓reduceIte, one_mul, zero_add, pow_zero, pow_one,
      repr_root_pow hg hdeg, Prod.mk.injEq]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right (fun h => hjk (Fin.ext h)), ite_eq_right (fun h => hjk h.1)]
  · rw [unitVec, ite_eq_right, zero_mul]
    exact fun h => hp (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- `1 = y^0 x^0` is a right identity. -/
theorem unit_isRightUnit : IsRightUnit (T' (n := n) hg hdeg) (unitVec K) := by
  rintro ⟨i, a⟩ ⟨k, e⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  rw [sum_eq_single (⟨0, hn⟩, ⟨0, hm⟩) (fun p _ hp => ?_) (fun h => absurd (mem_univ _) h)]
  · simp only [unitVec, T', and_self, ↓reduceIte, one_mul, add_zero, pow_zero, one_pow, mul_one,
      repr_root_pow hg hdeg, Prod.mk.injEq]
    by_cases hik : i = k
    · subst hik; simp
    · rw [ite_eq_right (fun h => hik (Fin.ext h)), ite_eq_right (fun h => hik h.1)]
  · rw [unitVec, ite_eq_right, zero_mul]
    exact fun h => hp (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The coordinates of the identity `y^0 x^0`. -/
def one (m n : ℕ) (K : Type*) [Field K] : Fin (m * n) → K := unitVec K ∘ indexEquiv m n

end TruncatedSkewPolynomialAlgebras

/-- `L[x; σ]/(x^n)` is an associative ring with identity `y^0 x^0`, for every monic `g` of degree
`m`. -/
noncomputable instance TruncatedSkewPolynomialAlgebras.instRing (m n : ℕ) (K : Type*) [Field K]
    [Fintype K] (g : Polynomial K) (hg : g.Monic) (hdeg : g.natDegree = m) :
    Ring (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
  StructAlg.ring (show StructAlg _ _ from TruncatedSkewPolynomialAlgebras.one m n K)
    (StructAlg.mul_of_isLeftUnit
      (numbered_isLeftUnit _ (TruncatedSkewPolynomialAlgebras.unit_isLeftUnit hg hdeg)))
    (StructAlg.mul_of_isRightUnit
      (numbered_isRightUnit _ (TruncatedSkewPolynomialAlgebras.unit_isRightUnit hg hdeg)))
    (StructAlg.mul_assoc_of_isAssoc (TruncatedSkewPolynomialAlgebras.tensor_assoc hg hdeg))

/-- `L[x; σ]/(x^n)` is an associative unital `K`-algebra. -/
noncomputable instance TruncatedSkewPolynomialAlgebras.instAlgebra (m n : ℕ) (K : Type*)
    [Field K] [Fintype K] (g : Polynomial K) (hg : g.Monic) (hdeg : g.natDegree = m) :
    Algebra K (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

namespace TruncatedSkewPolynomialAlgebras

/-- `L[x; σ]/(x^n)` is associative, for every finite field `K` and every monic `g` of degree
`m`. -/
theorem isAssociative (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hg : g.Monic) (hdeg : g.natDegree = m) :
    IsAssociative (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
  isAssociative_ring

/-- `L[x; σ]/(x^n)` is unital, with identity `y^0 x^0`, for every finite field `K` and every monic
`g` of degree `m`. -/
theorem isUnital (m n : ℕ) (K : Type*) [Field K] [Fintype K] (g : Polynomial K) (hg : g.Monic)
    (hdeg : g.natDegree = m) : Properties.IsUnital (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) :=
  isUnital_ring

/-- The coordinates of a product in the algebra, through the numbering of the basis by pairs. -/
theorem mul_apply_pairs {m n : ℕ} {K : Type*} [Field K] [Fintype K] {g : Polynomial K}
    {hg : g.Monic} {hdeg : g.natDegree = m} (x y : TruncatedSkewPolynomialAlgebras m n K g hg hdeg)
    (w : Fin (m * n)) :
    (x * y) w = ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, T' hg hdeg p q (indexEquiv m n w) *
      x ((indexEquiv m n).symm p) * y ((indexEquiv m n).symm q) := by
  show (x * y : StructAlg K (tensor m n K g hg hdeg)) w = _
  rw [StructAlg.mul_apply, ← (indexEquiv m n).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (indexEquiv m n).symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [tensor_eq hg hdeg, numbered, Equiv.apply_symm_apply]

variable {m n : ℕ} {K : Type*} [Field K] [Fintype K] {g : Polynomial K} {hg : g.Monic}
  {hdeg : g.natDegree = m}

/-- The copy of `L` in weight `0`: `ℓ ↦ ℓ x^0`, with the coordinates of `ℓ` at the pairs `(0, a)`. -/
noncomputable def iota (hg : g.Monic) (hdeg : g.natDegree = m) (ℓ : AdjoinRoot g) :
    TruncatedSkewPolynomialAlgebras m n K g hg hdeg :=
  fun u => if ((indexEquiv m n u).1 : ℕ) = 0 then (basisL hg hdeg).repr ℓ (indexEquiv m n u).2
    else 0

/-- A double sum over pairs of terms supported where both first components are `t₀` collapses to
the sum over the second components. -/
theorem collapse {n m : ℕ} {R : Type*} [CommRing R] (G : Fin m → Fin m → R) (t₀ : Fin n) :
    ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, (if p.1 = t₀ ∧ q.1 = t₀ then G p.2 q.2 else 0) =
      ∑ a, ∑ c, G a c := by
  simp only [Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The coordinates of the copy of `ℓ ∈ L` at the pairs. -/
theorem iota_symm_apply (hn : 0 < n) (ℓ : AdjoinRoot g) (p : Fin n × Fin m) :
    iota (n := n) hg hdeg ℓ ((indexEquiv m n).symm p) =
      if p.1 = ⟨0, hn⟩ then (basisL hg hdeg).repr ℓ p.2 else 0 := by
  simp only [iota, Equiv.apply_symm_apply, Fin.ext_iff]

/-- The copy of `L` in weight `0` is closed under the product: `(ℓ x^0)(ℓ' x^0) = ℓℓ' x^0`. -/
theorem iota_mul (hn : 0 < n) (ℓ ℓ' : AdjoinRoot g) :
    iota (n := n) hg hdeg ℓ * iota hg hdeg ℓ' = iota hg hdeg (ℓ * ℓ') := by
  refine StructAlg.ext fun w => ?_
  rw [mul_apply_pairs]
  have key : ∀ p q : Fin n × Fin m, T' hg hdeg p q (indexEquiv m n w) *
      iota (n := n) hg hdeg ℓ ((indexEquiv m n).symm p) *
        iota hg hdeg ℓ' ((indexEquiv m n).symm q) =
      if p.1 = ⟨0, hn⟩ ∧ q.1 = ⟨0, hn⟩ then T' hg hdeg (⟨0, hn⟩, p.2) (⟨0, hn⟩, q.2)
        (indexEquiv m n w) * (basisL hg hdeg).repr ℓ p.2 * (basisL hg hdeg).repr ℓ' q.2 else 0 := by
    rintro ⟨t, a⟩ ⟨t', c⟩
    rw [iota_symm_apply (hg := hg) (hdeg := hdeg) hn, iota_symm_apply (hg := hg) (hdeg := hdeg) hn]
    by_cases ht : t = ⟨0, hn⟩ <;> by_cases ht' : t' = ⟨0, hn⟩ <;> simp [ht, ht']
  simp only [key]
  rw [collapse (fun a c => T' hg hdeg (⟨0, hn⟩, a) (⟨0, hn⟩, c) (indexEquiv m n w) *
    (basisL hg hdeg).repr ℓ a * (basisL hg hdeg).repr ℓ' c)]
  rcases hw : indexEquiv m n w with ⟨k, e⟩
  simp only [iota, hw, T']
  by_cases hk : (k : ℕ) = 0
  · simp only [hk, add_zero, ↓reduceIte, pow_zero, pow_one]
    rw [repr_mul_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm (basisL hg hdeg a) ℓ', repr_mul_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [basisL_apply hg hdeg, basisL_apply hg hdeg, mul_comm (AdjoinRoot.root g ^ (c : ℕ))]
    ring
  · have hk' : ¬(0 : ℕ) + 0 = k := by omega
    simp only [hk', hk, ↓reduceIte, zero_mul, sum_const_zero]

/-- The identity `y^0 x^0` is the copy of `1 ∈ L`. -/
theorem iota_one (hm : 0 < m) :
    iota (n := n) hg hdeg 1 = TruncatedSkewPolynomialAlgebras.one m n K := by
  funext u
  have h1 : (basisL hg hdeg).repr 1 = Finsupp.single ⟨0, hm⟩ 1 := by
    rw [show (1 : AdjoinRoot g) = basisL hg hdeg ⟨0, hm⟩ by rw [basisL_apply hg hdeg, pow_zero],
      Module.Basis.repr_self]
  show iota (n := n) hg hdeg 1 u = unitVec K (indexEquiv m n u)
  simp only [iota, unitVec, h1, Finsupp.single_apply]
  by_cases ha : ((indexEquiv m n u).1 : ℕ) = 0 <;> by_cases hb : ((indexEquiv m n u).2 : ℕ) = 0
  · rw [ite_eq_left ha, ite_eq_left (Fin.ext hb.symm), ite_eq_left ⟨ha, hb⟩]
  · rw [ite_eq_left ha, ite_eq_right (fun h => hb (congrArg Fin.val h).symm),
      ite_eq_right (fun h => hb h.2)]
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]

/-- For `g` irreducible, so that `L` is a field, `L[x; σ]/(x^n)` is local over `K`, for `n ≥ 1`:
the elements with no coordinate at `x^0` form a nilpotent ideal whose quotient is the field
`L`. -/
theorem isLocal (n : ℕ) (hn : 0 < n) (K : Type*) [Field K] [Fintype K] (g : Polynomial K)
    (hg : g.Monic) (hdeg : g.natDegree = m) (hirr : Irreducible g) :
    IsLocal (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) := by
  have : Fact (Irreducible g) := ⟨hirr⟩
  have hm : 0 < m := by
    rw [← hdeg]; exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  let E := indexEquiv m n
  have hone : ∀ u, (TruncatedSkewPolynomialAlgebras.one m n K : Fin (m * n) → K) u =
      unitVec K (E u) := fun _ => rfl
  refine isLocal_of_weight _ _ _ _ (fun u => ((E u).1 : ℕ)) (fun a b c h => ?_) (fun k hk => ?_)
    (fun h0 => ?_) (fun x hx hx0 => ?_)
  · rw [tensor_eq hg hdeg] at h
    simp only [numbered, T', ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨h, -⟩ := h
    exact h.le
  · show (TruncatedSkewPolynomialAlgebras.one m n K : Fin (m * n) → K) k = 0
    rw [hone, unitVec, ite_eq_right]
    exact fun h => hk h.1
  · have := congrArg (fun x : Fin (m * n) → K => x (E.symm (⟨0, hn⟩, ⟨0, hm⟩))) h0
    simp only [hone, Equiv.apply_symm_apply, unitVec, and_self, ↓reduceIte] at this
    exact one_ne_zero this
  · -- `x` is the copy of an element `ℓ ≠ 0` of the field `L`
    let ℓ : AdjoinRoot g := ∑ a, x (E.symm (⟨0, hn⟩, a)) • basisL hg hdeg a
    have hrepr : ∀ a, (basisL hg hdeg).repr ℓ a = x (E.symm (⟨0, hn⟩, a)) := fun a => by
      simp only [ℓ, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    have hxι : x = iota (n := n) hg hdeg ℓ := by
      refine StructAlg.ext fun u => ?_
      simp only [iota]
      by_cases hu : ((E u).1 : ℕ) = 0
      · rw [ite_eq_left hu, hrepr]
        congr 1
        rw [Equiv.eq_symm_apply]
        exact Prod.ext (Fin.ext hu) rfl
      · rw [ite_eq_right hu]
        exact hx u hu
    have hℓ : ℓ ≠ 0 := fun h => hx0 (by
      rw [hxι, h]
      refine StructAlg.ext fun u => ?_
      simp [iota])
    rw [hxι]
    refine ⟨⟨iota hg hdeg ℓ, iota hg hdeg ℓ⁻¹, ?_, ?_⟩, rfl⟩
    · exact (iota_mul (hg := hg) (hdeg := hdeg) hn ℓ ℓ⁻¹).trans
        (by rw [mul_inv_cancel₀ hℓ, iota_one (hg := hg) (hdeg := hdeg) hm]; rfl)
    · exact (iota_mul (hg := hg) (hdeg := hdeg) hn ℓ⁻¹ ℓ).trans
        (by rw [inv_mul_cancel₀ hℓ, iota_one (hg := hg) (hdeg := hdeg) hm]; rfl)

/-- For `g` irreducible of degree `m ≥ 2`, the Frobenius moves the root: `y^q ≠ y` in `L`, since
otherwise `σ` would fix `L = K[y]`, and the `q^m > q` elements of the field `L` would be roots of
`X^q - X`. -/
theorem root_pow_card_ne (hg : g.Monic) (hdeg : g.natDegree = m) (hirr : Irreducible g)
    (hm : 2 ≤ m) :
    AdjoinRoot.root g ^ Fintype.card K ≠ AdjoinRoot.root g := by
  have : Fact (Irreducible g) := ⟨hirr⟩
  intro h
  have hfix : FiniteField.frobeniusAlgHom K (AdjoinRoot g) = AlgHom.id K _ :=
    AdjoinRoot.algHom_ext (by rw [FiniteField.coe_frobeniusAlgHom]; exact h)
  have hall : ∀ a : AdjoinRoot g, a ^ Fintype.card K = a := fun a => by
    have := congrArg (fun f : AdjoinRoot g →ₐ[K] AdjoinRoot g => f a) hfix
    simpa [FiniteField.coe_frobeniusAlgHom] using this
  let b := basisL hg hdeg
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card K ^ m := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hle : Fintype.card (AdjoinRoot g) ≤ Fintype.card K := by
    have hne := FiniteField.X_pow_card_sub_X_ne_zero (AdjoinRoot g) hq
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (AdjoinRoot g) hq]
    refine Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) fun a _ => ?_
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hall, sub_self]
  rw [hcard] at hle
  have : Fintype.card K ^ 2 ≤ Fintype.card K ^ m := Nat.pow_le_pow_right (by omega) hm
  nlinarith

/-- For `g` irreducible of degree `m ≥ 2` and `n ≥ 2`, `L[x; σ]/(x^n)` is not commutative:
`x y = y^q x` differs from `y x`. -/
theorem not_isCommutative {n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hirr : Irreducible g) :
    ¬IsCommutative (TruncatedSkewPolynomialAlgebras m n K g hg hdeg) := by
  have hne := root_pow_card_ne hg hdeg hirr hm
  obtain ⟨e, he⟩ : ∃ e, (basisL hg hdeg).repr (AdjoinRoot.root g) e ≠
      (basisL hg hdeg).repr (AdjoinRoot.root g ^ Fintype.card K) e := by
    by_contra hall
    push Not at hall
    exact hne ((basisL hg hdeg).repr.injective (Finsupp.ext hall)).symm
  refine not_isCommutative_of_tensor (i := (indexEquiv m n).symm (⟨0, by omega⟩, ⟨1, by omega⟩))
    (j := (indexEquiv m n).symm (⟨1, by omega⟩, ⟨0, by omega⟩))
    (k := (indexEquiv m n).symm (⟨1, by omega⟩, e)) ?_
  simp only [tensor_eq hg hdeg, numbered, Equiv.apply_symm_apply, T', zero_add, add_zero, ↓reduceIte,
    pow_zero, mul_one, one_mul, pow_one]
  exact he

end TruncatedSkewPolynomialAlgebras

end Catalogue
