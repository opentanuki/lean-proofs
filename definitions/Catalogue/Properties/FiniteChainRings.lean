import Catalogue.FiniteChainRings
import Catalogue.Properties.GaloisRings

/-! The properties of the finite chain rings `S[x]/(g)` over the Galois ring
`S = (ℤ/p^k)[y]/(f)` that the record O000954 asserts, for a prime `p`, `k ≥ 1`, a monic `f` whose
reduction `f̄` modulo `p` is irreducible, and an Eisenstein polynomial
`g = x^e + p(a_{e-1}x^{e-1} + ⋯ + a_0)` of degree `e ≥ 1` over `S`. The statements use of the
Eisenstein condition only that `g` is monic of degree `e` with every coefficient below `x^e`
divisible by `p`, and each says which conditions it uses.

The class `x` of the variable satisfies `x^e ∈ p · S[x]/(g)` (`root_pow_eq_mul`), so it is
nilpotent, as `p^k = 0`. Sending `x` to `0` and reducing `S` modulo `p` gives a surjective
homomorphism `ψ : S[x]/(g) → 𝔽_p[y]/(f̄)` onto a field (`residueMap`), and every element of its
kernel is `c + xw` with `c ∈ pS`, hence nilpotent (`isNilpotent_of_residueMap_eq_zero`).

* `S[x]/(g)` is unital, associative, and commutative (`isUnital`, `isAssociative`,
  `isCommutative`), and finite, Artinian, and noetherian for monic `f` and `g` (`isFiniteRing`,
  `isArtinianRing`, `isNoetherianRing`).
* `S[x]/(g)` is local (`isLocal`), since `ψ` is a surjection onto a field with nilpotent kernel.
* For `k = e = 1` the kernel of `ψ` is zero, so `S[x]/(g) ≅ 𝔽_p[y]/(f̄)` is a field
  (`isField_one_one`), hence reduced (`isReducedRing_one_one`).
* For `k ≥ 2` the element `p`, and for `e ≥ 2` the element `x`, is nonzero and nilpotent, so
  `S[x]/(g)` is neither a field nor reduced (`not_isField_of_two_le_k`, `not_isField_of_two_le_e`,
  `not_isReducedRing_of_two_le_k`, `not_isReducedRing_of_two_le_e`). -/

namespace Catalogue.FiniteChainRings

open Polynomial Properties GaloisRings

variable (p : ℕ) (k : ℕ)

/-- Let `p` and `k` be natural numbers. Then `S[x]/(g)` is unital, with identity `1`. -/
theorem isUnital (f : (ZMod (p ^ k))[X]) (g : (AdjoinRoot f)[X]) :
    Properties.IsUnital (FiniteChainRings p k f g) :=
  isUnital_of_mulOneClass

/-- Let `p` and `k` be natural numbers. Then `S[x]/(g)` is associative. -/
theorem isAssociative (f : (ZMod (p ^ k))[X]) (g : (AdjoinRoot f)[X]) :
    IsAssociative (FiniteChainRings p k f g) :=
  isAssociative_of_semigroup

/-- Let `p` and `k` be natural numbers. Then `S[x]/(g)` is commutative. -/
theorem isCommutative (f : (ZMod (p ^ k))[X]) (g : (AdjoinRoot f)[X]) :
    IsCommutative (FiniteChainRings p k f g) :=
  isCommutative_of_commMagma

/-- The element `p` of `S[x]/(g)` satisfies `p^k = 0`. -/
theorem natCast_pow_eq_zero (f : (ZMod (p ^ k))[X]) (g : (AdjoinRoot f)[X]) :
    (p : FiniteChainRings p k f g) ^ k = 0 := by
  rw [← map_natCast (AdjoinRoot.of g), ← map_pow, GaloisRings.natCast_pow_eq_zero p k f, map_zero]

/-- Let `g` be monic of degree `e` over `S` with every coefficient below `x^e` divisible by `p`.
Then `x^e = p y` for some `y ∈ S[x]/(g)`. -/
theorem root_pow_eq_mul {f : (ZMod (p ^ k))[X]} {g : (AdjoinRoot f)[X]} (hg : g.Monic)
    (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    ∃ y, AdjoinRoot.root g ^ g.natDegree = (p : FiniteChainRings p k f g) * y := by
  choose h hh using hgp
  refine ⟨-∑ i ∈ Finset.range g.natDegree,
    AdjoinRoot.of g (if hi : i < g.natDegree then h i hi else 0) * AdjoinRoot.root g ^ i, ?_⟩
  have h0 : AdjoinRoot.mk g (X ^ g.natDegree +
      ∑ i ∈ Finset.range g.natDegree, C (g.coeff i) * X ^ i) = 0 := by
    rw [← hg.as_sum]
    exact AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_sum] at h0
  rw [mul_neg, Finset.mul_sum, eq_neg_iff_add_eq_zero, ← h0]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < g.natDegree := Finset.mem_range.1 hi
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, dite_eq_left hi', hh i hi', map_mul,
    map_natCast]
  ring

/-- Let `k ≥ 1`, and let `g` be monic over `S` with every coefficient below the leading one
divisible by `p`. Then the class `x` of the variable in `S[x]/(g)` is nilpotent. -/
theorem isNilpotent_root {f : (ZMod (p ^ k))[X]} {g : (AdjoinRoot f)[X]} (hg : g.Monic)
    (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    IsNilpotent (AdjoinRoot.root g) := by
  obtain ⟨y, hy⟩ := root_pow_eq_mul p k hg hgp
  exact ⟨g.natDegree * k, by rw [pow_mul, hy, mul_pow, natCast_pow_eq_zero, zero_mul]⟩

variable [Fact p.Prime]

/-- Let `p` be a prime, `k` a natural number, and `f` and `g` monic. Then `S[x]/(g)` is finite. -/
theorem isFiniteRing {f : (ZMod (p ^ k))[X]} (hf : f.Monic) {g : (AdjoinRoot f)[X]}
    (hg : g.Monic) : IsFiniteRing (FiniteChainRings p k f g) := by
  have : Finite (AdjoinRoot f) := GaloisRings.isFiniteRing p k hf
  have := (AdjoinRoot.powerBasis' hg).finite
  exact Module.finite_of_finite (AdjoinRoot f)

/-- Let `p` be a prime, `k` a natural number, and `f` and `g` monic. Then `S[x]/(g)` is
Artinian, being finite. -/
theorem isArtinianRing {f : (ZMod (p ^ k))[X]} (hf : f.Monic) {g : (AdjoinRoot f)[X]}
    (hg : g.Monic) : IsArtinianRing (FiniteChainRings p k f g) :=
  have : Finite (FiniteChainRings p k f g) := isFiniteRing p k hf hg
  isArtinian_of_finite

/-- Let `p` be a prime, `k` a natural number, and `f` and `g` monic. Then `S[x]/(g)` is
noetherian, being finite. -/
theorem isNoetherianRing {f : (ZMod (p ^ k))[X]} (hf : f.Monic) {g : (AdjoinRoot f)[X]}
    (hg : g.Monic) : IsNoetherianRing (FiniteChainRings p k f g) :=
  have : Finite (FiniteChainRings p k f g) := isFiniteRing p k hf hg
  isNoetherian_of_finite _ _

variable {k} (hk : k ≠ 0)

/-- The reduction of `p` in `𝔽_p[y]/(f̄)` is `0`. -/
private theorem reductionMap_natCast (f : (ZMod (p ^ k))[X]) :
    reductionMap p hk f (p : AdjoinRoot f) = 0 := by
  rw [map_natCast, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]

/-- The residue homomorphism `ψ : S[x]/(g) → 𝔽_p[y]/(f̄)`, which sends `x` to `0` and reduces `S`
modulo `p`, for `g` with constant coefficient divisible by `p`. -/
noncomputable def residueMap (f : (ZMod (p ^ k))[X]) {g : (AdjoinRoot f)[X]}
    (hg0 : (p : AdjoinRoot f) ∣ g.coeff 0) :
    FiniteChainRings p k f g →+* AdjoinRoot (f.map (reduction p hk)) :=
  AdjoinRoot.lift (reductionMap p hk f) 0 (by
    obtain ⟨c, hc⟩ := hg0
    rw [eval₂_at_zero, hc, map_mul, reductionMap_natCast, zero_mul])

/-- The residue homomorphism sends the class of `q` to the reduction of its constant
coefficient. -/
theorem residueMap_mk (f : (ZMod (p ^ k))[X]) {g : (AdjoinRoot f)[X]}
    (hg0 : (p : AdjoinRoot f) ∣ g.coeff 0) (q : (AdjoinRoot f)[X]) :
    residueMap p hk f hg0 (AdjoinRoot.mk g q) = reductionMap p hk f (q.coeff 0) := by
  rw [residueMap, AdjoinRoot.lift_mk, eval₂_at_zero]

/-- The residue homomorphism is surjective. -/
theorem residueMap_surjective (f : (ZMod (p ^ k))[X]) {g : (AdjoinRoot f)[X]}
    (hg0 : (p : AdjoinRoot f) ∣ g.coeff 0) : Function.Surjective (residueMap p hk f hg0) := by
  intro z
  obtain ⟨s, rfl⟩ := reductionMap_surjective p hk f z
  exact ⟨AdjoinRoot.mk g (C s), by rw [residueMap_mk, coeff_C_zero]⟩

/-- Every element of the kernel of the residue homomorphism is `c + xw` with `c = pv` for some
`v ∈ S`. -/
theorem eq_of_residueMap_eq_zero (f : (ZMod (p ^ k))[X]) {g : (AdjoinRoot f)[X]}
    (hg0 : (p : AdjoinRoot f) ∣ g.coeff 0) {z : FiniteChainRings p k f g}
    (hz : residueMap p hk f hg0 z = 0) :
    ∃ v w, z = AdjoinRoot.of g ((p : AdjoinRoot f) * v) + AdjoinRoot.root g * w := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [residueMap_mk] at hz
  obtain ⟨v, hv⟩ := eq_mul_of_reductionMap_eq_zero p hk f hz
  obtain ⟨q', hq'⟩ := X_dvd_sub_C (p := q)
  refine ⟨v, AdjoinRoot.mk g q', ?_⟩
  rw [← hv]
  conv_lhs => rw [show q = C (q.coeff 0) + X * q' by rw [← hq']; ring]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

/-- Let `k ≥ 1`, and let `g` be monic of degree `e ≥ 1` over `S` with every coefficient below
`x^e` divisible by `p`. Then every element of the kernel of the residue homomorphism is
nilpotent. -/
theorem isNilpotent_of_residueMap_eq_zero (f : (ZMod (p ^ k))[X]) {g : (AdjoinRoot f)[X]}
    (hg : g.Monic) (he : g.natDegree ≠ 0)
    (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) {z : FiniteChainRings p k f g}
    (hz : residueMap p hk f (hgp 0 (Nat.pos_of_ne_zero he)) z = 0) : IsNilpotent z := by
  obtain ⟨v, w, rfl⟩ := eq_of_residueMap_eq_zero p hk f _ hz
  refine Commute.isNilpotent_add (Commute.all _ _) ⟨k, ?_⟩
    (Commute.isNilpotent_mul_right (Commute.all _ _) (isNilpotent_root p k hg hgp))
  rw [map_mul, map_natCast, mul_pow, natCast_pow_eq_zero, zero_mul]

/-- Let `p` be a prime, `k ≥ 1`, `f` a polynomial over `ℤ/p^k` with irreducible reduction modulo
`p`, and `g` monic of degree `e ≥ 1` over `S` with every coefficient below `x^e` divisible by `p`.
Then `S[x]/(g)` is local. -/
theorem isLocal {f : (ZMod (p ^ k))[X]} (hf : Irreducible (f.map (reduction p hk)))
    {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : g.natDegree ≠ 0)
    (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    IsLocal (FiniteChainRings p k f g) := by
  have := Fact.mk hf
  exact isLocal_of_surjective_of_isNilpotent _ (residueMap_surjective p hk f _)
    fun z hz => isNilpotent_of_residueMap_eq_zero p hk f hg he hgp hz

/-- Let `p` be a prime, `f` a polynomial over `ℤ/p` with irreducible reduction modulo `p`, and `g`
monic of degree `1` over `S` with constant coefficient divisible by `p`. Then `S[x]/(g)` is a
field, being isomorphic to `𝔽_p[y]/(f̄)` by the residue homomorphism, whose kernel is zero. -/
theorem isField_one_one {f : (ZMod (p ^ 1))[X]} (hf : Irreducible (f.map (reduction p one_ne_zero)))
    {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : g.natDegree = 1)
    (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    Properties.IsField (FiniteChainRings p 1 f g) := by
  have := Fact.mk hf
  have hp : (p : FiniteChainRings p 1 f g) = 0 := by
    rw [← pow_one (p : FiniteChainRings p 1 f g), natCast_pow_eq_zero]
  have hx : AdjoinRoot.root g = 0 := by
    obtain ⟨y, hy⟩ := root_pow_eq_mul p 1 hg hgp
    rwa [he, pow_one (AdjoinRoot.root g), hp, zero_mul] at hy
  have hinj : Function.Injective (residueMap p one_ne_zero f (hgp 0 (by omega))) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨v, w, rfl⟩ := eq_of_residueMap_eq_zero p one_ne_zero f _ hz
    rw [map_mul, map_natCast, hp, zero_mul, hx, zero_mul, add_zero]
  exact (isField_congr (RingEquiv.ofBijective _
    ⟨hinj, residueMap_surjective p one_ne_zero f _⟩).toMulEquiv).2 (Field.toIsField _)

/-- Under the hypotheses of `isField_one_one`, `S[x]/(g)` is reduced. -/
theorem isReducedRing_one_one {f : (ZMod (p ^ 1))[X]}
    (hf : Irreducible (f.map (reduction p one_ne_zero))) {g : (AdjoinRoot f)[X]} (hg : g.Monic)
    (he : g.natDegree = 1) (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    IsReducedRing (FiniteChainRings p 1 f g) :=
  let := (isField_one_one p hf hg he hgp).toField
  inferInstanceAs (IsReduced (FiniteChainRings p 1 f g))

/-- For `k ≥ 2`, a monic `f` of positive degree, and a monic `g` of positive degree, the element
`p` of `S[x]/(g)` is not zero. -/
theorem natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hfdeg : f.natDegree ≠ 0) {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : g.natDegree ≠ 0) :
    (p : FiniteChainRings p k f g) ≠ 0 := by
  have : Nontrivial (AdjoinRoot f) := ⟨⟨_, _, GaloisRings.natCast_ne_zero p hk hf hfdeg⟩⟩
  rw [← map_natCast (AdjoinRoot.of g)]
  exact (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_monic_of_degree_pos hg
    (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero he)))).2
    (GaloisRings.natCast_ne_zero p hk hf hfdeg)

omit [Fact p.Prime] in
/-- For `e ≥ 2` and a monic `g` of degree `e` over a nonzero `S`, the class `x` of the variable is
not zero. -/
theorem root_ne_zero {k : ℕ} {f : (ZMod (p ^ k))[X]} [Nontrivial (AdjoinRoot f)]
    {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : 2 ≤ g.natDegree) :
    AdjoinRoot.root g ≠ 0 :=
  adjoinRoot_mk_ne_zero hg X_ne_zero (by rw [natDegree_X]; omega)

/-- Let `p` be a prime, `k ≥ 2`, `f` monic of positive degree, and `g` monic of positive degree.
Then `S[x]/(g)` is not reduced, since `p` is nonzero and `p^k = 0`. -/
theorem not_isReducedRing_of_two_le_k {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hfdeg : f.natDegree ≠ 0) {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : g.natDegree ≠ 0) :
    ¬IsReducedRing (FiniteChainRings p k f g) := fun h =>
  natCast_ne_zero p hk hf hfdeg hg he (h.eq_zero _ ⟨k, natCast_pow_eq_zero p k f g⟩)

/-- Let `p` be a prime, `k ≥ 2`, `f` monic of positive degree, and `g` monic of positive degree.
Then `S[x]/(g)` is not a field, since `p` is nonzero and `p^k = 0`. -/
theorem not_isField_of_two_le_k {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hfdeg : f.natDegree ≠ 0) {g : (AdjoinRoot f)[X]} (hg : g.Monic) (he : g.natDegree ≠ 0) :
    ¬Properties.IsField (FiniteChainRings p k f g) := fun h =>
  let := h.toField
  not_isReducedRing_of_two_le_k p hk hf hfdeg hg he
    (inferInstanceAs (IsReduced (FiniteChainRings p k f g)))

/-- Let `p` be a prime, `k ≥ 1`, `f` monic with irreducible reduction modulo `p`, and `g` monic of
degree `e ≥ 2` over `S` with every coefficient below `x^e` divisible by `p`. Then `S[x]/(g)` is not
reduced, since `x` is nonzero and nilpotent. -/
theorem not_isReducedRing_of_two_le_e {f : (ZMod (p ^ k))[X]}
    (hf : Irreducible (f.map (reduction p hk))) {g : (AdjoinRoot f)[X]} (hg : g.Monic)
    (he : 2 ≤ g.natDegree) (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    ¬IsReducedRing (FiniteChainRings p k f g) := fun h => by
  have : Nontrivial (AdjoinRoot f) := (GaloisRings.isLocal p hk hf).toNontrivial
  exact root_ne_zero p hg he (h.eq_zero _ (isNilpotent_root p k hg hgp))

/-- Let `p` be a prime, `k ≥ 1`, `f` monic with irreducible reduction modulo `p`, and `g` monic of
degree `e ≥ 2` over `S` with every coefficient below `x^e` divisible by `p`. Then `S[x]/(g)` is not
a field, since `x` is nonzero and nilpotent. -/
theorem not_isField_of_two_le_e {f : (ZMod (p ^ k))[X]}
    (hf : Irreducible (f.map (reduction p hk))) {g : (AdjoinRoot f)[X]} (hg : g.Monic)
    (he : 2 ≤ g.natDegree) (hgp : ∀ i < g.natDegree, (p : AdjoinRoot f) ∣ g.coeff i) :
    ¬Properties.IsField (FiniteChainRings p k f g) := fun h =>
  let := h.toField
  not_isReducedRing_of_two_le_e p hk hf hg he hgp
    (inferInstanceAs (IsReduced (FiniteChainRings p k f g)))

end Catalogue.FiniteChainRings
