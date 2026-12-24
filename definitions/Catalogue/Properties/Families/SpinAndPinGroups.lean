import Catalogue.PinGroups
import Catalogue.Properties.Support.LieGroups
import OpenTanuki.AlgebraicGroups.SpinLie

/-! Lemmas shared by the properties of the spin groups `Spin(p, q)` (O000865) and the pin groups
`Pin(p, q)` (O000866), stated for the Clifford algebra `Cl(ε)` of a diagonal form
`Q(v) = ∑ ε_i v_i²` over a commutative ring `R` with `2` invertible.

* Distinct generators `e_i`, `e_j` anticommute, so `e_i e_j` and `e_j e_k` anticommute for
  distinct `i, j, k` (`gen_mul_gen_mul_add`), and `e_i e_j ≠ 0` over a nonzero ring
  (`gen_mul_gen_ne_zero`).
* A generator `e_i` with `ε_i² = 1` lies in the Pin group with norm `-ε_i` (`isPin_gen`,
  `pinNorm_gen`), and `e_i e_j` with `ε_i ε_j = 1` is an even element of norm one
  (`isNormOne_gen_mul_gen`, `isEven_gen_mul_gen`), hence a point of the Spin group (`spinPoint`).
* Two points `L_x`, `L_y` of the Pin group with `xy + yx = 0` and `xy ≠ 0` do not commute
  (`pinPoint_mul_ne`); hence the Spin group is not abelian when three generators have the same
  sign (`spinGroup_not_isAbelianAlgGroup`) and the Pin group is not abelian when there are two
  generators (`pinGroup_not_isAbelianAlgGroup`).
* The Pin group is not connected when some generator has `ε_i² = 1`
  (`pinGroup_not_isConnectedAlgGroup`): the determinant `d` of the covering map, a polynomial in
  the coordinates with `d² = 1`, gives the idempotent `(1 + d)/2` of the coordinate ring, which is
  `1` at the identity and `0` at the point of the vector `e_i`, whose covering is a reflection.
* The spin group of the signature `(n, 0)` is the framework's spin group of the constant form `1`
  (`spinGroups_eq`). -/

namespace Catalogue.SpinAndPinGroups

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.Clifford
open OpenTanuki.AlgebraicGroups.MatrixAlgGroup Catalogue.Properties MvPolynomial

universe u v

section Algebra

variable {R : Type*} [CommRing R] {m : ℕ} {ε : Fin m → R}

/-- Let `i ≠ j` be indices of the generators of `Cl(ε)`. Then `e_j e_i = -(e_i e_j)`. -/
theorem gen_mul_gen_swap {i j : Fin m} (hij : i ≠ j) :
    (gen j * gen i : StructAlg R (Blade.tensor ε)) = -(gen i * gen j) :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact gen_mul_gen_add_gen_mul hij)

/-- Let `i, j, k` be distinct indices of the generators of `Cl(ε)`. Then the products `e_i e_j`
and `e_j e_k` anticommute: `(e_i e_j)(e_j e_k) + (e_j e_k)(e_i e_j) = 0`. -/
theorem gen_mul_gen_mul_add {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (gen i * gen j * (gen j * gen k) + gen j * gen k * (gen i * gen j) :
      StructAlg R (Blade.tensor ε)) = 0 := by
  have h1 := gen_mul_gen_swap (ε := ε) hik
  have h2 := gen_mul_gen_swap (ε := ε) hij
  have h3 := gen_mul_gen_swap (ε := ε) hjk
  have : (gen j * gen k * (gen i * gen j) : StructAlg R (Blade.tensor ε)) =
      -(gen i * gen j * (gen j * gen k)) := by
    calc (gen j * gen k * (gen i * gen j) : StructAlg R (Blade.tensor ε))
        = gen j * (gen k * gen i) * gen j := by simp only [mul_assoc]
      _ = -(gen j * gen i * (gen k * gen j)) := by rw [h1]; noncomm_ring
      _ = -(gen i * gen j * (gen j * gen k)) := by rw [h2, h3]; noncomm_ring
  rw [this, add_neg_cancel]

/-- Let `i ≠ j` be indices of the generators of `Cl(ε)` over a nonzero ring. Then
`e_i e_j ≠ 0`. -/
theorem gen_mul_gen_ne_zero [Nontrivial R] {i j : Fin m} (hij : i ≠ j) :
    (gen i * gen j : StructAlg R (Blade.tensor ε)) ≠ 0 := by
  intro h
  have := congrFun h (xorIdx (Blade.vector m i) (Blade.vector m j))
  rw [gen_mul_gen] at this
  change ((if j < i then -1 else 1) * (if i = j then ε i else 1)) *
    (StructAlg.basis (xorIdx (Blade.vector m i) (Blade.vector m j)) :
      StructAlg R (Blade.tensor ε)) (xorIdx (Blade.vector m i) (Blade.vector m j)) = 0 at this
  simp only [StructAlg.basis_apply, ↓reduceIte, hij, mul_one] at this
  split_ifs at this
  · exact one_ne_zero (neg_eq_zero.mp this)
  · exact one_ne_zero this

/-- Let `i, j` be indices of the generators of `Cl(ε)`. Then `e_i e_j` is even. -/
theorem isEven_gen_mul_gen (i j : Fin m) :
    IsEven (gen i * gen j : StructAlg R (Blade.tensor ε)) := by
  intro a ha
  rw [gen_mul_gen]
  change _ * (StructAlg.basis (xorIdx (Blade.vector m i) (Blade.vector m j)) :
    StructAlg R (Blade.tensor ε)) a = 0
  have hne : xorIdx (Blade.vector m i) (Blade.vector m j) ≠ a := by
    intro h
    have hg := grade_xor_cast (m := m) (Blade.vector m i : ℕ) (Blade.vector m j : ℕ)
    rw [grade_vector, grade_vector] at hg
    have hodd := (ZMod.natCast_eq_one_iff_odd).mpr ha
    rw [← h, xorIdx_val, hg] at hodd
    exact absurd hodd (by decide)
  rw [StructAlg.basis_apply, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]

variable [Invertible (2 : R)]

/-- Let `e_i` be a generator of `Cl(ε)` with `ε_i² = 1`. Then `e_i` lies in the Pin group. -/
theorem isPin_gen {i : Fin m} (hi : ε i * ε i = 1) :
    IsPin (gen i : StructAlg R (Blade.tensor ε)) := by
  rw [gen_eq_vec]
  refine isPin_vec ?_
  have : quadForm ε (Pi.single i 1) = ε i := by
    simp [quadForm, Pi.single_apply]
  rw [this, hi]

/-- Let `e_i` be a generator of `Cl(ε)`. Then its norm is `N(e_i) = -ε_i`. -/
theorem pinNorm_gen (i : Fin m) : pinNorm (gen i : StructAlg R (Blade.tensor ε)) = -ε i := by
  rw [gen_eq_vec, pinNorm_vec]
  simp [quadForm, Pi.single_apply]

/-- Let `e_i`, `e_j` be generators of `Cl(ε)` with `ε_i² = ε_j² = 1` and `ε_i ε_j = 1`. Then
`e_i e_j` lies in the Clifford group with norm one. -/
theorem isNormOne_gen_mul_gen {i j : Fin m} (hi : ε i * ε i = 1) (hj : ε j * ε j = 1)
    (hij : ε i * ε j = 1) : IsNormOne (gen i * gen j : StructAlg R (Blade.tensor ε)) := by
  have hp := (isPin_gen hi).mul (isPin_gen hj)
  have hn : pinNorm (gen i * gen j : StructAlg R (Blade.tensor ε)) = 1 := by
    rw [(isPin_gen hi).pinNorm_mul (isPin_gen hj), pinNorm_gen, pinNorm_gen, neg_mul_neg, hij]
  exact ⟨by rw [hp.mul_conjugation_self, hn, one_smul], hp.2⟩

/-- Let `x` and `y` be elements of `Cl(ε)` with `xy + yx = 0` and `xy ≠ 0`. Then
`xy ≠ yx`. -/
theorem mul_ne_mul_of_anticomm {x y : StructAlg R (Blade.tensor ε)} (h : x * y + y * x = 0)
    (hne : x * y ≠ 0) : x * y ≠ y * x := by
  intro he
  rw [← he] at h
  apply hne
  have h2 : (2 : R) • (x * y) = 0 := by rw [two_smul, h]
  have := congrArg (fun z => (⅟2 : R) • z) h2
  simpa [smul_smul] using this

end Algebra

section Points

variable {R : Type u} [CommRing R] {m : ℕ} {ε : Fin m → R} [Invertible (2 : R)]
  {hε : ∀ i, IsUnit (ε i)}

/-- The point `L_x` of the Spin group over a commutative `R`-algebra `S` for an even element `x`
of norm one of `Cl(ε)` over `S`, with inverse `L_{x̄}`. -/
noncomputable def spinPoint (hε : ∀ i, IsUnit (ε i)) {S : Type v} [CommRing S] [Algebra R S]
    {x : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (hx : IsNormOne x) (he : IsEven x) :
    (spinGroup.{u, v} ε hε).points S :=
  ⟨⟨leftMatrix x, leftMatrix (conjugation x),
    by rw [← leftMatrix_mul, hx.1, leftMatrix_one],
    by rw [← leftMatrix_mul, hx.conjugation_mul_self, leftMatrix_one]⟩, by
    rw [mem_spinGroup_points, firstColumn_of_eq (g := ⟨leftMatrix x, _, _, _⟩) (y := x) rfl]
    exact ⟨⟨rfl, hx⟩, he⟩⟩

theorem spinPoint_val {S : Type v} [CommRing S] [Algebra R S]
    {x : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (hx : IsNormOne x) (he : IsEven x) :
    (spinPoint hε hx he).val.val = leftMatrix x := rfl

/-- Let `x` and `y` be elements of `Cl(ε)` over `S` with `xy ≠ yx`. Then the matrices `L_x` and
`L_y` of left multiplication do not commute as invertible matrices. -/
theorem units_mul_ne {S : Type*} [CommRing S] {ε' : Fin m → S}
    {g h : GL (Fin (2 ^ m)) S} {x y : StructAlg S (Blade.tensor ε')} (hg : g.val = leftMatrix x)
    (hh : h.val = leftMatrix y) (hne : x * y ≠ y * x) : g * h ≠ h * g := by
  intro he
  apply hne
  apply leftMatrix_injective
  rw [leftMatrix_mul, leftMatrix_mul, ← hg, ← hh, ← Units.val_mul, ← Units.val_mul, he]

/-- Let `ε` be a diagonal form over a nonzero commutative ring `R` with `2` and every `ε_i`
invertible, and let `i, j, k` be distinct indices with `ε_i² = ε_j² = ε_k² = 1`, `ε_i ε_j = 1`,
and `ε_j ε_k = 1`. Then the Spin group of `ε` is not abelian: the points `L_{e_i e_j}` and
`L_{e_j e_k}` do not commute. -/
theorem spinGroup_not_isAbelianAlgGroup [Nontrivial R] {i j k : Fin m} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hi : ε i * ε i = 1) (hj : ε j * ε j = 1) (hk : ε k * ε k = 1)
    (hεij : ε i * ε j = 1) (hεjk : ε j * ε k = 1) :
    ¬ IsAbelianAlgGroup (spinGroup.{u, u} ε hε) := by
  let ε' : Fin m → R := algebraMap R R ∘ ε
  have hε' : ∀ a, ε' a = ε a := fun _ => rfl
  have hx := isNormOne_gen_mul_gen (ε := ε') (i := i) (j := j) hi hj hεij
  have hy := isNormOne_gen_mul_gen (ε := ε') (i := j) (j := k) hj hk hεjk
  refine not_isAbelianAlgGroup_of_mem (spinPoint hε hx (isEven_gen_mul_gen i j)).2
    (spinPoint hε hy (isEven_gen_mul_gen j k)).2 (units_mul_ne rfl rfl ?_)
  refine mul_ne_mul_of_anticomm (gen_mul_gen_mul_add hij hjk hik) ?_
  have : (gen i * gen j * (gen j * gen k) : StructAlg R (Blade.tensor ε')) =
      ε' j • (gen i * gen k) := by
    rw [show (gen i * gen j * (gen j * gen k) : StructAlg R (Blade.tensor ε')) =
      gen i * (gen j * gen j) * gen k by simp only [mul_assoc], gen_mul_self, mul_smul_comm,
      mul_one, smul_mul_assoc]
  rw [this]
  intro h0
  apply gen_mul_gen_ne_zero (ε := ε') hik
  have := congrArg (fun z => ε' j • z) h0
  simp only [smul_smul, smul_zero] at this
  rwa [hε', hj, one_smul] at this

/-- Let `ε` be a diagonal form over a nonzero commutative ring `R` with `2` and every `ε_i`
invertible, and let `i ≠ j` be indices with `ε_i² = ε_j² = 1`. Then the Pin group of `ε` is not
abelian: the points `L_{e_i}` and `L_{e_j}` do not commute. -/
theorem pinGroup_not_isAbelianAlgGroup [Nontrivial R] {i j : Fin m} (hij : i ≠ j)
    (hi : ε i * ε i = 1) (hj : ε j * ε j = 1) :
    ¬ IsAbelianAlgGroup (pinGroup.{u, u} ε hε) := by
  let ε' : Fin m → R := algebraMap R R ∘ ε
  have hpi := isPin_gen (ε := ε') (i := i) hi
  have hpj := isPin_gen (ε := ε') (i := j) hj
  refine not_isAbelianAlgGroup_of_mem (pinPoint hε hpi).2 (pinPoint hε hpj).2
    (units_mul_ne rfl rfl ?_)
  refine mul_ne_mul_of_anticomm (gen_mul_gen_add_gen_mul hij) (gen_mul_gen_ne_zero hij)

/-! ### The Pin group is not connected -/

/-- Let `U` be an isometry of a diagonal form `diag(ε)` with invertible entries over `S`. Then
the inverse determinant coordinate `c` of `U` satisfies `c² = 1`. -/
theorem coordinates_last_mul_self {S : Type*} [CommRing S] {n : ℕ} {d : Fin n → S}
    (hd : ∀ i, IsUnit (d i)) (U : GL (Fin n) S)
    (hU : Matrix.transpose U.val * Matrix.diagonal d * U.val = Matrix.diagonal d) :
    MatrixAlgGroup.coordinates U (Fin.last (n * n)) *
      MatrixAlgGroup.coordinates U (Fin.last (n * n)) = 1 := by
  have hdet := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hΛ : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr hd
  have hsq : U.val.det * U.val.det = 1 := by
    have h' : (U.val.det * U.val.det) * (Matrix.diagonal d).det =
        1 * (Matrix.diagonal d).det := by linear_combination hdet
    exact hΛ.mul_right_cancel h'
  have hU2 : U.det * U.det = 1 := Units.ext (by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact hsq)
  rw [MatrixAlgGroup.coordinates_last, ← Units.val_mul, ← mul_inv, hU2, inv_one, Units.val_one]

/-- Evaluating a polynomial in the coordinates at a point `g` of the Pin group. -/
theorem evalPoint_mk {S : Type u} [CommRing S] [Algebra R S] (g : (pinGroup.{u, u} ε hε).points S)
    (p : MvPolynomial (Fin (2 ^ m * 2 ^ m + 1)) R) :
    (pinGroup.{u, u} ε hε).evalPoint g
      (Ideal.Quotient.mk (pinGroup.{u, u} ε hε).equationsIdeal p) =
        aeval (MatrixAlgGroup.coordinates g.val) p := rfl

/-- The inverse determinant coordinate `c` of the covering map of the Pin group at a point `g`
over `S` satisfies `c² = 1`. -/
theorem covering_last_mul_self {S : Type u} [CommRing S] [Algebra R S]
    (g : (pinGroup.{u, u} ε hε).points S) :
    MatrixAlgGroup.coordinates (pinCovering hε S g).val (Fin.last (m * m)) *
      MatrixAlgGroup.coordinates (pinCovering hε S g).val (Fin.last (m * m)) = 1 :=
  coordinates_last_mul_self (fun i => (hε i).map (algebraMap R S)) _ (pinCovering hε S g).2

/-- Let `ε` be a diagonal form over a nonzero commutative ring `R` with `2` and every `ε_i`
invertible, and let `i` be an index with `ε_i² = 1`. Then the Pin group of `ε` is not connected:
`(1 + d)/2`, for the determinant `d` of the covering map, is an idempotent of the coordinate ring
equal to `1` at the identity and to `0` at the point `L_{e_i}`. -/
theorem pinGroup_not_isConnectedAlgGroup [Nontrivial R] {i : Fin m} (hi : ε i * ε i = 1) :
    ¬ IsConnectedAlgGroup (pinGroup.{u, u} ε hε) := by
  set G := pinGroup.{u, u} ε hε
  let D : MvPolynomial (Fin (2 ^ m * 2 ^ m + 1)) R := pinCoveringPoly ε (Fin.last (m * m))
  let e : G.coordinateRing := Ideal.Quotient.mk G.equationsIdeal (C (⅟2 : R) * (1 + D))
  -- the value of `e` at a point
  have he_eval : ∀ (S : Type u) [CommRing S] [Algebra R S] (g : G.points S),
      G.evalPoint g e = algebraMap R S (⅟2 : R) *
        (1 + MatrixAlgGroup.coordinates (pinCovering hε S g).val (Fin.last (m * m))) := by
    intro S _ _ g
    rw [evalPoint_mk, map_mul, map_add, map_one, aeval_C, aeval_pinCoveringPoly]
  -- `e` is idempotent, computed at the universal point
  have hidem : IsIdempotentElem e := by
    have h1 : e = algebraMap R G.coordinateRing (⅟2 : R) *
        (1 + MatrixAlgGroup.coordinates (pinCovering hε _ (universalPoint G)).val
          (Fin.last (m * m))) := by
      have hmk : ∀ p, Ideal.Quotient.mk G.equationsIdeal p =
          aeval (MatrixAlgGroup.coordinates (universalPoint G).val) p := fun p => by
        rw [show (universalPoint G).val = universalGL G from rfl, coordinates_universalGL,
          aeval_algGroupCoord]
      show Ideal.Quotient.mk G.equationsIdeal (C (⅟2 : R) * (1 + D)) = _
      rw [hmk, map_mul, map_add, map_one, aeval_C, aeval_pinCoveringPoly]
    have hsq := covering_last_mul_self (hε := hε) (universalPoint G)
    have h2 : algebraMap R G.coordinateRing (⅟2 : R) * 2 = 1 := by
      rw [← map_ofNat (algebraMap R G.coordinateRing) 2, ← map_mul, invOf_mul_self, map_one]
    unfold IsIdempotentElem
    rw [h1]
    linear_combination (algebraMap R G.coordinateRing (⅟2 : R) *
      algebraMap R G.coordinateRing (⅟2 : R)) * hsq +
      (algebraMap R G.coordinateRing (⅟2 : R) * (1 + MatrixAlgGroup.coordinates
        (pinCovering hε _ (universalPoint G)).val (Fin.last (m * m)))) * h2
  refine not_isConnectedAlgGroup_of_isIdempotentElem hidem (S := R) (T := R)
    (G.evalPoint (1 : G.points R)).toRingHom
    (G.evalPoint (pinPoint hε (isPin_gen (ε := algebraMap R R ∘ ε) (i := i) hi))).toRingHom
    ?_ ?_
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, he_eval, map_one]
    simp only [OneMemClass.coe_one, MatrixAlgGroup.coordinates_last, map_one, inv_one,
      Units.val_one, Algebra.algebraMap_self, RingHom.id_apply]
    rw [one_add_one_eq_two, invOf_mul_self]
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, he_eval, MatrixAlgGroup.coordinates_last]
    have hv : quadForm (algebraMap R R ∘ ε) (Pi.single i 1) *
        quadForm (algebraMap R R ∘ ε) (Pi.single i 1) = 1 := by
      have : quadForm (algebraMap R R ∘ ε) (Pi.single i 1) = ε i := by
        simp [quadForm, Pi.single_apply]
      rw [this, hi]
    have hdet := det_pinCovering_pinPoint_vec (hε := hε) (S := R) hv
    have hpt : pinPoint hε (isPin_vec hv) =
        pinPoint hε (isPin_gen (ε := algebraMap R R ∘ ε) (i := i) hi) := by
      apply Subtype.ext
      apply Units.ext
      simp only [pinPoint_val]
      rw [gen_eq_vec]
    rw [hpt] at hdet
    have hd : (pinCovering hε R (pinPoint hε (isPin_gen (ε := algebraMap R R ∘ ε) (i := i)
        hi))).val.det = -1 := Units.ext (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_neg, Units.val_one])
    rw [hd, inv_neg, inv_one, Units.val_neg, Units.val_one, add_neg_cancel, mul_zero]

/-! ### The signature of `Cl_{p,q}` -/

/-- Let `i` be an index of the generators of `Cl_{p,q}`. Then `ε_i² = 1`. -/
theorem signature_mul_self (p q : ℕ) (F : Type*) [CommRing F] (i : Fin (p + q)) :
    LieGroups.signature p q F i * LieGroups.signature p q F i = 1 := by
  unfold LieGroups.signature
  split_ifs <;> simp

/-- Let `i, j` be indices of the generators of `Cl_{p,q}` on the same side of `p`. Then
`ε_i ε_j = 1`. -/
theorem signature_mul_eq_one (p q : ℕ) (F : Type*) [CommRing F] {i j : Fin (p + q)}
    (h : ((i : ℕ) < p ∧ (j : ℕ) < p) ∨ (p ≤ (i : ℕ) ∧ p ≤ (j : ℕ))) :
    LieGroups.signature p q F i * LieGroups.signature p q F j = 1 := by
  unfold LieGroups.signature
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp [not_le.mpr hi, not_le.mpr hj]
  · simp [hi, hj]

/-! ### The spin group of a definite signature -/

/-- Let `n` be a natural number and `F` a commutative ring with `2` invertible. Then the spin
group of the signature `(n, 0)` is the spin group of the constant form `1`. -/
theorem spinGroups_eq (n : ℕ) (F : Type u) [CommRing F] [Invertible (2 : F)] :
    SpinGroups.{u, v} n 0 F = spinGroup.{u, v} (1 : Fin n → F) (fun _ => isUnit_one) := by
  have h : LieGroups.signature n 0 F = (1 : Fin n → F) := funext fun i => by
    simp [LieGroups.signature]
  unfold SpinGroups
  generalize LieGroups.isUnit_signature n 0 F = hs
  revert hs
  rw [h]
  intro hs
  rfl

end Points

end Catalogue.SpinAndPinGroups
