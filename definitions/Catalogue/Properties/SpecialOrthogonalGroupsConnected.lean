import Catalogue.Properties.DomainOfCharts
import Catalogue.SpecialOrthogonalGroups
import Catalogue.RotationGroup
import Catalogue.SpecialEuclideanGroups
import Catalogue.RigidMotionGroup

/-! The special orthogonal groups `SO_n`, `SO(3)`, `SE(n)`, and `SE(3)` are connected over every
field of characteristic other than `2`, and more generally over every integral domain in which `2`
is invertible: their coordinate rings are integral domains.

For a sign vector `d ∈ {±1}ⁿ` let `D_d ≔ diag(d)`, and let `U` be the universal point of `SO_n`
over its coordinate ring `A`. The elements `f_d ≔ det(1 + U D_d)` give charts of `SO_n`:

* `sum_det_one_add_mul_signMatrix`: `∑_d det(1 + M D_d) = 2ⁿ` for every square matrix `M`, since
  `det(1 + M D_d)` is affine in each sign. For `U D_d` orthogonal of determinant `-1`, that is,
  for `d` with an odd number of entries `-1`, `det(1 + U D_d) = 0` (`det_one_add_eq_zero`), so the
  `f_d` with `d` even generate the unit ideal.
* On the chart `D(f_d)` the Cayley transform `C ≔ (1 - U D_d)(1 + U D_d)⁻¹` is skew-symmetric, and
  `U = cayley(C) D_d`. With `B` the localization of the polynomial ring in the entries of a matrix
  `Y` at `det(1 + Y - Yᵀ)`, an integral domain, the point `cayley(Y - Yᵀ) D_d` of `SO_n` over `B`
  and the homomorphism `B → A_{f_d}`, `Y ↦ C / 2`, show that every element of `A` vanishing on the
  chart is killed by a power of `f_d`.
* Two even sign vectors that differ in two places `i`, `j` give overlapping charts: both `f_d` and
  `f_{d'}` are nonzero at the point `Q D_d`, `Q` the quarter turn in the plane of `i` and `j`. These
  moves connect every even sign vector to `(1, …, 1)`, so `A` is an integral domain
  (`isDomain_specialOrthogonal`). -/

namespace Catalogue.Properties.SpecialOrthogonalGroupsConnected

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix MvPolynomial
open Catalogue.Properties.DomainOfCharts

universe u

/-! ### Sign matrices -/

section Signs

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The sign `1` of `true` and `-1` of `false`. -/
def sgn (S : Type*) [Ring S] (b : Bool) : S := if b then 1 else -1

/-- The diagonal matrix `D_d` of the signs of `d`. -/
def signMatrix (d : Fin n → Bool) : Matrix (Fin n) (Fin n) S :=
  Matrix.diagonal fun k => sgn S (d k)

/-- The number of entries `false` of `d`, the number of signs `-1` of `D_d`. -/
def falseCount (d : Fin n → Bool) : ℕ := (Finset.univ.filter fun k => d k = false).card

theorem sgn_mul_self (b : Bool) : sgn S b * sgn S b = 1 := by
  cases b <;> simp [sgn]

theorem signMatrix_mul_self (d : Fin n → Bool) :
    (signMatrix d : Matrix (Fin n) (Fin n) S) * signMatrix d = 1 := by
  rw [signMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  exact sgn_mul_self _

theorem transpose_signMatrix (d : Fin n → Bool) :
    (signMatrix d : Matrix (Fin n) (Fin n) S)ᵀ = signMatrix d :=
  diagonal_transpose _

theorem det_signMatrix (d : Fin n → Bool) :
    (signMatrix d : Matrix (Fin n) (Fin n) S).det = (-1) ^ falseCount d := by
  rw [signMatrix, det_diagonal, falseCount]
  simp only [sgn]
  rw [Finset.prod_ite]
  simp

theorem det_signMatrix_of_even {d : Fin n → Bool} (hd : Even (falseCount d)) :
    (signMatrix d : Matrix (Fin n) (Fin n) S).det = 1 := by
  rw [det_signMatrix, hd.neg_one_pow]

theorem det_signMatrix_of_odd {d : Fin n → Bool} (hd : ¬ Even (falseCount d)) :
    (signMatrix d : Matrix (Fin n) (Fin n) S).det = -1 := by
  rw [det_signMatrix, (Nat.not_even_iff_odd.mp hd).neg_one_pow]

theorem map_signMatrix {T : Type*} [CommRing T] (φ : S →+* T) (d : Fin n → Bool) :
    φ.mapMatrix (signMatrix d) = signMatrix d := by
  rw [signMatrix, signMatrix, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
  congr 1
  funext k
  cases d k <;> simp [sgn]

/-- Let `M` be a square matrix of size `n` over a commutative ring. Then the determinants of
`1 + M D_d` over all sign vectors `d ∈ {±1}ⁿ` add up to `2ⁿ`. -/
theorem sum_det_one_add_mul_signMatrix (M : Matrix (Fin n) (Fin n) S) :
    ∑ d : Fin n → Bool, (1 + M * signMatrix d).det = 2 ^ n := by
  have key : ∀ σ : Equiv.Perm (Fin n), ∑ d : Fin n → Bool,
      ∏ i, (1 + M * signMatrix d : Matrix (Fin n) (Fin n) S) (σ i) i =
      2 ^ n * ∏ i, (1 : Matrix (Fin n) (Fin n) S) (σ i) i := by
    intro σ
    simp only [Matrix.add_apply, signMatrix, mul_diagonal]
    rw [← Fintype.prod_sum
      (fun i b => (1 : Matrix (Fin n) (Fin n) S) (σ i) i + M (σ i) i * sgn S b)]
    simp only [Fintype.sum_bool, sgn, ite_true, Bool.false_eq_true, ite_false]
    rw [← Fin.prod_const n (2 : S), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  calc ∑ d : Fin n → Bool, (1 + M * signMatrix d).det
      = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∑ d : Fin n → Bool,
          ∏ i, (1 + M * signMatrix d : Matrix (Fin n) (Fin n) S) (σ i) i := by
        simp only [det_apply, Finset.smul_sum]
        exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n),
          2 ^ n * (Equiv.Perm.sign σ • ∏ i, (1 : Matrix (Fin n) (Fin n) S) (σ i) i) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [key σ, mul_smul_comm]
    _ = 2 ^ n := by rw [← Finset.mul_sum, ← det_apply, det_one, mul_one]

/-- Let `h` be an orthogonal matrix of determinant `-1` over a commutative ring in which `2` is
invertible. Then `det(1 + h) = 0`. -/
theorem det_one_add_eq_zero (h2 : IsUnit (2 : S)) {h : Matrix (Fin n) (Fin n) S}
    (hO : hᵀ * h = 1) (hdet : h.det = -1) : (1 + h).det = 0 := by
  have e : 1 + h = (1 + h)ᵀ * h := by
    rw [transpose_add, transpose_one, add_mul, Matrix.one_mul, hO, add_comm]
  have := congrArg det e
  rw [det_mul, det_transpose, hdet] at this
  have h0 : 2 * (1 + h).det = 0 := by linear_combination this
  exact h2.mul_right_eq_zero.mp h0

end Signs

/-! ### The Cayley transform -/

section Cayley

variable {S : Type*} [CommRing S] {n : ℕ} {X : Matrix (Fin n) (Fin n) S}

theorem cayley_mul_one_add (h1 : IsUnit (1 + X).det) : cayley X * (1 + X) = 1 - X := by
  rw [cayley, Matrix.mul_assoc, nonsing_inv_mul _ h1, Matrix.mul_one]

theorem one_add_mul_cayley (h1 : IsUnit (1 + X).det) : (1 + X) * cayley X = 1 - X := by
  have hc : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [cayley, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, mul_nonsing_inv _ h1, Matrix.mul_one]

theorem one_add_cayley_mul (h1 : IsUnit (1 + X).det) :
    (1 + cayley X) * (1 + X) = (2 : S) • 1 := by
  rw [add_mul, Matrix.one_mul, cayley_mul_one_add h1, add_add_sub_cancel, two_smul]

/-- Let `1 + X` be invertible over a commutative ring in which `2` is invertible. Then
`1 + cayley(X)` is invertible, since `(1 + cayley(X))(1 + X) = 2`. -/
theorem isUnit_det_one_add_cayley (h2 : IsUnit (2 : S)) (h1 : IsUnit (1 + X).det) :
    IsUnit (1 + cayley X).det := by
  have := congrArg det (one_add_cayley_mul h1)
  rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  exact isUnit_of_mul_isUnit_left (this ▸ h2.pow n)

/-- Let `h` be an orthogonal matrix with `1 + h` invertible. Then its Cayley transform is
skew-symmetric. -/
theorem transpose_cayley {h : Matrix (Fin n) (Fin n) S} (hO : hᵀ * h = 1)
    (h1 : IsUnit (1 + h).det) : (cayley h)ᵀ = -cayley h := by
  have e2 : (cayley h)ᵀ * (1 + hᵀ) = 1 - hᵀ := by
    have := congrArg transpose (one_add_mul_cayley h1)
    rwa [transpose_mul, transpose_add, transpose_one, transpose_sub, transpose_one] at this
  have e3 : (cayley h)ᵀ * (1 + h) = -(cayley h * (1 + h)) := by
    have := congrArg (· * h) e2
    simp only [Matrix.mul_assoc, add_mul, Matrix.one_mul, hO, sub_mul] at this
    rw [cayley_mul_one_add h1, neg_sub, show (1 : Matrix (Fin n) (Fin n) S) + h = h + 1 from
      add_comm _ _, this]
  calc (cayley h)ᵀ = (cayley h)ᵀ * (1 + h) * (1 + h)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ h1, Matrix.mul_one]
    _ = -cayley h := by
        rw [e3, Matrix.neg_mul, Matrix.mul_assoc, mul_nonsing_inv _ h1, Matrix.mul_one]

/-- Let `1 + Z` be invertible over a commutative ring in which `2` is invertible. Then the Cayley
transform of the Cayley transform of `Z` is `Z`. -/
theorem cayley_cayley (h2 : IsUnit (2 : S)) {Z : Matrix (Fin n) (Fin n) S}
    (h1 : IsUnit (1 + Z).det) : cayley (cayley Z) = Z := by
  have hC := isUnit_det_one_add_cayley h2 h1
  have e1 : (1 - cayley Z) * (1 + Z) = Z * (1 + cayley Z) * (1 + Z) := by
    rw [sub_mul, Matrix.one_mul, cayley_mul_one_add h1, Matrix.mul_assoc, add_mul, Matrix.one_mul,
      cayley_mul_one_add h1]
    noncomm_ring
  have e : 1 - cayley Z = Z * (1 + cayley Z) := by
    calc 1 - cayley Z = (1 - cayley Z) * (1 + Z) * (1 + Z)⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ h1, Matrix.mul_one]
      _ = Z * (1 + cayley Z) := by
          rw [e1, Matrix.mul_assoc, mul_nonsing_inv _ h1, Matrix.mul_one]
  change (1 - cayley Z) * (1 + cayley Z)⁻¹ = Z
  rw [e, Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.mul_one]

/-- Ring homomorphisms commute with the Cayley transform of a matrix `X` with `1 + X`
invertible. -/
theorem map_cayley {T : Type*} [CommRing T] (φ : S →+* T) (h1 : IsUnit (1 + X).det) :
    φ.mapMatrix (cayley X) = cayley (φ.mapMatrix X) := by
  have hinv : (φ.mapMatrix (1 + X))⁻¹ = φ.mapMatrix (1 + X)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← map_mul, nonsing_inv_mul _ h1, map_one]
  rw [cayley, cayley, map_mul, ← hinv, map_sub, map_add, map_one]

end Cayley

/-! ### Orthogonal matrices with `1 + h` invertible -/

section Overlap

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Let `h` be an orthogonal matrix over an integral domain with `h + hᵀ = diag(c)` and
`2 + c_k ≠ 0` for every `k`. Then `det(1 + h) ≠ 0`, since `(1 + h)(1 + h)ᵀ = diag(2 + c)`. -/
theorem det_one_add_ne_zero {h : Matrix (Fin n) (Fin n) R} (hO : hᵀ * h = 1) (c : Fin n → R)
    (hc : h + hᵀ = diagonal c) (hne : ∀ k, 2 + c k ≠ 0) : (1 + h).det ≠ 0 := by
  have hO' : h * hᵀ = 1 := mul_eq_one_comm.mp hO
  have e : (1 + h) * (1 + h)ᵀ = diagonal fun k => 2 + c k := by
    calc (1 + h) * (1 + h)ᵀ = (1 + 1) + (h + hᵀ) := by
          rw [transpose_add, transpose_one, add_mul, mul_add, mul_add, Matrix.one_mul,
            Matrix.mul_one, Matrix.one_mul, hO']
          abel
      _ = diagonal fun k => 2 + c k := by
          rw [hc, ← diagonal_one, diagonal_add, diagonal_add]
          congr 1
          funext k
          change 1 + 1 + c k = 2 + c k
          ring
  intro h0
  have := congrArg det e
  rw [det_mul, h0, zero_mul, det_diagonal] at this
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => hne k) this.symm

end Overlap

section Swap

variable {R : Type*} [CommRing R] {n : ℕ}

theorem permMatrix_swap_apply (i j a b : Fin n) :
    ((Equiv.swap i j).permMatrix R : Matrix (Fin n) (Fin n) R) a b =
      if Equiv.swap i j a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Let `i ≠ j`, let `P` be the permutation matrix of the transposition of `i` and `j`, and let
`t` be a vector with `t_i + t_j = 0` and `t_k = 1` for `k ≠ i, j`. Then `h ≔ P diag(t)` satisfies
`h + hᵀ = diag(c)` with `c_k = 2` for `k ≠ i, j` and `c_i = c_j = 0`. -/
theorem swap_mul_diagonal_add_transpose {i j : Fin n} (hij : i ≠ j) (t : Fin n → R)
    (ht : t i + t j = 0) (ht1 : ∀ k, k ≠ i → k ≠ j → t k = 1) :
    (Equiv.swap i j).permMatrix R * diagonal t + ((Equiv.swap i j).permMatrix R * diagonal t)ᵀ =
      diagonal fun k => if k = i ∨ k = j then 0 else 2 := by
  ext a b
  simp only [Matrix.add_apply, transpose_apply, mul_diagonal, permMatrix_swap_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = i ∨ a = j
    · have hs : Equiv.swap i j a ≠ a := by
        rcases ha with rfl | rfl
        · rw [Equiv.swap_apply_left]; exact Ne.symm hij
        · rw [Equiv.swap_apply_right]; exact hij
      simp [hs, ha]
    · simp only [not_or] at ha
      rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, ht1 a ha.1 ha.2]
      simp [ha.1, ha.2]
      norm_num
  · rw [diagonal_apply_ne _ hab]
    by_cases hs : Equiv.swap i j a = b
    · have hs' : Equiv.swap i j b = a := by rw [← hs, Equiv.swap_apply_self]
      simp only [hs, hs', ite_true, one_mul]
      have ha : a = i ∨ a = j := by
        by_contra hc
        simp only [not_or] at hc
        exact hab ((Equiv.swap_apply_of_ne_of_ne hc.1 hc.2).symm.trans hs)
      rcases ha with rfl | rfl
      · rw [Equiv.swap_apply_left] at hs
        subst hs
        rw [add_comm]; exact ht
      · rw [Equiv.swap_apply_right] at hs
        subst hs
        exact ht
    · have hs' : Equiv.swap i j b ≠ a := fun h => hs (by rw [← h, Equiv.swap_apply_self])
      simp [hs, hs']

end Swap

/-! ### Charts of the special orthogonal group -/

section Charts

variable (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)

/-- The special orthogonal group `SO_n` over `R`. -/
noncomputable abbrev SOn : MatrixAlgGroup.{u, u} R n :=
  MatrixAlgGroup.specialFormIsometry.{u, u} (1 : Matrix (Fin n) (Fin n) R)

omit [IsDomain R] in
theorem mem_points_SOn {S : Type u} [CommRing S] [Algebra R S] (g : GL (Fin n) S) :
    g ∈ (SOn R n).points S ↔ g.valᵀ * g.val = 1 ∧ g.val.det = 1 := by
  rw [SOn, mem_points_specialFormIsometry_one, Matrix.mem_specialOrthogonalGroup_iff,
    Matrix.mem_orthogonalGroup_iff']

/-- The point of `SO_n` given by an orthogonal matrix of determinant `1`. -/
noncomputable def pointOf {S : Type u} [CommRing S] [Algebra R S] (M : Matrix (Fin n) (Fin n) S)
    (hO : Mᵀ * M = 1) (hdet : M.det = 1) : (SOn R n).points S :=
  ⟨Matrix.nonsingInvUnit M (by rw [hdet]; exact isUnit_one), (mem_points_SOn R n _).mpr ⟨hO, hdet⟩⟩

omit [IsDomain R] in
theorem universal_spec :
    (universalMatrix (SOn R n))ᵀ * universalMatrix (SOn R n) = 1 ∧
      (universalMatrix (SOn R n)).det = 1 :=
  (mem_points_SOn R n _).mp (universalPoint (SOn R n)).property

omit [IsDomain R] in
theorem mul_signMatrix_orthogonal {S : Type*} [CommRing S] {M : Matrix (Fin n) (Fin n) S}
    (hM : Mᵀ * M = 1) (d : Fin n → Bool) :
    (M * signMatrix d)ᵀ * (M * signMatrix d) = 1 := by
  rw [transpose_mul, transpose_signMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM,
    Matrix.one_mul, signMatrix_mul_self]

omit [IsDomain R] in
theorem isUnit_two_of (h2 : IsUnit (2 : R)) (A : Type*) [CommRing A] [Algebra R A] :
    IsUnit (2 : A) := by
  have := h2.map (algebraMap R A)
  rwa [map_ofNat] at this

/-- The sign vectors with an even number of entries `false`. -/
abbrev EvenSign := {d : Fin n → Bool // Even (falseCount d)}

/-- The sign vector `(1, …, 1)`. -/
def allTrue : EvenSign n := ⟨fun _ => true, by simp [falseCount]⟩

/-- The element `f_d ≔ det(1 + U D_d)` of the coordinate ring of `SO_n`, for the universal point
`U`. -/
noncomputable def chartFun (d : Fin n → Bool) : (SOn R n).coordinateRing :=
  (1 + universalMatrix (SOn R n) * signMatrix d).det

omit [IsDomain R] in
theorem evalPoint_chartFun {S : Type u} [CommRing S] [Algebra R S] (g : (SOn R n).points S)
    (d : Fin n → Bool) :
    (SOn R n).evalPoint g (chartFun R n d) =
      (1 + (g : GL (Fin n) S).val * signMatrix d).det := by
  change ((SOn R n).evalPoint g).toRingHom (chartFun R n d) = _
  rw [chartFun, RingHom.map_det, map_add, map_one, map_mul, evalPoint_universalMatrix,
    map_signMatrix]

omit [IsDomain R] in
/-- Let `2` be invertible in `R` and let `d` have an odd number of entries `false`. Then
`f_d = 0`, since `U D_d` is orthogonal of determinant `-1`. -/
theorem chartFun_odd (h2 : IsUnit (2 : R)) {d : Fin n → Bool} (hd : ¬ Even (falseCount d)) :
    chartFun R n d = 0 := by
  obtain ⟨hO, hdet⟩ := universal_spec R n
  refine det_one_add_eq_zero (isUnit_two_of R h2 _) (mul_signMatrix_orthogonal n hO d) ?_
  rw [det_mul, hdet, det_signMatrix_of_odd hd, one_mul]

omit [IsDomain R] in
/-- Let `2` be invertible in `R`. Then the elements `f_d` for the even sign vectors `d` generate
the unit ideal of the coordinate ring of `SO_n`: they add up to `2ⁿ`. -/
theorem span_chartFun (h2 : IsUnit (2 : R)) :
    Ideal.span (Set.range fun d : EvenSign n => chartFun R n d.1) = ⊤ := by
  have hsum : ∑ d : EvenSign n, chartFun R n d.1 = 2 ^ n := by
    have hall := sum_det_one_add_mul_signMatrix (universalMatrix (SOn R n))
    change ∑ d : Fin n → Bool, chartFun R n d = 2 ^ n at hall
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => Even (falseCount d)),
      Finset.sum_eq_zero (fun d hd => chartFun_odd R n h2 (Finset.mem_filter.mp hd).2),
      add_zero] at hall
    rw [← hall]
    exact (Finset.sum_subtype _ (fun d => by simp) (fun d => chartFun R n d)).symm
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (hsum ▸ (isUnit_two_of R h2 _).pow n)
  exact Ideal.sum_mem _ fun d _ => Ideal.subset_span ⟨d, rfl⟩

/-! #### The Cayley chart -/

/-- The polynomial ring over `R` in the entries of an `n × n` matrix. -/
abbrev ChartPoly := MvPolynomial (Fin n × Fin n) R

/-- The skew-symmetric matrix `Y - Yᵀ` for the matrix `Y` of the variables. -/
noncomputable def genSkew : Matrix (Fin n) (Fin n) (ChartPoly R n) :=
  Matrix.of (fun i j => X (i, j)) - (Matrix.of fun i j => X (i, j))ᵀ

/-- The polynomial `det(1 + Y - Yᵀ)`. -/
noncomputable def chartDen : ChartPoly R n := (1 + genSkew R n).det

theorem chartDen_ne_zero : chartDen R n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => (0 : R)) h
  rw [chartDen, RingHom.map_det, map_zero] at this
  have hm : (MvPolynomial.eval fun _ => (0 : R)).mapMatrix (1 + genSkew R n) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [genSkew, Matrix.one_apply, hij]
  rw [hm, det_one] at this
  exact one_ne_zero this

/-- The localization of the polynomial ring at `det(1 + Y - Yᵀ)`, an integral domain. -/
abbrev ChartRing := Localization.Away (chartDen R n)

instance : IsDomain (ChartRing R n) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartDen_ne_zero R n))

/-- The skew-symmetric matrix `Y - Yᵀ` over the localization. -/
noncomputable def chartSkew : Matrix (Fin n) (Fin n) (ChartRing R n) :=
  (algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (genSkew R n)

omit [IsDomain R] in
theorem transpose_chartSkew : (chartSkew R n)ᵀ = -chartSkew R n := by
  have : (genSkew R n)ᵀ = -genSkew R n := by
    rw [genSkew, transpose_sub, transpose_transpose, neg_sub]
  rw [chartSkew, RingHom.mapMatrix_apply, ← transpose_map, this, Matrix.map_neg _ (map_neg _)]

omit [IsDomain R] in
theorem isUnit_det_one_add_chartSkew : IsUnit (1 + chartSkew R n).det := by
  have : 1 + chartSkew R n = (algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix
      (1 + genSkew R n) := by
    rw [map_add, map_one]
    rfl
  rw [this, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (chartDen R n)

omit [IsDomain R] in
theorem cayley_chartSkew_spec :
    (cayley (chartSkew R n))ᵀ * cayley (chartSkew R n) = 1 ∧
      (cayley (chartSkew R n)).det = 1 := by
  have hskew : (1 : Matrix (Fin n) (Fin n) (ChartRing R n)).IsSkewAdjoint (chartSkew R n) := by
    change (chartSkew R n)ᵀ * 1 = 1 * -(chartSkew R n)
    rw [Matrix.mul_one, Matrix.one_mul, transpose_chartSkew]
  have h1 := isUnit_det_one_add_chartSkew R n
  refine ⟨?_, det_cayley 1 _ (by rw [det_one]; exact isUnit_one) hskew h1⟩
  have := cayley_transpose_mul_mul 1 _ hskew h1
  rwa [Matrix.mul_one] at this

/-- The point `cayley(Y - Yᵀ) D_d` of `SO_n` over the localization, for an even sign vector
`d`. -/
noncomputable def chartPoint (d : EvenSign n) : (SOn R n).points (ChartRing R n) :=
  pointOf R n (cayley (chartSkew R n) * signMatrix d.1)
    (mul_signMatrix_orthogonal n (cayley_chartSkew_spec R n).1 d.1)
    (by rw [det_mul, (cayley_chartSkew_spec R n).2, det_signMatrix_of_even d.2, one_mul])

omit [IsDomain R] in
/-- Let `2` be invertible in `R` and let `d` be an even sign vector. Then every element of the
coordinate ring of `SO_n` that vanishes at the point `cayley(Y - Yᵀ) D_d` is killed by a power of
`f_d`: the homomorphism `Y ↦ C / 2` to the localization at `f_d`, where
`C ≔ cayley(U D_d)` is skew-symmetric, sends this point to `cayley(C) D_d = U`. -/
theorem chart_ker (h2 : IsUnit (2 : R)) (d : EvenSign n) (a : (SOn R n).coordinateRing)
    (ha : (SOn R n).evalPoint (chartPoint R n d) a = 0) :
    ∃ N : ℕ, chartFun R n d.1 ^ N * a = 0 := by
  set f := chartFun R n d.1
  set L := Localization.Away f
  obtain ⟨hO, -⟩ := universal_spec R n
  set φ := algebraMap (SOn R n).coordinateRing L
  set UL := φ.mapMatrix (universalMatrix (SOn R n))
  have h2L : IsUnit (2 : L) := isUnit_two_of R h2 L
  have hUL : ULᵀ * UL = 1 := by
    have := congrArg φ.mapMatrix hO
    rwa [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map] at this
  set h := UL * signMatrix d.1
  have hhO : hᵀ * h = 1 := mul_signMatrix_orthogonal n hUL d.1
  have hh1 : IsUnit (1 + h).det := by
    have : 1 + h = φ.mapMatrix (1 + universalMatrix (SOn R n) * signMatrix d.1) := by
      rw [map_add, map_one, map_mul, map_signMatrix]
    rw [this, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit f
  set C := cayley h
  have hC : Cᵀ = -C := transpose_cayley hhO hh1
  obtain ⟨c, hc⟩ : ∃ c : R, c * 2 = 1 := ⟨↑h2.unit⁻¹, h2.val_inv_mul⟩
  have hcL : algebraMap R L c * 2 = 1 := by
    rw [← map_ofNat (algebraMap R L) 2, ← map_mul, hc, map_one]
  let ψ0 : ChartPoly R n →ₐ[R] L := aeval fun ij => algebraMap R L c * C ij.1 ij.2
  have hψ0 : ψ0.toRingHom.mapMatrix (genSkew R n) = C := by
    ext i j
    have hji : C j i = -C i j := by
      have := congrFun (congrFun hC i) j
      simpa [transpose_apply] using this
    simp only [genSkew, RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, transpose_apply, of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ψ0, aeval_X, hji]
    linear_combination (C i j) * hcL
  have hunit : IsUnit (ψ0 (chartDen R n)) := by
    change IsUnit (ψ0.toRingHom (1 + genSkew R n).det)
    rw [RingHom.map_det, map_add, map_one, hψ0]
    exact isUnit_det_one_add_cayley h2L hh1
  let ψ : ChartRing R n →ₐ[R] L := IsLocalization.Away.liftAlgHom (chartDen R n) hunit
  have hψ : ψ.toRingHom.mapMatrix (chartSkew R n) = C := by
    rw [← hψ0]
    ext i j
    simp only [chartSkew, RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ψ, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  refine exists_pow_mul_eq_zero_of_localRetraction (SOn R n) f (chartPoint R n d) ψ ?_ a ha
  change ψ.toRingHom.mapMatrix (cayley (chartSkew R n) * signMatrix d.1) = UL
  rw [map_mul, map_signMatrix, map_cayley _ (isUnit_det_one_add_chartSkew R n), hψ,
    cayley_cayley h2L hh1, Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one]

/-! #### Overlapping charts -/

/-- Let `2` be invertible in `R`, let `d` be an even sign vector with `d_i = d_j = -1` for
`i ≠ j`, and let `d'` be `d` with these two signs changed to `1`. Then `f_d^N f_{d'} ≠ 0` for every
`N`: at the point `Q D_d` of `SO_n`, with `Q` the quarter turn in the plane of `i` and `j`, the
values are `det(1 + Q)` and `det(1 + Q D_d D_{d'})`, both nonzero. -/
theorem chartFun_pow_mul_ne_zero (h2 : IsUnit (2 : R)) {d : Fin n → Bool}
    (hd : Even (falseCount d)) {i j : Fin n} (hij : i ≠ j) (hdi : d i = false)
    (hdj : d j = false) (N : ℕ) :
    chartFun R n d ^ N * chartFun R n (Function.update (Function.update d i true) j true) ≠ 0 := by
  set d' := Function.update (Function.update d i true) j true
  have h20 : (2 : R) ≠ 0 := h2.ne_zero
  set Q : Matrix (Fin n) (Fin n) R := quarterTurn i j
  have hQO : Qᵀ * Q = 1 := transpose_quarterTurn_mul i j
  set g : (SOn R n).points R := pointOf R n (Q * signMatrix d) (mul_signMatrix_orthogonal n hQO d)
    (by rw [det_mul, det_quarterTurn hij, det_signMatrix_of_even hd, one_mul])
  have hgv : (g : GL (Fin n) R).val = Q * signMatrix d := rfl
  set t : Fin n → R := fun k => if k = j then -1 else 1
  have hQ : Q = (Equiv.swap i j).permMatrix R * diagonal t := rfl
  have hne : ∀ k, 2 + (if k = i ∨ k = j then (0 : R) else 2) ≠ 0 := by
    intro k
    split_ifs
    · rwa [add_zero]
    · rw [← two_mul]
      exact mul_ne_zero h20 h20
  have h1 : (1 + Q).det ≠ 0 := by
    refine det_one_add_ne_zero hQO _ ?_ hne
    rw [hQ]
    refine swap_mul_diagonal_add_transpose hij t ?_ fun k hki hkj => ?_
    · simp [t, hij]
    · simp [t, hkj]
  set t' : Fin n → R := fun k => t k * (sgn R (d k) * sgn R (d' k))
  have hd'i : d' i = true := by simp [d', hij]
  have hd'j : d' j = true := by simp [d']
  have hd'k : ∀ k, k ≠ i → k ≠ j → d' k = d k := fun k hki hkj => by
    simp [d', hki, hkj]
  have h1' : (1 + Q * signMatrix d * signMatrix d').det ≠ 0 := by
    refine det_one_add_ne_zero (mul_signMatrix_orthogonal n (mul_signMatrix_orthogonal n hQO d) d')
      _ ?_ hne
    have e : Q * signMatrix d * signMatrix d' = (Equiv.swap i j).permMatrix R * diagonal t' := by
      rw [hQ, signMatrix, signMatrix, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
    rw [e]
    refine swap_mul_diagonal_add_transpose hij t' ?_ fun k hki hkj => ?_
    · simp [t', t, hij, hdi, hdj, hd'i, hd'j, sgn]
    · simp only [t', t, hkj, ite_false, one_mul, hd'k k hki hkj]
      exact sgn_mul_self _
  intro h0
  have := congrArg ((SOn R n).evalPoint g) h0
  rw [map_mul, map_pow, map_zero, evalPoint_chartFun, evalPoint_chartFun, hgv, Matrix.mul_assoc,
    signMatrix_mul_self, Matrix.mul_one] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (pow_eq_zero_iff'.mp h).1
  · exact h1' h

/-- Let `2` be invertible in `R`, and let `K` be a set of even sign vectors that contains
`(1, …, 1)` and contains `l` whenever it contains `k` with `f_l^N f_k ≠ 0` for every `N`. Then `K`
contains every even sign vector: changing two signs `-1` to `1` at a time leads from any even sign
vector to `(1, …, 1)`. -/
theorem chart_connected (h2 : IsUnit (2 : R)) (K : Set (EvenSign n)) (hk0 : allTrue n ∈ K)
    (hcl : ∀ k l : EvenSign n, (∀ N : ℕ, chartFun R n l.1 ^ N * chartFun R n k.1 ≠ 0) →
      k ∈ K → l ∈ K) : ∀ l, l ∈ K := by
  suffices h : ∀ m, ∀ d : EvenSign n, falseCount d.1 = m → d ∈ K from fun d => h _ d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have hd : d = allTrue n := by
      refine Subtype.ext (funext fun k => ?_)
      rw [falseCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
      change d.1 k = true
      simpa using hm (Finset.mem_univ k)
    exact hd ▸ hk0
  · have hcard : 0 < (Finset.univ.filter fun k => d.1 k = false).card := by
      change 0 < falseCount d.1
      rw [hm]
      exact hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    have hm2 : 2 ≤ m := by
      obtain ⟨r, hr⟩ := (hm ▸ d.2 : Even m)
      omega
    have hcard' : 0 < ((Finset.univ.filter fun k => d.1 k = false).erase i).card := by
      rw [Finset.card_erase_of_mem hi, ← falseCount, hm]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard'
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hdi : d.1 i = false := (Finset.mem_filter.mp hi).2
    have hdj : d.1 j = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    set d' := Function.update (Function.update d.1 i true) j true
    have hfilter : (Finset.univ.filter fun k => d' k = false) =
        ((Finset.univ.filter fun k => d.1 k = false).erase i).erase j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, d',
        Function.update_apply]
      by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki]
    have hcount : falseCount d' = m - 2 := by
      rw [falseCount, hfilter, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
        ← falseCount, hm]
      omega
    have heven : Even (falseCount d') := by
      rw [hcount]
      exact (Nat.even_sub hm2).mpr (iff_of_true (hm ▸ d.2) even_two)
    have hd'K := ih (m - 2) (by omega) ⟨d', heven⟩ hcount
    exact hcl ⟨d', heven⟩ d (chartFun_pow_mul_ne_zero R n h2 d.2 (Ne.symm hji) hdi hdj) hd'K

/-- Let `R` be an integral domain in which `2` is invertible. Then the coordinate ring of the
special orthogonal group `SO_n` over `R` is an integral domain. -/
theorem isDomain_specialOrthogonal (h2 : IsUnit (2 : R)) : IsDomain (SOn R n).coordinateRing :=
  isDomain_of_charts (fun d : EvenSign n => chartFun R n d.1) (span_chartFun R n h2)
    (fun _ => ChartRing R n) (fun d => ((SOn R n).evalPoint (chartPoint R n d)).toRingHom)
    (fun d a ha => chart_ker R n h2 d a ha) (allTrue n) (chart_connected R n h2)

end Charts

/-! ### Connectedness -/

/-- Let `R` be an integral domain in which `2` is invertible. Then the special orthogonal group
`SO_n` over `R` is connected. -/
theorem isConnectedAlgGroup_specialOrthogonal_of_isUnit (n : ℕ) (R : Type u) [CommRing R]
    [IsDomain R] (h2 : IsUnit (2 : R)) :
    IsConnectedAlgGroup (Catalogue.SpecialOrthogonalGroups.{u, u} n R) :=
  have := isDomain_specialOrthogonal R n h2
  isConnectedAlgGroup_of_isDomain _

/-- Let `F` be a field of characteristic other than `2`. Then the special orthogonal group `SO_n`
over `F` is connected. -/
theorem isConnectedAlgGroup_specialOrthogonal (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsConnectedAlgGroup (Catalogue.SpecialOrthogonalGroups.{u, u} n F) :=
  isConnectedAlgGroup_specialOrthogonal_of_isUnit n F h2.isUnit

/-- Let `F` be a field of characteristic other than `2`. Then the rotation group `SO(3)` over `F`
is connected. -/
theorem isConnectedAlgGroup_rotation (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsConnectedAlgGroup (Catalogue.RotationGroup.{u, u} F) :=
  isConnectedAlgGroup_specialOrthogonal 3 F h2

/-- Let `R` be an integral domain in which `2` is invertible. Then the special Euclidean group
`SE(n)` over `R` is connected: its coordinate ring is a polynomial ring over that of `SO_n`. -/
theorem isConnectedAlgGroup_specialEuclidean_of_isUnit (n : ℕ) (R : Type u) [CommRing R]
    [IsDomain R] (h2 : IsUnit (2 : R)) :
    IsConnectedAlgGroup (Catalogue.SpecialEuclideanGroups.{u, u} n R) :=
  have := isDomain_specialOrthogonal R n h2
  have := isDomain_affine (SOn R n)
  isConnectedAlgGroup_of_isDomain _

/-- Let `F` be a field of characteristic other than `2`. Then the special Euclidean group `SE(n)`
over `F` is connected. -/
theorem isConnectedAlgGroup_specialEuclidean (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsConnectedAlgGroup (Catalogue.SpecialEuclideanGroups.{u, u} n F) :=
  isConnectedAlgGroup_specialEuclidean_of_isUnit n F h2.isUnit

/-- Let `F` be a field of characteristic other than `2`. Then the rigid motion group `SE(3)` over
`F` is connected. -/
theorem isConnectedAlgGroup_rigidMotion (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsConnectedAlgGroup (Catalogue.RigidMotionGroup.{u, u} F) :=
  isConnectedAlgGroup_specialEuclidean 3 F h2

end Catalogue.Properties.SpecialOrthogonalGroupsConnected
