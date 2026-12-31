import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform

/-! A degree-one Koszul flattening with the unit. Left multiplication by `x_1` raises the exponent
of `x_1`, and left multiplication by `y_1` sends `x^a y^b z^c` to
`x^a y^{b + e_1} z^c - a_1 x^{a - e_1} y^b z^{c+1}`, so their commutator sends `x^a y^b z^c` to
`-x^a y^b z^{c+1}` in characteristic `p`. Its block on the `(p - 1) p^{2m}` monomials with `c < p - 1`
is `-1`, so `2 p^{2m+1} + (p - 1) p^{2m}` is at most twice the border rank. -/

namespace RestrictedEnvelopingAlgebrasHeisenberg.R004560
open OpenTanuki Catalogue Catalogue.RestrictedEnvelopingAlgebrasHeisenberg Matrix

open OpenTanuki Matrix

variable {F : Type} [Field F] {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The rows of the Koszul flattening used by the certificate: `r` selected rows of the first
block and all rows of the other two. -/
def rowsS (ρ : ι → Fin d) : ι ⊕ (Fin d ⊕ Fin d) → Fin 3 × Fin d :=
  Sum.elim (fun a => (0, ρ a)) (Sum.elim (fun y => (1, y)) (fun y => (2, y)))

/-- The columns: all columns of the pairs `(0, 1)` and `(0, 2)`, and `r` selected columns of the
pair `(1, 2)`. -/
def colsS (σ : ι → Fin d) : Fin d ⊕ (Fin d ⊕ ι) → (Fin 3 × Fin 3) × Fin d :=
  Sum.elim (fun z => ((0, 1), z)) (Sum.elim (fun z => ((0, 2), z)) (fun a => ((1, 2), σ a)))

/-- The scaled inverse of the selected Koszul block. -/
def BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (ρ σ : ι → Fin d) (W : Matrix ι ι F) :
    Matrix (Fin d ⊕ (Fin d ⊕ ι)) (ι ⊕ (Fin d ⊕ Fin d)) F :=
  let N1R := (N 1).submatrix ρ id
  let N2R := (N 2).submatrix ρ id
  let N1S := (N 1).submatrix id σ
  let N2S := (N 2).submatrix id σ
  fun i j => match i, j with
  | .inl u, .inl f => (N2S * W) u f
  | .inl u, .inr (.inl g) => (N2S * W * N1R - 1 : Matrix (Fin d) (Fin d) F) u g
  | .inl u, .inr (.inr h) => (N2S * W * N2R) u h
  | .inr (.inl v), .inl f => (-(N1S * W)) v f
  | .inr (.inl v), .inr (.inl g) => (-(N1S * W * N1R)) v g
  | .inr (.inl v), .inr (.inr h) => (-(N1S * W * N2R) - 1 : Matrix (Fin d) (Fin d) F) v h
  | .inr (.inr w), .inl f => W w f
  | .inr (.inr w), .inr (.inl g) => (W * N1R) w g
  | .inr (.inr w), .inr (.inr h) => (W * N2R) w h

theorem KS_mul_BS (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1) (ρ σ : ι → Fin d)
    (W : Matrix ι ι F) (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix (rowsS ρ) (colsS σ) *
      BS N ρ σ W = 1 := by
  set N1R := (N 1).submatrix ρ id
  set N2R := (N 2).submatrix ρ id
  set N1S := (N 1).submatrix id σ
  set N2S := (N 2).submatrix id σ
  have hC : N1R * N2S - N2R * N1S = (N 1 * N 2 - N 2 * N 1).submatrix ρ σ := by
    ext a b
    simp [N1R, N2R, N1S, N2S, Matrix.mul_apply]
  have h00 : N1R * (N2S * W) + N2R * (-(N1S * W)) = 1 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
      hC, hW]
  have h01 : N1R * (N2S * W * N1R - 1) + N2R * (-(N1S * W * N1R)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N1R - N2R * N1S * W * N1R = N1R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [sub_add_eq_add_sub, ← sub_eq_add_neg, this, sub_self]
  have h02 : N1R * (N2S * W * N2R) + N2R * (-(N1S * W * N2R) - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have : N1R * N2S * W * N2R - N2R * N1S * W * N2R = N2R := by
      rw [← Matrix.sub_mul, ← Matrix.sub_mul, hC, hW, Matrix.one_mul]
    rw [show ∀ a b c : Matrix ι (Fin d) F, a + (-b - c) = (a - b) - c from
      fun a b c => by abel, this, sub_self]
  have h10 : -(N2S * W) + N2S * W = 0 := by abel
  have h11 : -(N2S * W * N1R - 1) + N2S * (W * N1R) = 1 := by rw [Matrix.mul_assoc]; abel
  have h12 : -(N2S * W * N2R) + N2S * (W * N2R) = 0 := by rw [Matrix.mul_assoc]; abel
  have h20 : -(-(N1S * W)) + (-N1S) * W = 0 := by rw [Matrix.neg_mul]; abel
  have h21 : -(-(N1S * W * N1R)) + (-N1S) * (W * N1R) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h22 : -(-(N1S * W * N2R) - 1) + (-N1S) * (W * N2R) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc]; abel
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with a | y | y <;> rcases j with f | g | h <;>
    simp only [Matrix.submatrix_apply, rowsS, colsS, Sum.elim_inl, Sum.elim_inr, BS,
      Tensor.koszulFirst, h0]
  · have := congrFun (congrFun h00 a) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h01 a) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h02 a) h
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2R, N1S, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h10 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N2S] at this ⊢
  · have := congrFun (congrFun h11 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h12 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N2S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h20 y) f
    simp [Matrix.mul_apply, Matrix.one_apply, N1S] at this ⊢
  · have := congrFun (congrFun h21 y) g
    simp [Matrix.mul_apply, Matrix.one_apply, N1R, N1S] at this ⊢
    linear_combination this
  · have := congrFun (congrFun h22 y) h
    simp [Matrix.mul_apply, Matrix.one_apply, N2R, N1S] at this ⊢
    linear_combination this

/-- The degree-one Koszul bound with a unit: if `N 0 = 1` and the commutator `N 1 N 2 - N 2 N 1`
has an invertible `r × r` submatrix, then the tensor `(u, y, z) ↦ N u y z` has border rank at
least `(2 d + r) / 2`. -/
theorem koszul_unit_bound (N : Fin 3 → Matrix (Fin d) (Fin d) F) (h0 : N 0 = 1)
    (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (N 1 * N 2 - N 2 * N 1).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * borderRank (fun u y z => N u y z : Tensor 3 d d F) := by
  let eR : Fin (Fintype.card ι + (d + d)) ≃ ι ⊕ (Fin d ⊕ Fin d) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin ι).symm finSumFinEquiv.symm)
  let eC : Fin (Fintype.card ι + (d + d)) ≃ Fin d ⊕ (Fin d ⊕ ι) :=
    (finCongr (by omega : Fintype.card ι + (d + d) = d + (d + Fintype.card ι))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm))))
  have h := NaturalFlattening.koszulFirst.le_borderRank_of_mul_eq_one
    (fun u y z => N u y z : Tensor 3 d d F) (rowsS ρ ∘ eR) (colsS σ ∘ eC)
    ((BS N ρ σ W).submatrix eC eR) (by
      have hk := KS_mul_BS N h0 ρ σ W hW
      change (Tensor.koszulFirst (fun u y z => N u y z : Tensor 3 d d F)).submatrix
        (rowsS ρ ∘ eR) (colsS σ ∘ eC) * (BS N ρ σ W).submatrix eC eR = 1
      rw [← Matrix.submatrix_submatrix, Matrix.submatrix_mul_equiv, hk, Matrix.submatrix_one_equiv])
  have : (3 - 1 : ℕ) = 2 := rfl
  rw [this] at h
  omega

open Module in
/-- The Koszul bound for a bilinear map `f` on a space with basis `b`: if `f (X 0) y = y` for all
`y`, and the commutator of the matrices of `y ↦ f (X 1) y` and `y ↦ f (X 2) y` has an invertible
`r × r` submatrix, then `f` has border rank at least `(2 d + r) / 2`. -/
theorem koszul_unit_bilinear {A : Type*} [AddCommGroup A] [Module F A] [Module.Finite F A]
    (b : Basis (Fin d) F A) (f : A →ₗ[F] A →ₗ[F] A) (X : Fin 3 → A)
    (h0 : ∀ y, f (X 0) y = y) (ρ σ : ι → Fin d) (W : Matrix ι ι F)
    (hW : (Matrix.of (fun y z => b.repr (f (X 1) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) -
        Matrix.of (fun y z => b.repr (f (X 2) (b y)) z) *
        Matrix.of (fun y z => b.repr (f (X 1) (b y)) z)).submatrix ρ σ * W = 1) :
    2 * d + Fintype.card ι ≤ 2 * bilinearBorderRank f := by
  let N : Fin 3 → Matrix (Fin d) (Fin d) F := fun u => Matrix.of fun y z => b.repr (f (X u) (b y)) z
  have hN0 : N 0 = 1 := by
    ext y z
    simp only [N, Matrix.of_apply, h0, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hb := koszul_unit_bound N hN0 ρ σ W hW
  have hT : (fun u y z => N u y z : Tensor 3 d d F) =
      Tensor.mapFirst (fun u x => b.repr (X u) x) (bilinearTensor b b b f) := by
    funext u y z
    simp only [N, Matrix.of_apply, Tensor.mapFirst, bilinearTensor]
    conv_lhs => rw [← b.sum_repr (X u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hT] at hb
  rw [bilinearBorderRank_eq b b b f]
  exact hb.trans (Nat.mul_le_mul_left 2
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))


/-- Exponent vectors `(a_1, …, a_m, b_1, …, b_m, c)` with entries below `p`. -/
abbrev Ex (m p : ℕ) := Fin (2 * m + 1) → Fin p

theorem posX_inj {m : ℕ} {i i' : Fin m} : posX i = posX i' ↔ i = i' := by
  simp [posX, Fin.ext_iff]

theorem posY_inj {m : ℕ} {i i' : Fin m} : posY i = posY i' ↔ i = i' := by
  simp [posY, Fin.ext_iff]

theorem posX_ne_posY {m : ℕ} (i i' : Fin m) : posX i ≠ posY i' := by
  simp only [posX, posY, ne_eq, Fin.ext_iff]
  omega

theorem posX_ne_posZ {m : ℕ} (i : Fin m) : posX i ≠ posZ m := by
  simp only [posX, posZ, ne_eq, Fin.ext_iff]
  omega

theorem posY_ne_posZ {m : ℕ} (i : Fin m) : posY i ≠ posZ m := by
  simp only [posY, posZ, ne_eq, Fin.ext_iff]
  omega

/-- Every position is that of some `x_i`, some `y_i`, or `z`. -/
theorem pos_cases {m : ℕ} (j : Fin (2 * m + 1)) :
    (∃ i, j = posX i) ∨ (∃ i, j = posY i) ∨ j = posZ m := by
  by_cases h1 : (j : ℕ) < m
  · exact Or.inl ⟨⟨j, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : (j : ℕ) < 2 * m
    · exact Or.inr (Or.inl ⟨⟨j - m, by omega⟩, Fin.ext (by simp [posY]; omega)⟩)
    · exact Or.inr (Or.inr (Fin.ext (by simp [posZ]; omega)))

/-- Two exponent vectors with the same exponents are equal. -/
theorem ex_ext {m p : ℕ} {v w : Ex m p} (hx : ∀ i, (v (posX i) : ℕ) = w (posX i))
    (hy : ∀ i, (v (posY i) : ℕ) = w (posY i)) (hz : (v (posZ m) : ℕ) = w (posZ m)) : v = w := by
  funext j
  rcases pos_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · exact Fin.ext (hx i)
  · exact Fin.ext (hy i)
  · exact Fin.ext hz

/-- The indicator of `i₀`. -/
def dl {m : ℕ} (i₀ i : Fin m) : ℕ := if i = i₀ then 1 else 0

theorem dl_le {m : ℕ} (i₀ i : Fin m) : dl i₀ i ≤ 1 := by
  unfold dl; split_ifs <;> omega

theorem dl_self {m : ℕ} (i₀ : Fin m) : dl i₀ i₀ = 1 := by simp [dl]

theorem dl_ne {m : ℕ} {i₀ i : Fin m} (h : i ≠ i₀) : dl i₀ i = 0 := by simp [dl, h]

/-- The zero exponent vector, the monomial `1`. -/
def e0 {m p : ℕ} (hp : 2 ≤ p) : Ex m p := fun _ => ⟨0, by omega⟩

/-- The exponent vector of `x_{i₀}`. -/
def eX {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) : Ex m p :=
  fun j => if j = posX i₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- The exponent vector of `y_{i₀}`. -/
def eY {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) : Ex m p :=
  fun j => if j = posY i₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem eX_posX {m p : ℕ} (hp : 2 ≤ p) (i₀ i : Fin m) : ((eX hp i₀ (posX i)) : ℕ) = dl i₀ i := by
  unfold eX dl
  by_cases h : i = i₀ <;> simp [h, posX_inj]

theorem eX_posY {m p : ℕ} (hp : 2 ≤ p) (i₀ i : Fin m) : ((eX hp i₀ (posY i)) : ℕ) = 0 := by
  unfold eX
  simp [(posX_ne_posY i₀ i).symm]

theorem eX_posZ {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) : ((eX hp i₀ (posZ m)) : ℕ) = 0 := by
  unfold eX
  simp [(posX_ne_posZ i₀).symm]

theorem eY_posX {m p : ℕ} (hp : 2 ≤ p) (i₀ i : Fin m) : ((eY hp i₀ (posX i)) : ℕ) = 0 := by
  unfold eY
  simp [posX_ne_posY i i₀]

theorem eY_posY {m p : ℕ} (hp : 2 ≤ p) (i₀ i : Fin m) : ((eY hp i₀ (posY i)) : ℕ) = dl i₀ i := by
  unfold eY dl
  by_cases h : i = i₀ <;> simp [h, posY_inj]

theorem eY_posZ {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) : ((eY hp i₀ (posZ m)) : ℕ) = 0 := by
  unfold eY
  simp [(posY_ne_posZ i₀).symm]

theorem e0_apply {m p : ℕ} (hp : 2 ≤ p) (j : Fin (2 * m + 1)) : ((e0 hp j : Fin p) : ℕ) = 0 := rfl

/-- The monomial `1` is a left identity. -/
theorem coeff_e0 {m p : ℕ} (hp : 2 ≤ p) (v w : Ex m p) :
    coeff m p (e0 hp) v w = if v = w then 1 else 0 := by
  unfold coeff
  simp only [e0_apply, zero_add]
  by_cases h : v = w
  · subst h
    rw [ite_eq_left (by simp), ite_eq_left rfl]
    simp
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hc, hz⟩
    apply h
    have hk : ∀ i, (v (posX i) : ℕ) - w (posX i) = 0 := fun i => by
      have := hc i
      omega
    refine ex_ext (fun i => ?_) (fun i => ?_) ?_
    · have := hc i
      have := hk i
      omega
    · have := hc i
      have := hk i
      omega
    · simp only [hk, Finset.sum_const_zero, add_zero] at hz
      exact hz.symm

/-- Left multiplication by `x_{i₀}` raises the exponent of `x_{i₀}`. -/
theorem coeff_eX {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (v t : Ex m p) :
    coeff m p (eX hp i₀) v t = if (∀ i, (t (posX i) : ℕ) = v (posX i) + dl i₀ i) ∧
      (∀ i, (t (posY i) : ℕ) = v (posY i)) ∧ (t (posZ m) : ℕ) = v (posZ m) then 1 else 0 := by
  unfold coeff
  simp only [eX_posX, eX_posY, eX_posZ, zero_add]
  by_cases h : (∀ i, (t (posX i) : ℕ) = v (posX i) + dl i₀ i) ∧
      (∀ i, (t (posY i) : ℕ) = v (posY i)) ∧ (t (posZ m) : ℕ) = v (posZ m)
  · have hk : ∀ i, dl i₀ i + (v (posX i) : ℕ) - t (posX i) = 0 := fun i => by
      have := h.1 i
      omega
    rw [ite_eq_left h, ite_eq_left]
    · simp [hk]
    · refine ⟨fun i => ?_, ?_⟩
      · have := h.1 i
        have := h.2.1 i
        have := hk i
        omega
      · simp only [hk, Finset.sum_const_zero, add_zero]
        exact h.2.2
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hc, hz⟩
    apply h
    have hk : ∀ i, dl i₀ i + (v (posX i) : ℕ) - t (posX i) = 0 := fun i => by
      have := hc i
      omega
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · have := hc i
      have := hk i
      omega
    · have := hc i
      have := hk i
      omega
    · simp only [hk, Finset.sum_const_zero, add_zero] at hz
      exact hz

/-- Left multiplication by `y_{i₀}`: `y_{i₀} x^a y^b z^c = x^a y^{b + e_{i₀}} z^c -
a_{i₀} x^{a - e_{i₀}} y^b z^{c+1}`. -/
theorem coeff_eY {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (t w : Ex m p) :
    coeff m p (eY hp i₀) t w =
      if (∀ i, (w (posX i) : ℕ) = t (posX i)) ∧ (∀ i, (w (posY i) : ℕ) = t (posY i) + dl i₀ i) ∧
        (w (posZ m) : ℕ) = t (posZ m) then 1
      else if (∀ i, (t (posX i) : ℕ) = w (posX i) + dl i₀ i) ∧
        (∀ i, (w (posY i) : ℕ) = t (posY i)) ∧ (w (posZ m) : ℕ) = t (posZ m) + 1 then
        -((t (posX i₀) : ℕ) : ℤ)
      else 0 := by
  unfold coeff
  simp only [eY_posX, eY_posY, eY_posZ, zero_add]
  by_cases hA : (∀ i, (w (posX i) : ℕ) = t (posX i)) ∧
      (∀ i, (w (posY i) : ℕ) = t (posY i) + dl i₀ i) ∧ (w (posZ m) : ℕ) = t (posZ m)
  · have hk : ∀ i, (t (posX i) : ℕ) - w (posX i) = 0 := fun i => by
      have := hA.1 i
      omega
    rw [ite_eq_left hA, ite_eq_left]
    · simp [hk]
    · refine ⟨fun i => ?_, ?_⟩
      · have := hA.1 i
        have := hA.2.1 i
        have := hk i
        omega
      · simp only [hk, Finset.sum_const_zero, add_zero]
        exact hA.2.2
  · rw [ite_eq_right hA]
    by_cases hB : (∀ i, (t (posX i) : ℕ) = w (posX i) + dl i₀ i) ∧
        (∀ i, (w (posY i) : ℕ) = t (posY i)) ∧ (w (posZ m) : ℕ) = t (posZ m) + 1
    · have hk : ∀ i, (t (posX i) : ℕ) - w (posX i) = dl i₀ i := fun i => by
        have := hB.1 i
        omega
      rw [ite_eq_left hB, ite_eq_left]
      · simp only [hk]
        rw [Finset.prod_eq_single i₀]
        · simp [dl_self]
        · intro i _ hi
          simp [dl_ne hi]
        · simp
      · refine ⟨fun i => ?_, ?_⟩
        · have := hB.1 i
          have := hB.2.1 i
          have := hk i
          have := dl_le i₀ i
          omega
        · simp only [hk]
          rw [hB.2.2, Finset.sum_eq_single i₀ (fun i _ hi => dl_ne hi) (by simp), dl_self]
    · rw [ite_eq_right hB, ite_eq_right]
      rintro ⟨hc, hz⟩
      have hk0 : ∀ i, i ≠ i₀ → (t (posX i) : ℕ) - w (posX i) = 0 := fun i hi => by
        have := hc i
        rw [dl_ne hi] at this
        omega
      have hsum : ∑ i, ((t (posX i) : ℕ) - w (posX i)) = (t (posX i₀) : ℕ) - w (posX i₀) :=
        Finset.sum_eq_single i₀ (fun i _ hi => hk0 i hi) (by simp)
      rw [hsum] at hz
      have h0 := hc i₀
      rw [dl_self] at h0
      rcases (by omega : (t (posX i₀) : ℕ) - w (posX i₀) = 0 ∨
          (t (posX i₀) : ℕ) - w (posX i₀) = 1) with h1 | h1
      · apply hA
        refine ⟨fun i => ?_, fun i => ?_, by omega⟩
        · by_cases hi : i = i₀
          · rw [hi]; have := dl_self i₀; omega
          · have := hc i; have := hk0 i hi; have := dl_ne hi; omega
        · by_cases hi : i = i₀
          · rw [hi]; have := dl_self i₀; omega
          · have := hc i; have := hk0 i hi; have := dl_ne hi; omega
      · apply hB
        refine ⟨fun i => ?_, fun i => ?_, by omega⟩
        · by_cases hi : i = i₀
          · rw [hi]; have := dl_self i₀; omega
          · have := hc i; have := hk0 i hi; have := dl_ne hi; omega
        · by_cases hi : i = i₀
          · rw [hi]; have := dl_self i₀; omega
          · have := hc i; have := hk0 i hi; have := dl_ne hi; omega

/-- Raise the exponent at position `j` by one. -/
def up {m p : ℕ} (v : Ex m p) (j : Fin (2 * m + 1)) (h : (v j : ℕ) + 1 < p) : Ex m p :=
  Function.update v j ⟨v j + 1, h⟩

/-- Lower the exponent at position `j` by one. -/
def down {m p : ℕ} (v : Ex m p) (j : Fin (2 * m + 1)) (h : 1 ≤ (v j : ℕ)) : Ex m p :=
  Function.update v j ⟨v j - 1, by have := (v j).2; omega⟩

theorem up_apply {m p : ℕ} (v : Ex m p) (j : Fin (2 * m + 1)) (h : (v j : ℕ) + 1 < p)
    (k : Fin (2 * m + 1)) : ((up v j h k : Fin p) : ℕ) = v k + if k = j then 1 else 0 := by
  unfold up
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

theorem down_apply {m p : ℕ} (v : Ex m p) (j : Fin (2 * m + 1)) (h : 1 ≤ (v j : ℕ))
    (k : Fin (2 * m + 1)) : ((down v j h k : Fin p) : ℕ) = v k - if k = j then 1 else 0 := by
  unfold down
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

section Coords

variable {m p : ℕ} (i₀ i : Fin m) (v : Ex m p)

theorem upX_posX (h) : ((up v (posX i₀) h (posX i) : Fin p) : ℕ) = v (posX i) + dl i₀ i := by
  rw [up_apply]; simp [posX_inj, dl]

theorem upX_posY (h) : ((up v (posX i₀) h (posY i) : Fin p) : ℕ) = v (posY i) := by
  rw [up_apply]; simp [(posX_ne_posY i₀ i).symm]

theorem upX_posZ (h) : ((up v (posX i₀) h (posZ m) : Fin p) : ℕ) = v (posZ m) := by
  rw [up_apply]; simp [(posX_ne_posZ i₀).symm]

theorem upZ_posX (h) : ((up v (posZ m) h (posX i) : Fin p) : ℕ) = v (posX i) := by
  rw [up_apply]; simp [posX_ne_posZ i]

theorem upZ_posY (h) : ((up v (posZ m) h (posY i) : Fin p) : ℕ) = v (posY i) := by
  rw [up_apply]; simp [posY_ne_posZ i]

theorem upZ_posZ (h) : ((up v (posZ m) h (posZ m) : Fin p) : ℕ) = v (posZ m) + 1 := by
  rw [up_apply]; simp

theorem downX_posX (h) : ((down v (posX i₀) h (posX i) : Fin p) : ℕ) = v (posX i) - dl i₀ i := by
  rw [down_apply]; simp [posX_inj, dl]

theorem downX_posY (h) : ((down v (posX i₀) h (posY i) : Fin p) : ℕ) = v (posY i) := by
  rw [down_apply]; simp [(posX_ne_posY i₀ i).symm]

theorem downX_posZ (h) : ((down v (posX i₀) h (posZ m) : Fin p) : ℕ) = v (posZ m) := by
  rw [down_apply]; simp [(posX_ne_posZ i₀).symm]

end Coords

variable {F : Type} [Field F]

/-- Summing against the row of `x_{i₀}`: only `x_{i₀} v` contributes. -/
theorem sum_eX_left {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (g : Ex m p → F) (v : Ex m p) :
    ∑ t, ((coeff m p (eX hp i₀) v t : ℤ) : F) * g t =
      if h : (v (posX i₀) : ℕ) + 1 < p then g (up v (posX i₀) h) else 0 := by
  simp only [coeff_eX]
  by_cases h : (v (posX i₀) : ℕ) + 1 < p
  · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single (up v (posX i₀) h)]
    · rw [ite_eq_left ⟨fun i => upX_posX i₀ i v h, fun i => upX_posY i₀ i v h, upX_posZ i₀ v h⟩]
      simp
    · intro t _ ht
      rw [ite_eq_right]
      · simp
      · rintro ⟨hx, hy, hz⟩
        apply ht
        refine ex_ext (fun i => ?_) (fun i => ?_) ?_
        · rw [hx, upX_posX]
        · rw [hy, upX_posY]
        · rw [hz, upX_posZ]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    · simp
    · rintro ⟨hx, -, -⟩
      have := hx i₀
      rw [dl_self] at this
      have := (t (posX i₀)).2
      omega

/-- Summing against the column of `x_{i₀}`: only `x_{i₀}^{-1} w` contributes. -/
theorem sum_eX_right {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (g : Ex m p → F) (w : Ex m p) :
    ∑ t, g t * ((coeff m p (eX hp i₀) t w : ℤ) : F) =
      if h : 1 ≤ (w (posX i₀) : ℕ) then g (down w (posX i₀) h) else 0 := by
  simp only [coeff_eX]
  by_cases h : 1 ≤ (w (posX i₀) : ℕ)
  · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single (down w (posX i₀) h)]
    · rw [ite_eq_left]
      · simp
      · refine ⟨fun i => ?_, fun i => by rw [downX_posY], by rw [downX_posZ]⟩
        rw [downX_posX]
        by_cases hi : i = i₀
        · rw [hi, dl_self]; omega
        · rw [dl_ne hi]; omega
    · intro t _ ht
      rw [ite_eq_right]
      · simp
      · rintro ⟨hx, hy, hz⟩
        apply ht
        refine ex_ext (fun i => ?_) (fun i => ?_) ?_
        · rw [downX_posX, hx]; omega
        · rw [downX_posY, hy]
        · rw [downX_posZ, hz]
    · simp
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    · simp
    · rintro ⟨hx, -, -⟩
      have := hx i₀
      rw [dl_self] at this
      omega

theorem coeff_eY_one {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (t w : Ex m p)
    (hA : (∀ i, (w (posX i) : ℕ) = t (posX i)) ∧ (∀ i, (w (posY i) : ℕ) = t (posY i) + dl i₀ i) ∧
        (w (posZ m) : ℕ) = t (posZ m)) : coeff m p (eY hp i₀) t w = 1 := by
  rw [coeff_eY, ite_eq_left hA]

theorem coeff_eY_neg {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (t w : Ex m p)
    (hB : (∀ i, (t (posX i) : ℕ) = w (posX i) + dl i₀ i) ∧
        (∀ i, (w (posY i) : ℕ) = t (posY i)) ∧ (w (posZ m) : ℕ) = t (posZ m) + 1) :
    coeff m p (eY hp i₀) t w = -((t (posX i₀) : ℕ) : ℤ) := by
  rw [coeff_eY, ite_eq_right, ite_eq_left hB]
  rintro ⟨-, -, hz⟩
  omega

theorem coeff_eY_zero {m p : ℕ} (hp : 2 ≤ p) (i₀ : Fin m) (t w : Ex m p)
    (hA : ¬((∀ i, (w (posX i) : ℕ) = t (posX i)) ∧ (∀ i, (w (posY i) : ℕ) = t (posY i) + dl i₀ i) ∧
        (w (posZ m) : ℕ) = t (posZ m)))
    (hB : ¬((∀ i, (t (posX i) : ℕ) = w (posX i) + dl i₀ i) ∧
        (∀ i, (w (posY i) : ℕ) = t (posY i)) ∧ (w (posZ m) : ℕ) = t (posZ m) + 1)) :
    coeff m p (eY hp i₀) t w = 0 := by
  rw [coeff_eY, ite_eq_right hA, ite_eq_right hB]

/-- The entries of the commutator of the left multiplications by `x_{i₀}` and `y_{i₀}` at the
rows `v` and the columns `w z`, for `v` and `w` with `z`-exponent below `p - 1`: `-1` on the
diagonal and `0` elsewhere. -/
theorem comm_entry {m p : ℕ} [CharP F p] (hp : 2 ≤ p) (i₀ : Fin m) (v w : Ex m p)
    (hw : (w (posZ m) : ℕ) + 1 < p) :
    ∑ t, ((coeff m p (eX hp i₀) v t : ℤ) : F) * ((coeff m p (eY hp i₀) t (up w (posZ m) hw) : ℤ) : F) -
      ∑ t, ((coeff m p (eY hp i₀) v t : ℤ) : F) * ((coeff m p (eX hp i₀) t (up w (posZ m) hw) : ℤ) : F) =
      if v = w then -1 else 0 := by
  rw [sum_eX_left hp i₀ (fun t => ((coeff m p (eY hp i₀) t (up w (posZ m) hw) : ℤ) : F)),
    sum_eX_right hp i₀ (fun t => ((coeff m p (eY hp i₀) v t : ℤ) : F))]
  have hx0 : ((up w (posZ m) hw (posX i₀) : Fin p) : ℕ) = w (posX i₀) := upZ_posX i₀ w hw
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left rfl]
    have T1 : (if h : (v (posX i₀) : ℕ) + 1 < p then
        ((coeff m p (eY hp i₀) (up v (posX i₀) h) (up v (posZ m) hw) : ℤ) : F) else 0) =
        if (v (posX i₀) : ℕ) + 1 < p then -((v (posX i₀) : ℕ) : F) - 1 else 0 := by
      split_ifs with h
      · rw [coeff_eY_neg hp i₀ _ _ ⟨fun i => by rw [upX_posX, upZ_posX],
          fun i => by rw [upX_posY, upZ_posY], by rw [upX_posZ, upZ_posZ]⟩, upX_posX, dl_self]
        push_cast
        ring
      · rfl
    have T2 : (if h : 1 ≤ ((up v (posZ m) hw (posX i₀) : Fin p) : ℕ) then
        ((coeff m p (eY hp i₀) v (down (up v (posZ m) hw) (posX i₀) h) : ℤ) : F) else 0) =
        if 1 ≤ (v (posX i₀) : ℕ) then -((v (posX i₀) : ℕ) : F) else 0 := by
      by_cases h : 1 ≤ ((up v (posZ m) hw (posX i₀) : Fin p) : ℕ)
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        have h' : 1 ≤ (v (posX i₀) : ℕ) := hx0 ▸ h
        rw [ite_eq_left h', coeff_eY_neg hp i₀ _ _ ⟨fun i => ?_, fun i => by rw [downX_posY, upZ_posY],
          by rw [downX_posZ, upZ_posZ]⟩]
        · push_cast
          ring
        · rw [downX_posX, upZ_posX]
          by_cases hi : i = i₀
          · rw [hi, dl_self]; omega
          · rw [dl_ne hi]; omega
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        have h' : ¬ 1 ≤ (v (posX i₀) : ℕ) := hx0 ▸ h
        rw [ite_eq_right h']
    rw [T1, T2]
    have hlt := (v (posX i₀)).2
    by_cases h1 : (v (posX i₀) : ℕ) + 1 < p
    · by_cases h2 : 1 ≤ (v (posX i₀) : ℕ)
      · rw [ite_eq_left h1, ite_eq_left h2]
        ring
      · rw [ite_eq_left h1, ite_eq_right h2]
        have : (v (posX i₀) : ℕ) = 0 := by omega
        rw [this]
        simp
    · rw [ite_eq_right h1, ite_eq_left (by omega : 1 ≤ (v (posX i₀) : ℕ))]
      have hv : (v (posX i₀) : ℕ) + 1 = p := by omega
      have hc : ((v (posX i₀) : ℕ) : F) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, hv, CharP.cast_eq_zero]
      linear_combination hc
  · rw [ite_eq_right hvw]
    -- the condition shared by both terms
    set A : Prop := (∀ i, (w (posX i) : ℕ) = v (posX i) + dl i₀ i) ∧
      (∀ i, (w (posY i) : ℕ) = v (posY i) + dl i₀ i) ∧ (w (posZ m) : ℕ) + 1 = v (posZ m) with hAdef
    have T1 : (if h : (v (posX i₀) : ℕ) + 1 < p then
        ((coeff m p (eY hp i₀) (up v (posX i₀) h) (up w (posZ m) hw) : ℤ) : F) else 0) =
        if A then 1 else 0 := by
      by_cases h : (v (posX i₀) : ℕ) + 1 < p
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        by_cases hA : A
        · rw [ite_eq_left hA, coeff_eY_one hp i₀ _ _ ⟨fun i => by rw [upZ_posX, upX_posX, hA.1 i],
            fun i => by rw [upZ_posY, upX_posY, hA.2.1 i], by rw [upZ_posZ, upX_posZ, hA.2.2]⟩]
          simp
        · rw [ite_eq_right hA, coeff_eY_zero hp i₀]
          · simp
          · rintro ⟨hx, hy, hz⟩
            apply hA
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · have := hx i; rw [upZ_posX, upX_posX] at this; exact this
            · have := hy i; rw [upZ_posY, upX_posY] at this; exact this
            · rw [upZ_posZ, upX_posZ] at hz; exact hz
          · rintro ⟨hx, hy, hz⟩
            apply hvw
            refine ex_ext (fun i => ?_) (fun i => ?_) ?_
            · have := hx i; rw [upZ_posX, upX_posX] at this; omega
            · have := hy i; rw [upZ_posY, upX_posY] at this; omega
            · rw [upZ_posZ, upX_posZ] at hz; omega
      · rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right]
        rintro ⟨hx, -, -⟩
        have := hx i₀
        rw [dl_self] at this
        have := (w (posX i₀)).2
        omega
    have T2 : (if h : 1 ≤ ((up w (posZ m) hw (posX i₀) : Fin p) : ℕ) then
        ((coeff m p (eY hp i₀) v (down (up w (posZ m) hw) (posX i₀) h) : ℤ) : F) else 0) =
        if A then 1 else 0 := by
      by_cases h : 1 ≤ ((up w (posZ m) hw (posX i₀) : Fin p) : ℕ)
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        rw [hx0] at h
        by_cases hA : A
        · rw [ite_eq_left hA, coeff_eY_one hp i₀ _ _ ⟨fun i => ?_,
            fun i => by rw [downX_posY, upZ_posY, hA.2.1 i], by rw [downX_posZ, upZ_posZ, hA.2.2]⟩]
          · simp
          · rw [downX_posX, upZ_posX, hA.1 i]
            omega
        · rw [ite_eq_right hA, coeff_eY_zero hp i₀]
          · simp
          · rintro ⟨hx, hy, hz⟩
            apply hA
            refine ⟨fun i => ?_, fun i => ?_, ?_⟩
            · have := hx i; rw [downX_posX, upZ_posX] at this
              by_cases hi : i = i₀
              · rw [hi, dl_self] at this ⊢; omega
              · rw [dl_ne hi] at this ⊢; omega
            · have := hy i; rw [downX_posY, upZ_posY] at this; exact this
            · rw [downX_posZ, upZ_posZ] at hz; exact hz
          · rintro ⟨hx, hy, hz⟩
            apply hvw
            refine ex_ext (fun i => ?_) (fun i => ?_) ?_
            · have := hx i; rw [downX_posX, upZ_posX] at this
              by_cases hi : i = i₀
              · rw [hi, dl_self] at this; rw [hi]; omega
              · rw [dl_ne hi] at this; omega
            · have := hy i; rw [downX_posY, upZ_posY] at this; omega
            · rw [downX_posZ, upZ_posZ] at hz; omega
      · rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right]
        rintro ⟨hx, -, -⟩
        have := hx i₀
        rw [dl_self] at this
        rw [hx0] at h
        omega
    rw [T1, T2, sub_self]


/-- The rows of the certificate: the monomials whose `z`-exponent is below `p - 1`. -/
abbrev Rows (m p : ℕ) := {v : Ex m p // (v (posZ m) : ℕ) + 1 < p}

theorem card_rows (m p : ℕ) : Fintype.card (Rows m p) = (p - 1) * p ^ (2 * m) := by
  have e : Rows m p ≃ {c : Fin p // (c : ℕ) + 1 < p} × (Fin (2 * m) → Fin p) :=
    (Equiv.subtypeEquiv (p := fun v : Ex m p => (v (posZ m) : ℕ) + 1 < p)
      (q := fun x : Fin p × (Fin (2 * m) → Fin p) => (x.1 : ℕ) + 1 < p)
      (Fin.snocEquiv (fun _ : Fin (2 * m + 1) => Fin p)).symm
      (fun v => Iff.rfl)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c : Fin p => (c : ℕ) + 1 < p))
  have e' : {c : Fin p // (c : ℕ) + 1 < p} ≃ Fin (p - 1) :=
    { toFun := fun c => ⟨c.1, by have := c.2; omega⟩
      invFun := fun d => ⟨⟨d, by have := d.2; omega⟩, by have := d.2; simp only; omega⟩
      left_inv := fun c => rfl
      right_inv := fun d => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_congr e', Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- The matrix of left multiplication by the monomial `u` is the table of `coeff m p u`. -/
theorem lmat_eq (m p : ℕ) (F : Type) [Field F] [CharP F p] (u : Ex m p) :
    (Matrix.of fun y z => (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr
      (restrictedHeisenbergEnvelopingMultiplication m p F
        (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm u))
        (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F y)) z) =
      (Matrix.of fun v w : Ex m p => ((coeff m p u v w : ℤ) : F)).submatrix (indexEquiv m p)
        (indexEquiv m p) := by
  ext y z
  rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.of_apply]
  change (StructAlg.basis ((indexEquiv m p).symm u) * StructAlg.basis y :
    RestrictedEnvelopingAlgebrasHeisenberg m p F) z = _
  rw [StructAlg.basis_mul_basis_apply]
  simp only [tensor, HopfQuiverLocal.numbered, Equiv.apply_symm_apply]

/-- The degree-one Koszul bound with the unit `1`, `X₁ = x_{i₀}` and `X₂ = y_{i₀}`: the
commutator block restricted to the rows `v` with `z`-exponent below `p - 1` and the columns `v z`
is `-1`. -/
theorem border_bound (m p : ℕ) (F : Type) [Field F] [CharP F p] (hp : 2 ≤ p) (i₀ : Fin m) :
    2 * p ^ (2 * m + 1) + (p - 1) * p ^ (2 * m) ≤
      2 * bilinearBorderRank (restrictedHeisenbergEnvelopingMultiplication m p F) := by
  have h := koszul_unit_bilinear (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F)
    (restrictedHeisenbergEnvelopingMultiplication m p F)
    ![RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (e0 hp)),
      RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eX hp i₀)),
      RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eY hp i₀))]
    (fun y => by
      change RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (e0 hp)) * y = y
      refine StructAlg.basis_mul_of_tensor (fun j k => ?_) y
      simp only [tensor, HopfQuiverLocal.numbered, Equiv.apply_symm_apply, coeff_e0,
        (indexEquiv m p).injective.eq_iff]
      split_ifs <;> simp)
    (fun v : Rows m p => (indexEquiv m p).symm v.1)
    (fun v : Rows m p => (indexEquiv m p).symm (up v.1 (posZ m) v.2)) (-1) (by
      change ((Matrix.of fun y z => (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr
          (restrictedHeisenbergEnvelopingMultiplication m p F
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eX hp i₀)))
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F y)) z) *
        (Matrix.of fun y z => (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr
          (restrictedHeisenbergEnvelopingMultiplication m p F
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eY hp i₀)))
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F y)) z) -
        (Matrix.of fun y z => (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr
          (restrictedHeisenbergEnvelopingMultiplication m p F
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eY hp i₀)))
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F y)) z) *
        (Matrix.of fun y z => (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F).repr
          (restrictedHeisenbergEnvelopingMultiplication m p F
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F ((indexEquiv m p).symm (eX hp i₀)))
            (RestrictedEnvelopingAlgebrasHeisenberg.basis m p F y)) z)).submatrix
          (fun v : Rows m p => (indexEquiv m p).symm v.1)
          (fun v : Rows m p => (indexEquiv m p).symm (up v.1 (posZ m) v.2)) * (-1) = 1
      rw [lmat_eq, lmat_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      refine (fun M (hM : M = -1) => by rw [hM, neg_mul_neg, Matrix.one_mul] :
        ∀ M : Matrix (Rows m p) (Rows m p) F, M = -1 → M * (-1) = 1) _ ?_
      ext v w
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Equiv.apply_symm_apply,
        Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
      rw [comm_entry hp i₀ v.1 w.1 w.2]
      by_cases hvw : v = w
      · rw [ite_eq_left (congrArg Subtype.val hvw), ite_eq_left hvw]
      · rw [ite_eq_right (fun h => hvw (Subtype.ext h)), ite_eq_right hvw, neg_zero])
  rw [card_rows] at h
  exact h

theorem main (m p : ℕ) (F : Type) [Field F] [IsAlgClosed F] [CharP F p] (h_m : 1 ≤ m) :
    (((p : ℚ) ^ ((2 * m) + 1)) + ((⌈((((p : ℚ) - (1 : ℚ)) * ((p : ℚ) ^ (2 * m))) / (2 : ℚ))⌉ : ℤ) : ℚ)) ≤ ((OpenTanuki.bilinearBorderRank (Catalogue.restrictedHeisenbergEnvelopingMultiplication m p F) : ℕ) : ℚ) := by
  rcases CharP.char_is_prime_or_zero F p with hpp | hp0
  · have hp : 2 ≤ p := hpp.two_le
    have hb := border_bound m p F hp ⟨0, h_m⟩
    set B := OpenTanuki.bilinearBorderRank (Catalogue.restrictedHeisenbergEnvelopingMultiplication m p F)
    have hb' : ((2 * p ^ (2 * m + 1) + (p - 1) * p ^ (2 * m) : ℕ) : ℚ) ≤ ((2 * B : ℕ) : ℚ) := by
      exact_mod_cast hb
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)] at hb'
    push_cast at hb'
    have hceil : ⌈(((p : ℚ) - 1) * (p : ℚ) ^ (2 * m)) / 2⌉ ≤ (B : ℤ) - ((p ^ (2 * m + 1) : ℕ) : ℤ) := by
      rw [Int.ceil_le]
      push_cast
      linarith
    have hc := (Int.cast_le (R := ℚ)).mpr hceil
    push_cast at hc
    linarith
  · subst hp0
    have h1 : ((0 : ℕ) : ℚ) ^ (2 * m + 1) = 0 := by simp
    have h2 : ((0 : ℕ) : ℚ) ^ (2 * m) = 0 := by
      rw [Nat.cast_zero]
      exact zero_pow (by omega)
    rw [h1, h2, mul_zero, zero_div, Int.ceil_zero, Int.cast_zero, add_zero]
    exact Nat.cast_nonneg _

end RestrictedEnvelopingAlgebrasHeisenberg.R004560