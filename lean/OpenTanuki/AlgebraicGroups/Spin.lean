import OpenTanuki.AlgebraicGroups.Basic
import OpenTanuki.GroupTheory.Coordinates.Isometry
import Catalogue.Support.CliffordLie
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Spin and Pin groups of a diagonal quadratic form.

For `ε : Fin m → R`, the Clifford algebra `Cl(ε)` of the form `Q(v) := ∑ ε_i v_i^2` is
`StructAlg R (Blade.tensor ε)`, with the catalogue's basis of blades `e_S` and the product
`e_S e_T := (-1)^N(S, T) ∏_{s ∈ S ∩ T} ε_s e_{S △ T}`; for `ε = (1, …, 1, -1, …, -1)` it is the
catalogue's `Cl_{p,q}(R)`. The grade involution `α` multiplies `e_S` by `(-1)^|S|`, the reversion by
`(-1)^N(S, S)`, and the Clifford conjugation `x̄ := α(x̃)` by both; `α` is an automorphism and the
other two are anti-automorphisms. A vector `v = ∑ v_i e_i` satisfies `uv + vu = 2 ∑ ε_i u_i v_i`,
so `v² = Q(v)` and `v v̄ = -Q(v)`.

Let `2` and the `ε_i` be invertible. The Pin conditions on `x ∈ Cl(ε)` are that `x x̄` is a scalar
`N(x)` with `N(x)² = 1` and that the twisted conjugation `v ↦ α(x) v x̄` maps vectors to vectors.
These elements form a group, `N` is multiplicative, the inverse of `x` is `N(x) x̄`, the matrix `M`
of the twisted conjugation satisfies `Mᵀ diag(ε) M = diag(ε)`, and the vectors `v` with
`Q(v)² = 1`, so `Q(v) = ±1` over a domain, are Pin elements whose twisted adjoint action
`v ↦ α(x) v x⁻¹ = N(x) α(x) v x̄` is the reflection in `v`, of determinant `-1`. The elements of
norm one, `x x̄ = 1`, form a subgroup; its even elements form the Spin group, on which the twisted
conjugation is `v ↦ x v x̄` with determinant `1` (the conjugates of `e_1, …, e_m` multiply to
`x e_1 ⋯ e_m x̄`, which is the top blade, and the top coefficient of a product of `m` vectors is the
determinant of their coordinates). For an indefinite form the Spin group consists of the even
elements of spinor norm one, which over `ℝ` cover the identity component of `SO(p, q)`.

`pinGroup ε` and `spinGroup ε` are the matrix groups of the left multiplications `L_x` in the basis
of blades, cut out by the linear equations `g = L_{g e_∅}` and polynomial equations in the first
column. Over every coefficient algebra `S`, `pinCovering` is the homomorphism `L_x ↦ N(x) M` onto a
subgroup of the orthogonal group of `diag(ε)`, with kernel the scalars `a` with `a⁴ = 1`, which are
`±1` over a domain in which `-1` is not a square; `spinCovering` is `L_x ↦ M` into the special
orthogonal group, with kernel the scalars `c` with `c² = 1`, which over a domain are `±1`. In
coordinates the coverings are given by polynomials in the entries of the first column, quadratic
for the Spin group (`twistedPoly`, `spinCoveringPoly`) and of degree at most `4` for the Pin group
(`pinCoveringPoly`). -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial Catalogue Finset GroupTheory.Coordinates

universe u v

namespace Clifford

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The Clifford algebra of `∑ ε_i v_i^2` is an associative ring with identity `e_∅`. -/
noncomputable instance instRing (ε : Fin m → R) : Ring (StructAlg R (Blade.tensor ε)) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor (Blade.tensor_zero_left _))
    (StructAlg.mul_basis_of_tensor (Blade.tensor_zero_right _))
    (StructAlg.mul_assoc_of_tensor (Blade.tensor_assoc _))

/-- The Clifford algebra of `∑ ε_i v_i^2` is an associative unital `R`-algebra. -/
noncomputable instance instAlgebra (ε : Fin m → R) : Algebra R (StructAlg R (Blade.tensor ε)) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

variable {ε : Fin m → R}

/-- The index of the symmetric difference of two blades, the exclusive or of their indices. -/
def xorIdx (a b : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨(a : ℕ) ^^^ (b : ℕ), Nat.xor_lt_two_pow a.2 b.2⟩

@[simp] theorem xorIdx_val (a b : Fin (2 ^ m)) : (xorIdx a b : ℕ) = (a : ℕ) ^^^ (b : ℕ) := rfl

theorem xorIdx_xorIdx_cancel_left (a c : Fin (2 ^ m)) : xorIdx a (xorIdx a c) = c :=
  Fin.ext (by simp only [xorIdx_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])

theorem one_apply (a : Fin (2 ^ m)) :
    (1 : StructAlg R (Blade.tensor ε)) a = if (a : ℕ) = 0 then 1 else 0 := by
  change (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ : StructAlg R (Blade.tensor ε)) a = _
  rw [StructAlg.basis_apply]
  simp only [Fin.ext_iff, eq_comm]

/-- The coordinates of a product: `(xy)_c = ∑_a sign(a, a △ c) x_a y_{a △ c}`. -/
theorem mul_apply_xor (x y : StructAlg R (Blade.tensor ε)) (c : Fin (2 ^ m)) :
    (x * y) c =
      ∑ a : Fin (2 ^ m), Blade.sign ε (a : ℕ) ((a : ℕ) ^^^ (c : ℕ)) * x a * y (xorIdx a c) := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (xorIdx a c)]
  · simp only [Blade.tensor, xorIdx_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ↓reduceIte]
  · intro b _ hb
    have : ¬ (a : ℕ) ^^^ (b : ℕ) = c := fun h => hb (Fin.ext (by
      simp only [xorIdx_val, ← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]))
    simp only [Blade.tensor, this, ↓reduceIte, zero_mul]
  · simp

/-- The product of two blades: `e_a e_b = sign(a, b) e_{a △ b}`. -/
theorem basis_mul_basis (a b : Fin (2 ^ m)) :
    (StructAlg.basis a * StructAlg.basis b : StructAlg R (Blade.tensor ε)) =
      Blade.sign ε a b • StructAlg.basis (xorIdx a b) := by
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.basis_mul_basis_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  simp only [Blade.tensor, Fin.ext_iff, xorIdx_val, mul_ite, mul_one, mul_zero]

/-! ### Signs -/

/-- The sign `(-1)^|S|` is multiplicative under symmetric differences. -/
theorem neg_one_pow_grade_xor (a b : ℕ) :
    (-1 : R) ^ Blade.grade m (a ^^^ b) = (-1) ^ Blade.grade m a * (-1) ^ Blade.grade m b := by
  simp only [Blade.grade, Blade.neg_one_pow_card_filter, ← prod_mul_distrib, Nat.testBit_xor]
  refine prod_congr rfl fun s _ => ?_
  cases a.testBit s <;> cases b.testBit s <;> simp

/-- Exchanging the factors of a product of blades changes the sign by the reversion signs:
`sign(b, a) (-1)^N(a, a) (-1)^N(b, b) = (-1)^N(a △ b, a △ b) sign(a, b)`. -/
theorem sign_swap (a b : ℕ) :
    Blade.sign ε b a * ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m b b) =
      (-1) ^ Blade.swaps m (a ^^^ b) (a ^^^ b) * Blade.sign ε a b := by
  have hε : (∏ s : Fin m, if b.testBit s ∧ a.testBit s then ε s else 1) =
      ∏ s : Fin m, if a.testBit s ∧ b.testBit s then ε s else 1 :=
    prod_congr rfl fun s _ => by simp only [and_comm]
  have key : (-1 : R) ^ Blade.swaps m b a * ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m b b) =
      (-1) ^ Blade.swaps m (a ^^^ b) (a ^^^ b) * (-1) ^ Blade.swaps m a b := by
    simp only [Blade.swaps, Blade.neg_one_pow_card_filter, ← prod_mul_distrib, Nat.testBit_xor]
    refine prod_congr rfl fun st _ => ?_
    by_cases h : st.2 < st.1 <;> cases a.testBit st.1 <;> cases a.testBit st.2 <;>
      cases b.testBit st.1 <;> cases b.testBit st.2 <;> simp [h]
  simp only [Blade.sign, hε]
  calc (-1 : R) ^ Blade.swaps m b a * (∏ s : Fin m, if a.testBit s ∧ b.testBit s then ε s else 1) *
        ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m b b)
      = ((-1) ^ Blade.swaps m b a * ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m b b)) *
          (∏ s : Fin m, if a.testBit s ∧ b.testBit s then ε s else 1) := by ring
    _ = _ := by rw [key]; ring

/-! ### Involutions -/

/-- The grade involution `α`, which multiplies the blade `e_S` by `(-1)^|S|`. -/
def gradeInvolution : StructAlg R (Blade.tensor ε) →ₗ[R] StructAlg R (Blade.tensor ε) :=
  StructAlg.diagMap fun a => (-1) ^ Blade.grade m a

/-- The reversion, which multiplies the blade `e_S` by `(-1)^N(S, S) = (-1)^(|S|(|S|-1)/2)`. -/
def reversion : StructAlg R (Blade.tensor ε) →ₗ[R] StructAlg R (Blade.tensor ε) :=
  StructAlg.diagMap fun a => (-1) ^ Blade.swaps m a a

/-- The Clifford conjugation `x̄`, the composite of the grade involution and the reversion. -/
def conjugation : StructAlg R (Blade.tensor ε) →ₗ[R] StructAlg R (Blade.tensor ε) :=
  StructAlg.diagMap fun a => (-1) ^ Blade.grade m a * (-1) ^ Blade.swaps m a a

@[simp] theorem gradeInvolution_apply (x : StructAlg R (Blade.tensor ε)) (a : Fin (2 ^ m)) :
    gradeInvolution x a = (-1) ^ Blade.grade m a * x a := rfl

@[simp] theorem reversion_apply (x : StructAlg R (Blade.tensor ε)) (a : Fin (2 ^ m)) :
    reversion x a = (-1) ^ Blade.swaps m a a * x a := rfl

@[simp] theorem conjugation_apply (x : StructAlg R (Blade.tensor ε)) (a : Fin (2 ^ m)) :
    conjugation x a = (-1) ^ Blade.grade m a * (-1) ^ Blade.swaps m a a * x a := rfl

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem gradeInvolution_gradeInvolution (x : StructAlg R (Blade.tensor ε)) :
    gradeInvolution (gradeInvolution x) = x :=
  StructAlg.ext fun a => by
    simp only [gradeInvolution_apply, ← mul_assoc, neg_one_pow_mul_self, one_mul]

theorem conjugation_conjugation (x : StructAlg R (Blade.tensor ε)) :
    conjugation (conjugation x) = x :=
  StructAlg.ext fun a => by
    simp only [conjugation_apply]
    calc (-1 : R) ^ Blade.grade m a * (-1) ^ Blade.swaps m a a *
          ((-1) ^ Blade.grade m a * (-1) ^ Blade.swaps m a a * x a)
        = ((-1) ^ Blade.grade m a * (-1) ^ Blade.grade m a) *
            ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m a a) * x a := by ring
      _ = x a := by rw [neg_one_pow_mul_self, neg_one_pow_mul_self, one_mul, one_mul]

theorem gradeInvolution_conjugation (x : StructAlg R (Blade.tensor ε)) :
    gradeInvolution (conjugation x) = conjugation (gradeInvolution x) :=
  StructAlg.ext fun a => by simp only [gradeInvolution_apply, conjugation_apply]; ring

theorem conjugation_eq (x : StructAlg R (Blade.tensor ε)) :
    conjugation x = gradeInvolution (reversion x) :=
  StructAlg.ext fun a => by simp only [gradeInvolution_apply, reversion_apply, conjugation_apply,
    mul_assoc]

/-- The grade involution is multiplicative. -/
theorem gradeInvolution_mul (x y : StructAlg R (Blade.tensor ε)) :
    gradeInvolution (x * y) = gradeInvolution x * gradeInvolution y := by
  refine StructAlg.ext fun c => ?_
  rw [gradeInvolution_apply, mul_apply_xor, mul_apply_xor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (c : ℕ) = (a : ℕ) ^^^ ((a : ℕ) ^^^ (c : ℕ)) := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  simp only [gradeInvolution_apply, xorIdx_val]
  rw [hc, neg_one_pow_grade_xor, ← hc]
  ring

/-- The reversion is an anti-automorphism: `(xy)~ = ỹ x̃`. -/
theorem reversion_mul (x y : StructAlg R (Blade.tensor ε)) :
    reversion (x * y) = reversion y * reversion x := by
  refine StructAlg.ext fun c => ?_
  rw [reversion_apply, mul_apply_xor, mul_apply_xor, Finset.mul_sum]
  let e : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
    { toFun := fun a => xorIdx a c
      invFun := fun a => xorIdx a c
      left_inv := fun a => Fin.ext (by simp only [xorIdx_val, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero])
      right_inv := fun a => Fin.ext (by simp only [xorIdx_val, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]) }
  refine Fintype.sum_equiv e
    (fun a => (-1) ^ Blade.swaps m c c *
      (Blade.sign ε (a : ℕ) ((a : ℕ) ^^^ (c : ℕ)) * x a * y (xorIdx a c)))
    (fun b => Blade.sign ε (b : ℕ) ((b : ℕ) ^^^ (c : ℕ)) * reversion y b *
      reversion x (xorIdx b c)) fun a => ?_
  have hb : (xorIdx (xorIdx a c) c : ℕ) = a := by
    simp only [xorIdx_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hb' : xorIdx (xorIdx a c) c = a := Fin.ext hb
  have hc : (a : ℕ) ^^^ ((a : ℕ) ^^^ (c : ℕ)) = c := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hs := sign_swap (ε := ε) (a : ℕ) ((a : ℕ) ^^^ (c : ℕ))
  rw [hc] at hs
  simp only [e, Equiv.coe_fn_mk, reversion_apply, hb', xorIdx_val] at hs ⊢
  rw [show ((a : ℕ) ^^^ (c : ℕ)) ^^^ (c : ℕ) = a by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]]
  calc (-1 : R) ^ Blade.swaps m c c * (Blade.sign ε a ((a : ℕ) ^^^ (c : ℕ)) * x a *
        y (xorIdx a c))
      = ((-1) ^ Blade.swaps m c c * Blade.sign ε a ((a : ℕ) ^^^ (c : ℕ))) * x a *
          y (xorIdx a c) := by ring
    _ = (Blade.sign ε ((a : ℕ) ^^^ (c : ℕ)) a * ((-1) ^ Blade.swaps m a a *
          (-1) ^ Blade.swaps m ((a : ℕ) ^^^ (c : ℕ)) ((a : ℕ) ^^^ (c : ℕ)))) * x a *
            y (xorIdx a c) := by rw [hs]
    _ = _ := by ring

/-- The Clifford conjugation is an anti-automorphism: `(xy)‾ = ȳ x̄`. -/
theorem conjugation_mul (x y : StructAlg R (Blade.tensor ε)) :
    conjugation (x * y) = conjugation y * conjugation x := by
  rw [conjugation_eq, reversion_mul, gradeInvolution_mul, ← conjugation_eq, ← conjugation_eq]

theorem gradeInvolution_one : gradeInvolution (1 : StructAlg R (Blade.tensor ε)) = 1 :=
  StructAlg.ext fun a => by
    rw [gradeInvolution_apply, one_apply]
    split_ifs with h
    · simp [Blade.grade, h]
    · rw [mul_zero]

theorem conjugation_one : conjugation (1 : StructAlg R (Blade.tensor ε)) = 1 :=
  StructAlg.ext fun a => by
    rw [conjugation_apply, one_apply]
    split_ifs with h
    · simp [Blade.grade, Blade.swaps, h]
    · rw [mul_zero]

/-! ### Left multiplication and units -/

/-- The matrix of left multiplication by `x` in the basis of blades: its column `j` holds the
coordinates of `x e_j`. -/
noncomputable def leftMatrix (x : StructAlg R (Blade.tensor ε)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R :=
  fun i j => (x * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i

theorem mul_basis_apply (x : StructAlg R (Blade.tensor ε)) (j i : Fin (2 ^ m)) :
    (x * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i = ∑ a, Blade.tensor ε a j i * x a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb),
    mul_zero]) (by simp), StructAlg.basis_apply, ite_eq_left rfl, mul_one]

theorem leftMatrix_mulVec (x y : StructAlg R (Blade.tensor ε)) :
    leftMatrix x *ᵥ y = x * y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, leftMatrix]
  simp only [mul_basis_apply, Finset.sum_mul]
  rw [Finset.sum_comm, StructAlg.mul_apply]

theorem leftMatrix_mul (x y : StructAlg R (Blade.tensor ε)) :
    leftMatrix (x * y) = leftMatrix x * leftMatrix y := by
  ext i j
  change ((x * y) * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i = _
  rw [mul_assoc, ← leftMatrix_mulVec x]
  rfl

theorem leftMatrix_one : leftMatrix (1 : StructAlg R (Blade.tensor ε)) = 1 := by
  ext i j
  change ((1 : StructAlg R (Blade.tensor ε)) * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i =
    _
  rw [one_mul, StructAlg.basis_apply, Matrix.one_apply]
  simp only [eq_comm]

/-- The column of `e_∅` of the left multiplication matrix of `x` holds the coordinates of `x`. -/
theorem leftMatrix_apply_zero (x : StructAlg R (Blade.tensor ε)) (i : Fin (2 ^ m)) :
    leftMatrix x i ⟨0, Nat.two_pow_pos m⟩ = x i := by
  change (x * (1 : StructAlg R (Blade.tensor ε)) : StructAlg R (Blade.tensor ε)) i = x i
  rw [mul_one]

theorem leftMatrix_injective :
    Function.Injective (leftMatrix : StructAlg R (Blade.tensor ε) → _) := fun x y h =>
  StructAlg.ext fun i => by rw [← leftMatrix_apply_zero x, h, leftMatrix_apply_zero]

/-- A right inverse in the Clifford algebra is a left inverse. -/
theorem mul_eq_one_comm {x y : StructAlg R (Blade.tensor ε)} (h : x * y = 1) : y * x = 1 := by
  have hm : leftMatrix x * leftMatrix y = 1 := by rw [← leftMatrix_mul, h, leftMatrix_one]
  have hm' : leftMatrix (y * x) = leftMatrix (1 : StructAlg R (Blade.tensor ε)) := by
    rw [leftMatrix_mul, leftMatrix_one, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hm]
  exact leftMatrix_injective hm'

/-! ### Vectors -/

theorem vector_injective : Function.Injective (Blade.vector m) := fun i j h => by
  have h' : 2 ^ (i : ℕ) = 2 ^ (j : ℕ) := congrArg Fin.val h
  exact Fin.ext (Nat.pow_right_injective (le_refl 2) h')

/-- The vector `∑ v_i e_i` with coordinates `v`, supported on the blades of grade one. -/
def vec : (Fin m → R) →ₗ[R] StructAlg R (Blade.tensor ε) where
  toFun v a := ∑ i, if Blade.vector m i = a then v i else 0
  map_add' v w := funext fun a => by
    show (∑ i, if Blade.vector m i = a then (v + w) i else 0) =
      (∑ i, if Blade.vector m i = a then v i else 0) + ∑ i, if Blade.vector m i = a then w i else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : Blade.vector m i = a <;> simp [h]
  map_smul' c v := funext fun a => by
    show (∑ i, if Blade.vector m i = a then (c • v) i else 0) =
      c * ∑ i, if Blade.vector m i = a then v i else 0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : Blade.vector m i = a <;> simp [h]

theorem vec_apply (v : Fin m → R) (a : Fin (2 ^ m)) :
    (vec v : StructAlg R (Blade.tensor ε)) a = ∑ i, if Blade.vector m i = a then v i else 0 := rfl

@[simp] theorem vec_apply_vector (v : Fin m → R) (i : Fin m) :
    (vec v : StructAlg R (Blade.tensor ε)) (Blade.vector m i) = v i := by
  rw [vec_apply, Finset.sum_eq_single i (fun j _ hj => ite_eq_right (vector_injective.ne hj)) (by simp),
    ite_eq_left rfl]

/-- The generator `e_i`, the blade of the single index `i`. -/
noncomputable abbrev gen (i : Fin m) : StructAlg R (Blade.tensor ε) :=
  StructAlg.basis (Blade.vector m i)

theorem vec_eq_sum (v : Fin m → R) :
    (vec v : StructAlg R (Blade.tensor ε)) = ∑ i, v i • gen i := by
  refine StructAlg.ext fun a => ?_
  rw [vec_apply, StructAlg.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [StructAlg.smul_apply, gen, StructAlg.basis_apply, mul_ite, mul_one, mul_zero]

/-- The element `x` is a vector: its coordinates vanish outside the blades of grade one. -/
def IsVector (x : StructAlg R (Blade.tensor ε)) : Prop :=
  ∀ a, (∀ i, Blade.vector m i ≠ a) → x a = 0

theorem isVector_vec (v : Fin m → R) : IsVector (vec v : StructAlg R (Blade.tensor ε)) :=
  fun a ha => by rw [vec_apply]; exact Finset.sum_eq_zero fun i _ => ite_eq_right (ha i)

theorem IsVector.eq_vec {x : StructAlg R (Blade.tensor ε)} (hx : IsVector x) :
    x = vec fun i => x (Blade.vector m i) := by
  refine StructAlg.ext fun a => ?_
  by_cases h : ∃ i, Blade.vector m i = a
  · obtain ⟨i, rfl⟩ := h
    rw [vec_apply_vector]
  · simp only [not_exists] at h
    rw [hx a h, vec_apply, Finset.sum_eq_zero fun i _ => ite_eq_right (h i)]

theorem testBit_vector (i : Fin m) (s : ℕ) :
    (Blade.vector m i : ℕ).testBit s = decide ((i : ℕ) = s) :=
  Nat.testBit_two_pow

/-- The sign of a product of two generators: `e_i e_j = (-1)^[j < i] (ε_i)^[i = j] e_{{i} △ {j}}`. -/
theorem sign_vector (i j : Fin m) :
    Blade.sign ε (Blade.vector m i : ℕ) (Blade.vector m j : ℕ) =
      (if j < i then -1 else 1) * (if i = j then ε i else 1) := by
  simp only [Blade.sign, Blade.swaps, Blade.neg_one_pow_card_filter, testBit_vector,
    decide_eq_true_eq]
  congr 1
  · rw [Finset.prod_eq_single (i, j)]
    · simp only [and_true]
    · rintro ⟨s, t⟩ _ hst
      have : ¬ (t < s ∧ (i : ℕ) = s ∧ (j : ℕ) = t) := by
        rintro ⟨_, h1, h2⟩
        exact hst (by rw [Prod.mk.injEq]; exact ⟨(Fin.ext h1).symm, (Fin.ext h2).symm⟩)
      simp only [this, ↓reduceIte]
    · simp
  · rw [Finset.prod_eq_single i]
    · by_cases h : i = j
      · simp [h]
      · have : (j : ℕ) ≠ i := fun h' => h (Fin.ext h'.symm)
        simp [h, this]
    · intro s _ hs
      have : (i : ℕ) ≠ s := fun h' => hs (Fin.ext h'.symm)
      simp [this]
    · simp

theorem gen_mul_gen (i j : Fin m) :
    (gen i * gen j : StructAlg R (Blade.tensor ε)) =
      ((if j < i then -1 else 1) * (if i = j then ε i else 1)) •
        StructAlg.basis (xorIdx (Blade.vector m i) (Blade.vector m j)) := by
  rw [basis_mul_basis, sign_vector]

/-- A generator squares to its coefficient: `e_i^2 = ε_i`. -/
theorem gen_mul_self (i : Fin m) :
    (gen i * gen i : StructAlg R (Blade.tensor ε)) = ε i • 1 := by
  rw [gen_mul_gen]
  have h : xorIdx (Blade.vector m i) (Blade.vector m i) = ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext (by simp only [xorIdx_val, Nat.xor_self])
  simp only [lt_irrefl, ↓reduceIte, one_mul, h]
  rfl

/-- Distinct generators anticommute: `e_i e_j = -e_j e_i`. -/
theorem gen_mul_gen_add_gen_mul {i j : Fin m} (hij : i ≠ j) :
    (gen i * gen j + gen j * gen i : StructAlg R (Blade.tensor ε)) = 0 := by
  rw [gen_mul_gen, gen_mul_gen, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have h : xorIdx (Blade.vector m j) (Blade.vector m i) =
      xorIdx (Blade.vector m i) (Blade.vector m j) := Fin.ext (by simp only [xorIdx_val,
        Nat.xor_comm])
  rw [h, ← add_smul]
  rcases lt_or_gt_of_ne hij with h' | h'
  · simp [h', not_lt_of_gt h']
  · simp [h', not_lt_of_gt h']

/-- The anticommutator of two vectors is twice their bilinear form:
`uw + wu = 2 ∑ ε_i u_i w_i`. -/
theorem vec_mul_vec_add_vec_mul (u w : Fin m → R) :
    (vec u * vec w + vec w * vec u : StructAlg R (Blade.tensor ε)) =
      (2 * ∑ i, ε i * u i * w i) • 1 := by
  simp only [vec_eq_sum, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (f := fun i j => (w i * u j) • (gen i * gen j : StructAlg R (Blade.tensor ε))),
    ← Finset.sum_add_distrib]
  have h : ∀ i j : Fin m, (u i * w j) • (gen i * gen j : StructAlg R (Blade.tensor ε)) +
      (w j * u i) • (gen j * gen i) = if i = j then (2 * (ε i * u i * w i)) • 1 else 0 := by
    intro i j
    rw [mul_comm (w j), ← smul_add]
    split_ifs with hij
    · subst hij
      rw [gen_mul_self, ← two_smul R (ε i • (1 : StructAlg R (Blade.tensor ε))), smul_smul,
        smul_smul]
      congr 1
      ring
    · rw [gen_mul_gen_add_gen_mul hij, smul_zero]
  simp only [← Finset.sum_add_distrib, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul, Finset.mul_sum]

theorem grade_vector (i : Fin m) : Blade.grade m (Blade.vector m i : ℕ) = 1 := by
  simp only [Blade.grade, testBit_vector, decide_eq_true_eq]
  rw [Finset.card_eq_one]
  exact ⟨i, by ext s; simp [Fin.ext_iff, eq_comm]⟩

/-- The grade involution negates vectors. -/
theorem gradeInvolution_vec (v : Fin m → R) :
    gradeInvolution (vec v : StructAlg R (Blade.tensor ε)) = -vec v := by
  refine StructAlg.ext fun a => ?_
  rw [gradeInvolution_apply, StructAlg.neg_apply]
  by_cases h : ∃ i, Blade.vector m i = a
  · obtain ⟨i, rfl⟩ := h
    rw [grade_vector, pow_one, neg_one_mul]
  · simp only [not_exists] at h
    rw [isVector_vec v a h, mul_zero, neg_zero]

/-! ### The top coefficient of a product of vectors -/

/-- The element `x` lies in the span of the blades of grade at most `k`. -/
def GradeLE (k : ℕ) (x : StructAlg R (Blade.tensor ε)) : Prop :=
  ∀ a : Fin (2 ^ m), k < Blade.grade m a → x a = 0

theorem grade_xor_le (a b : ℕ) :
    Blade.grade m (a ^^^ b) ≤ Blade.grade m a + Blade.grade m b := by
  unfold Blade.grade
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Nat.testBit_xor] at hs ⊢
  cases h1 : a.testBit s <;> cases h2 : b.testBit s <;> simp_all

theorem GradeLE.mono {j k : ℕ} (h : j ≤ k) {x : StructAlg R (Blade.tensor ε)}
    (hx : GradeLE j x) : GradeLE k x := fun a ha => hx a (by omega)

theorem GradeLE.add {k : ℕ} {x y : StructAlg R (Blade.tensor ε)} (hx : GradeLE k x)
    (hy : GradeLE k y) : GradeLE k (x + y) := fun a ha => by
  rw [StructAlg.add_apply, hx a ha, hy a ha, add_zero]

theorem GradeLE.sub {k : ℕ} {x y : StructAlg R (Blade.tensor ε)} (hx : GradeLE k x)
    (hy : GradeLE k y) : GradeLE k (x - y) := fun a ha => by
  rw [StructAlg.sub_apply, hx a ha, hy a ha, sub_zero]

theorem GradeLE.smul {k : ℕ} (r : R) {x : StructAlg R (Blade.tensor ε)} (hx : GradeLE k x) :
    GradeLE k (r • x) := fun a ha => by rw [StructAlg.smul_apply, hx a ha, mul_zero]

theorem GradeLE.mul {i j : ℕ} {x y : StructAlg R (Blade.tensor ε)} (hx : GradeLE i x)
    (hy : GradeLE j y) : GradeLE (i + j) (x * y) := fun c hc => by
  rw [mul_apply_xor]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hle := grade_xor_le (m := m) (a : ℕ) ((a : ℕ) ^^^ (c : ℕ))
  rw [show (a : ℕ) ^^^ ((a : ℕ) ^^^ (c : ℕ)) = c by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]] at hle
  by_cases ha : i < Blade.grade m a
  · rw [hx a ha, mul_zero, zero_mul]
  · rw [hy (xorIdx a c) (by simp only [xorIdx_val]; omega), mul_zero]

theorem gradeLE_smul_one (r : R) : GradeLE 0 (r • (1 : StructAlg R (Blade.tensor ε))) :=
  fun a ha => by
    rw [StructAlg.smul_apply, one_apply, ite_eq_right, mul_zero]
    intro h
    simp [Blade.grade, h] at ha

theorem gradeLE_one : GradeLE 0 (1 : StructAlg R (Blade.tensor ε)) := by
  simpa only [one_smul] using gradeLE_smul_one (ε := ε) (1 : R)

theorem gradeLE_vec (v : Fin m → R) : GradeLE 1 (vec v : StructAlg R (Blade.tensor ε)) :=
  fun a ha => by
    rw [vec_apply]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
    rw [← h, grade_vector] at ha
    exact lt_irrefl _ ha

/-- A product of `n` vectors lies in the span of the blades of grade at most `n`. -/
theorem gradeLE_prod_vec {n : ℕ} (w : Fin n → Fin m → R) :
    GradeLE n (List.ofFn fun i => (vec (w i) : StructAlg R (Blade.tensor ε))).prod := by
  induction n with
  | zero => simpa using gradeLE_one (ε := ε)
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact ((gradeLE_vec _).mul (ih fun i => w i.succ)).mono (by omega)

/-- The square of a vector is a scalar when `2` is invertible. -/
theorem gradeLE_vec_mul_self [Invertible (2 : R)] (u : Fin m → R) :
    GradeLE 0 ((vec u : StructAlg R (Blade.tensor ε)) * vec u) := fun a ha => by
  have h := congrFun (vec_mul_vec_add_vec_mul (ε := ε) u u) a
  have h0 := gradeLE_smul_one (ε := ε) (2 * ∑ i, ε i * u i * u i) a ha
  change ((vec u * vec u : StructAlg R (Blade.tensor ε)) a) +
    ((vec u * vec u : StructAlg R (Blade.tensor ε)) a) = _ at h
  rw [h0, ← two_mul] at h
  have h' := congrArg (⅟2 * ·) h
  simp only [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h'
  exact h'

/-- A vector times a product of vectors containing it lies in grade at most the length minus one,
when `2` is invertible. -/
theorem gradeLE_vec_mul_prod_vec [Invertible (2 : R)] {k : ℕ} (g : Fin k → Fin m → R)
    (i : Fin k) :
    GradeLE (k - 1) ((vec (g i) : StructAlg R (Blade.tensor ε)) *
      (List.ofFn fun j => (vec (g j) : StructAlg R (Blade.tensor ε))).prod) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    by_cases hi : i = 0
    · subst hi
      simpa using (gradeLE_vec_mul_self (ε := ε) (g 0)).mul (gradeLE_prod_vec fun j => g j.succ)
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      have hk : 1 ≤ k := by have := j.2; omega
      have hanti := vec_mul_vec_add_vec_mul (ε := ε) (g j.succ) (g 0)
      rw [← eq_sub_iff_add_eq] at hanti
      rw [hanti, sub_mul, mul_assoc]
      refine GradeLE.sub ?_ ?_
      · have := (gradeLE_smul_one (ε := ε) (2 * ∑ i, ε i * g j.succ i * g 0 i)).mul
          (gradeLE_prod_vec (ε := ε) fun j => g j.succ)
        exact this.mono (by omega)
      · have := (gradeLE_vec (ε := ε) (g 0)).mul (ih (fun j => g j.succ) j)
        exact this.mono (by omega)

/-- A product of `n` vectors two of which are equal lies in grade at most `n - 2`, when `2` is
invertible. -/
theorem gradeLE_prod_vec_of_eq [Invertible (2 : R)] {n : ℕ} (w : Fin n → Fin m → R)
    {x y : Fin n} (hw : w x = w y) (hxy : x < y) :
    GradeLE (n - 2) (List.ofFn fun i => (vec (w i) : StructAlg R (Blade.tensor ε))).prod := by
  induction n with
  | zero => exact x.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    by_cases hx : x = 0
    · subst hx
      obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_lt hxy).symm
      rw [hw]
      have := gradeLE_vec_mul_prod_vec (ε := ε) (fun j => w j.succ) y'
      exact this.mono (by omega)
    · obtain ⟨x', rfl⟩ := Fin.exists_succ_eq.mpr hx
      obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr
        (ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) hxy)).symm
      have h2 : 2 ≤ n := by
        have := Fin.succ_lt_succ_iff.mp hxy
        have := y'.2
        omega
      have := (gradeLE_vec (ε := ε) (w 0)).mul
        (ih (fun j => w j.succ) hw (Fin.succ_lt_succ_iff.mp hxy))
      exact this.mono (by omega)

/-- The index `2^m - 1` of the top blade `e_1 ⋯ e_m`. -/
def topIdx : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) one_pos⟩

theorem grade_topIdx : Blade.grade m (topIdx (m := m) : ℕ) = m := by
  show Blade.grade m (2 ^ m - 1) = m
  unfold Blade.grade
  simp

/-- The top coefficient of the product of `m` vectors, an alternating form when `2` is
invertible. -/
noncomputable def topForm [Invertible (2 : R)] (ε : Fin m → R) :
    (Fin m → R) [⋀^Fin m]→ₗ[R] R where
  toMultilinearMap := (StructAlg.basis.coord topIdx :
      StructAlg R (Blade.tensor ε) →ₗ[R] R).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R m (StructAlg R (Blade.tensor ε))).compLinearMap
      fun _ => vec)
  map_eq_zero_of_eq' w x y hw hxy := by
    show (List.ofFn fun i => (vec (w i) : StructAlg R (Blade.tensor ε))).prod topIdx = 0
    rcases lt_or_gt_of_ne hxy with h | h
    · exact gradeLE_prod_vec_of_eq w hw h topIdx (by rw [grade_topIdx]; have := y.2; omega)
    · exact gradeLE_prod_vec_of_eq w hw.symm h topIdx (by rw [grade_topIdx]; have := x.2; omega)

theorem topForm_apply [Invertible (2 : R)] (w : Fin m → Fin m → R) :
    topForm ε w = (List.ofFn fun i => (vec (w i) : StructAlg R (Blade.tensor ε))).prod topIdx :=
  rfl

theorem sign_two_pow_sub_one (k : ℕ) : Blade.sign ε (2 ^ k - 1) (2 ^ k) = 1 := by
  simp only [Blade.sign, Blade.swaps, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
    decide_eq_true_eq]
  rw [Finset.card_eq_zero.mpr, pow_zero, one_mul]
  · exact Finset.prod_eq_one fun s _ => ite_eq_right (by omega)
  · exact Finset.filter_eq_empty_iff.mpr fun st _ h => by omega

theorem xor_two_pow_sub_one (k : ℕ) : (2 ^ k - 1) ^^^ 2 ^ k = 2 ^ (k + 1) - 1 := by
  refine Nat.eq_of_testBit_eq fun s => ?_
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases h1 : s < k
  · have : k ≠ s := by omega
    simp [h1, this, show s < k + 1 by omega]
  · by_cases h2 : k = s
    · simp [h2]
    · simp [h1, h2, show ¬ s < k + 1 by omega]

/-- The product `e_1 e_2 ⋯ e_m` of the generators in increasing order is the top blade. -/
theorem prod_ofFn_gen :
    (List.ofFn fun i : Fin m => (gen i : StructAlg R (Blade.tensor ε))).prod =
      StructAlg.basis topIdx := by
  have key : ∀ k (hk : k ≤ m),
      (List.ofFn fun i : Fin k => (gen ⟨i, by omega⟩ : StructAlg R (Blade.tensor ε))).prod =
        StructAlg.basis ⟨2 ^ k - 1, by
          have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
          have := Nat.two_pow_pos k
          omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, pow_zero, Nat.sub_self]
      rfl
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      show (List.ofFn fun i : Fin k => (gen ⟨i, by omega⟩ : StructAlg R (Blade.tensor ε))).prod *
        gen ⟨k, by omega⟩ = _
      rw [ih (by omega), gen, basis_mul_basis]
      simp only [Blade.vector]
      rw [sign_two_pow_sub_one, one_smul]
      congr 1
      exact Fin.ext (xor_two_pow_sub_one k)
  exact key m le_rfl

/-- The top coefficient of the product of the columns of `M`, as vectors, is `det M`. -/
theorem topForm_eq_det [Invertible (2 : R)] (M : Matrix (Fin m) (Fin m) R) :
    topForm ε (fun i j => M j i) = M.det := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin m)) (topForm ε)
  have hb : topForm ε (Pi.basisFun R (Fin m)) = 1 := by
    have hv : ∀ i, (vec (Pi.basisFun R (Fin m) i) : StructAlg R (Blade.tensor ε)) = gen i := by
      intro i
      rw [vec_eq_sum]
      simp only [Pi.basisFun_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [topForm_apply]
    simp only [hv, prod_ofFn_gen, StructAlg.basis_apply, ite_true]
  rw [h, hb, one_smul, Module.Basis.det_apply]
  congr 1

/-! ### Commutation signs -/

/-- Exchanging two blades multiplies the sign by `(-1)` for each pair of distinct indices taken
one from each: `(-1)^N(a, c) (-1)^N(c, a) = ∏_{s ≠ t, s ∈ a, t ∈ c} (-1)`. -/
theorem neg_one_pow_swaps_mul_swaps (a c : ℕ) :
    (-1 : R) ^ Blade.swaps m a c * (-1) ^ Blade.swaps m c a =
      ∏ s : Fin m, if a.testBit s then
        ∏ t : Fin m, (if s ≠ t ∧ c.testBit t then -1 else 1) else 1 := by
  simp only [Blade.swaps, Blade.neg_one_pow_card_filter]
  rw [← Fintype.prod_equiv (Equiv.prodComm (Fin m) (Fin m))
    (fun st : Fin m × Fin m => if st.1 < st.2 ∧ a.testBit st.1 ∧ c.testBit st.2 then -1 else 1)
    (fun st : Fin m × Fin m => if st.2 < st.1 ∧ c.testBit st.1 ∧ a.testBit st.2 then (-1 : R)
      else 1) (fun st => by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        and_comm (a := c.testBit _)]),
    ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases ha : a.testBit s
  · simp only [ha, ite_true, true_and]
    refine Finset.prod_congr rfl fun t _ => ?_
    rcases lt_trichotomy t s with h | h | h
    · simp [h, not_lt_of_gt h, ne_of_gt h]
    · subst h; simp
    · simp [h, not_lt_of_gt h, ne_of_lt h]
  · simp [ha]

theorem neg_one_pow_grade_eq_prod (a : ℕ) :
    (-1 : R) ^ Blade.grade m a = ∏ s : Fin m, if a.testBit s then -1 else 1 := by
  simp only [Blade.grade, Blade.neg_one_pow_card_filter]

/-- The top blade commutes with the blades of even grade and anticommutes with the others when
`m` is even: `(-1)^N(a, ⊤) (-1)^N(⊤, a) = ((-1)^(m-1))^|a|`. -/
theorem neg_one_pow_swaps_top (a : ℕ) :
    (-1 : R) ^ Blade.swaps m a (2 ^ m - 1) * (-1) ^ Blade.swaps m (2 ^ m - 1) a =
      ((-1) ^ (m - 1)) ^ Blade.grade m a := by
  rw [neg_one_pow_swaps_mul_swaps]
  have h : ∀ s : Fin m, (∏ t : Fin m, if s ≠ t ∧ (2 ^ m - 1).testBit t then (-1 : R) else 1) =
      (-1) ^ (m - 1) := by
    intro s
    simp only [Nat.testBit_two_pow_sub_one, Fin.is_lt, decide_true, and_true]
    rw [← Blade.neg_one_pow_card_filter]
    congr 1
    rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
      Fintype.card_fin]
  simp only [h, Blade.grade, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

theorem sign_comm_top_of_even {a : ℕ} (ha : Even (Blade.grade m a)) :
    Blade.sign ε a (2 ^ m - 1) = Blade.sign ε (2 ^ m - 1) a := by
  have hε : (∏ s : Fin m, if a.testBit s ∧ (2 ^ m - 1).testBit s then ε s else 1) =
      ∏ s : Fin m, if (2 ^ m - 1).testBit s ∧ a.testBit s then ε s else 1 :=
    Finset.prod_congr rfl fun s _ => by simp only [and_comm]
  have h := neg_one_pow_swaps_top (R := R) (m := m) a
  have h1 : ((-1 : R) ^ (m - 1)) ^ Blade.grade m a = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, Even.neg_one_pow ha, one_pow]
  rw [h1] at h
  have h' : (-1 : R) ^ Blade.swaps m a (2 ^ m - 1) = (-1) ^ Blade.swaps m (2 ^ m - 1) a := by
    calc (-1 : R) ^ Blade.swaps m a (2 ^ m - 1)
        = (-1) ^ Blade.swaps m a (2 ^ m - 1) * ((-1) ^ Blade.swaps m (2 ^ m - 1) a *
            (-1) ^ Blade.swaps m (2 ^ m - 1) a) := by rw [neg_one_pow_mul_self, mul_one]
      _ = (-1) ^ Blade.swaps m (2 ^ m - 1) a := by rw [← mul_assoc, h, one_mul]
  simp only [Blade.sign, h', hε]

/-- Moving a generator `e_i` past the blade `e_b` with `i ∈ b` against the grade involution
changes the sign: `sign(b, i) (-1)^|b| = -sign(i, b)`. -/
theorem sign_vector_comm_of_testBit (b : ℕ) (i : Fin m) (hb : b.testBit i) :
    Blade.sign ε b (Blade.vector m i : ℕ) * (-1) ^ Blade.grade m b =
      -Blade.sign ε (Blade.vector m i : ℕ) b := by
  have hε : (∏ s : Fin m, if b.testBit s ∧ (Blade.vector m i : ℕ).testBit s then ε s else 1) =
      ∏ s : Fin m, if (Blade.vector m i : ℕ).testBit s ∧ b.testBit s then ε s else 1 :=
    Finset.prod_congr rfl fun s _ => by simp only [and_comm]
  have hsw := neg_one_pow_swaps_mul_swaps (R := R) (m := m) b (Blade.vector m i)
  have hin : ∀ s : Fin m, (∏ t : Fin m, if s ≠ t ∧ (Blade.vector m i : ℕ).testBit t then
      (-1 : R) else 1) = if s ≠ i then -1 else 1 := by
    intro s
    simp only [testBit_vector, decide_eq_true_eq]
    rw [Finset.prod_eq_single i (fun t _ ht => by
      simp only [show (i : ℕ) ≠ t from fun h => ht (Fin.ext h.symm), and_false, ↓reduceIte])
      (by simp)]
    simp
  simp only [hin] at hsw
  have hgr : (-1 : R) ^ Blade.grade m b =
      -∏ s : Fin m, if b.testBit s then (if s ≠ i then -1 else 1) else 1 := by
    rw [neg_one_pow_grade_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [hb, ↓reduceIte, ne_eq, not_true_eq_false, neg_mul, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun s hs => ?_
    simp [Finset.ne_of_mem_erase hs]
  rw [← hsw] at hgr
  simp only [Blade.sign, hε, hgr]
  have hsq : (-1 : R) ^ Blade.swaps m b (Blade.vector m i : ℕ) *
      (-1) ^ Blade.swaps m b (Blade.vector m i : ℕ) = 1 := neg_one_pow_mul_self _
  linear_combination -((∏ s : Fin m, if (Blade.vector m i : ℕ).testBit s ∧ b.testBit s then ε s
    else 1) * (-1) ^ Blade.swaps m (Blade.vector m i : ℕ) b) * hsq

/-- The top blade commutes with every element supported on blades of even grade. -/
theorem basis_top_mul_of_even {x : StructAlg R (Blade.tensor ε)}
    (hx : ∀ a : Fin (2 ^ m), Odd (Blade.grade m a) → x a = 0) :
    StructAlg.basis topIdx * x = x * StructAlg.basis topIdx := by
  conv_lhs => rw [← StructAlg.basis.sum_repr x]
  conv_rhs => rw [← StructAlg.basis.sum_repr x]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, basis_mul_basis,
    StructAlg.basis_repr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Nat.even_or_odd (Blade.grade m a) with h | h
  · have hx' : xorIdx topIdx a = xorIdx a topIdx := Fin.ext (by simp only [xorIdx_val,
      Nat.xor_comm])
    rw [hx', show ((topIdx : Fin (2 ^ m)) : ℕ) = 2 ^ m - 1 from rfl, sign_comm_top_of_even h]
  · rw [hx a h, zero_smul, zero_smul]

/-- Conjugating each factor of a product by an invertible element conjugates the product. -/
theorem prod_ofFn_conj {n : ℕ} {x y : StructAlg R (Blade.tensor ε)} (hxy : x * y = 1)
    (hyx : y * x = 1) (g : Fin n → StructAlg R (Blade.tensor ε)) :
    (List.ofFn fun i => x * g i * y).prod = x * (List.ofFn g).prod * y := by
  induction n with
  | zero => simp [hxy]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih fun i => g i.succ]
    calc x * g 0 * y * (x * (List.ofFn fun i => g i.succ).prod * y)
        = x * g 0 * (y * x) * (List.ofFn fun i => g i.succ).prod * y := by noncomm_ring
      _ = _ := by rw [hyx, mul_one, mul_assoc x]

/-! ### The Clifford group conditions -/

theorem basis_mul_apply (j : Fin (2 ^ m)) (x : StructAlg R (Blade.tensor ε)) (c : Fin (2 ^ m)) :
    (StructAlg.basis j * x : StructAlg R (Blade.tensor ε)) c = ∑ b, Blade.tensor ε j b c * x b := by
  rw [StructAlg.mul_apply, Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => by
    rw [StructAlg.basis_apply, ite_eq_right (Ne.symm ha), mul_zero, zero_mul]) (by simp)]
  simp only [StructAlg.basis_apply, ↓reduceIte, mul_one]

theorem isUnit_sign (hε : ∀ i, IsUnit (ε i)) (a b : ℕ) : IsUnit (Blade.sign ε a b) := by
  refine (isUnit_neg_one.pow _).mul (IsUnit.prod_univ_iff.mpr fun s => ?_)
  split_ifs
  · exact hε s
  · exact isUnit_one

theorem grade_xor_cast (a b : ℕ) :
    (Blade.grade m (a ^^^ b) : ZMod 2) = Blade.grade m a + Blade.grade m b := by
  have h : ∀ k, (Blade.grade m k : ZMod 2) = Blade.parity m k := fun k => by
    rw [Blade.grade, Finset.natCast_card_filter, Blade.parity]
  rw [h, h, h, Blade.parity_xor]

/-- The element `x` lies in the Clifford group with norm one: `x x̄ = 1`, and the twisted
conjugation `v ↦ α(x) v x̄` maps every generator to a vector. With evenness these are the equations
of the Spin group. -/
def IsNormOne (x : StructAlg R (Blade.tensor ε)) : Prop :=
  x * conjugation x = 1 ∧ ∀ i, IsVector (gradeInvolution x * gen i * conjugation x)

/-- The element `x` is supported on the blades of even grade. -/
def IsEven (x : StructAlg R (Blade.tensor ε)) : Prop :=
  ∀ a : Fin (2 ^ m), Odd (Blade.grade m a) → x a = 0

/-- The matrix of the twisted conjugation `v ↦ α(x) v x̄` on vectors: its column `i` holds the
coordinates of `α(x) e_i x̄` at the generators. -/
noncomputable def twistedMatrix (x : StructAlg R (Blade.tensor ε)) : Matrix (Fin m) (Fin m) R :=
  fun j i => (gradeInvolution x * gen i * conjugation x : StructAlg R (Blade.tensor ε))
    (Blade.vector m j)

variable {x y : StructAlg R (Blade.tensor ε)}

theorem IsNormOne.conjugation_mul_self (hx : IsNormOne x) : conjugation x * x = 1 := mul_eq_one_comm hx.1

theorem gen_eq_of_twisted (ht : ∀ i, IsVector (gradeInvolution x * gen i * conjugation x))
    (i : Fin m) : gradeInvolution x * gen i * conjugation x = vec fun j => twistedMatrix x j i :=
  (ht i).eq_vec

/-- When the twisted conjugation by `x` maps the generators to vectors, it maps a vector `v` to the
vector with coordinates `M v`, where `M` is the twisted matrix of `x`. -/
theorem mul_vec_mul_of_twisted (ht : ∀ i, IsVector (gradeInvolution x * gen i * conjugation x))
    (v : Fin m → R) :
    gradeInvolution x * vec v * conjugation x = vec (twistedMatrix x *ᵥ v) := by
  rw [vec_eq_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, gen_eq_of_twisted ht, ← map_smul, ← map_sum]
  congr 1
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem IsNormOne.gen_eq (hx : IsNormOne x) (i : Fin m) :
    gradeInvolution x * gen i * conjugation x = vec fun j => twistedMatrix x j i :=
  gen_eq_of_twisted hx.2 i

/-- On a vector `v`, the twisted conjugation by an element of norm one is the vector with
coordinates `M v`, where `M` is its twisted matrix. -/
theorem IsNormOne.mul_vec_mul (hx : IsNormOne x) (v : Fin m → R) :
    gradeInvolution x * vec v * conjugation x = vec (twistedMatrix x *ᵥ v) :=
  mul_vec_mul_of_twisted hx.2 v

theorem isVector_gen (i : Fin m) : IsVector (gen i : StructAlg R (Blade.tensor ε)) := fun a ha => by
  rw [gen, StructAlg.basis_apply, ite_eq_right (ha i)]

theorem gen_eq_vec (i : Fin m) :
    (gen i : StructAlg R (Blade.tensor ε)) = vec (Pi.single i 1) := by
  rw [vec_eq_sum]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem isNormOne_one : IsNormOne (1 : StructAlg R (Blade.tensor ε)) := by
  refine ⟨by rw [conjugation_one, one_mul], fun i => ?_⟩
  rw [gradeInvolution_one, conjugation_one, one_mul, mul_one]
  exact isVector_gen i

theorem twistedMatrix_one : twistedMatrix (1 : StructAlg R (Blade.tensor ε)) = 1 := by
  ext j i
  simp only [twistedMatrix, gradeInvolution_one, conjugation_one, one_mul, mul_one, gen,
    StructAlg.basis_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [Ne.symm h, vector_injective.ne h]

theorem twisted_mul (hx : ∀ i, IsVector (gradeInvolution x * gen i * conjugation x))
    (hy : ∀ i, IsVector (gradeInvolution y * gen i * conjugation y)) (i : Fin m) :
    IsVector (gradeInvolution (x * y) * gen i * conjugation (x * y)) := by
  rw [gradeInvolution_mul, conjugation_mul,
    show gradeInvolution x * gradeInvolution y * gen i * (conjugation y * conjugation x) =
      gradeInvolution x * (gradeInvolution y * gen i * conjugation y) * conjugation x by
        noncomm_ring, gen_eq_of_twisted hy, mul_vec_mul_of_twisted hx]
  exact isVector_vec _

/-- The twisted matrix is multiplicative on the elements whose twisted conjugation maps the
generators to vectors. -/
theorem twistedMatrix_mul_of_twisted
    (hx : ∀ i, IsVector (gradeInvolution x * gen i * conjugation x))
    (hy : ∀ i, IsVector (gradeInvolution y * gen i * conjugation y)) :
    twistedMatrix (x * y) = twistedMatrix x * twistedMatrix y := by
  ext j i
  have h : gradeInvolution (x * y) * gen i * conjugation (x * y) =
      vec (twistedMatrix x *ᵥ fun k => twistedMatrix y k i) := by
    rw [gradeInvolution_mul, conjugation_mul,
      show gradeInvolution x * gradeInvolution y * gen i * (conjugation y * conjugation x) =
        gradeInvolution x * (gradeInvolution y * gen i * conjugation y) * conjugation x by
          noncomm_ring, gen_eq_of_twisted hy, mul_vec_mul_of_twisted hx]
  change (gradeInvolution (x * y) * gen i * conjugation (x * y) : StructAlg R (Blade.tensor ε))
    (Blade.vector m j) = _
  rw [h, vec_apply_vector]
  rfl

/-- When the twisted conjugation by `x` maps the generators to vectors, it is also
`v ↦ x v α(x̄)` on vectors. -/
theorem mul_vec_mul_of_twisted' (ht : ∀ i, IsVector (gradeInvolution x * gen i * conjugation x))
    (v : Fin m → R) :
    gradeInvolution x * vec v * conjugation x = x * vec v * gradeInvolution (conjugation x) := by
  have h := congrArg gradeInvolution (mul_vec_mul_of_twisted ht v)
  rw [gradeInvolution_mul, gradeInvolution_mul, gradeInvolution_gradeInvolution,
    gradeInvolution_vec, gradeInvolution_vec, ← mul_vec_mul_of_twisted ht v] at h
  rw [mul_neg, neg_mul] at h
  exact (neg_inj.mp h).symm

theorem IsNormOne.mul (hx : IsNormOne x) (hy : IsNormOne y) : IsNormOne (x * y) :=
  ⟨by rw [conjugation_mul, mul_assoc, ← mul_assoc y, hy.1, one_mul, hx.1], twisted_mul hx.2 hy.2⟩

theorem IsNormOne.twistedMatrix_mul (hx : IsNormOne x) (hy : IsNormOne y) :
    twistedMatrix (x * y) = twistedMatrix x * twistedMatrix y :=
  twistedMatrix_mul_of_twisted hx.2 hy.2

/-- The twisted conjugation by an element of norm one is also `v ↦ x v α(x̄)`. -/
theorem IsNormOne.mul_vec_mul' (hx : IsNormOne x) (v : Fin m → R) :
    gradeInvolution x * vec v * conjugation x = x * vec v * gradeInvolution (conjugation x) :=
  mul_vec_mul_of_twisted' hx.2 v

/-- The scalar multiples of the identity determine the scalar. -/
theorem smul_one_injective {a b : R} (h : a • (1 : StructAlg R (Blade.tensor ε)) = b • 1) :
    a = b := by
  have e := congrFun h ⟨0, Nat.two_pow_pos m⟩
  simpa only [StructAlg.smul_apply, one_apply, ↓reduceIte, mul_one] using e

/-- The twisted conjugation by an element of norm one preserves the bilinear form:
`α(x) (uw + wu) x̄ = uw + wu` read on the twisted images. -/
theorem IsNormOne.twice_form (hx : IsNormOne x) (u w : Fin m → R) :
    2 * ∑ i, ε i * (twistedMatrix x *ᵥ u) i * (twistedMatrix x *ᵥ w) i =
      2 * ∑ i, ε i * u i * w i := by
  set M := twistedMatrix x
  refine smul_one_injective (ε := ε) ?_
  have e : ∀ a b : Fin m → R, (gradeInvolution x * vec a * conjugation x) *
      (x * vec b * gradeInvolution (conjugation x)) =
        gradeInvolution x * (vec a * vec b) * gradeInvolution (conjugation x) := by
    intro a b
    rw [show (gradeInvolution x * vec a * conjugation x) *
        (x * vec b * gradeInvolution (conjugation x)) =
        gradeInvolution x * vec a * (conjugation x * x) * vec b *
          gradeInvolution (conjugation x) by noncomm_ring, hx.conjugation_mul_self, mul_one]
    noncomm_ring
  calc (2 * ∑ i, ε i * (M *ᵥ u) i * (M *ᵥ w) i) • (1 : StructAlg R (Blade.tensor ε))
      = vec (M *ᵥ u) * vec (M *ᵥ w) + vec (M *ᵥ w) * vec (M *ᵥ u) :=
        (vec_mul_vec_add_vec_mul _ _).symm
    _ = (gradeInvolution x * vec u * conjugation x) *
          (x * vec w * gradeInvolution (conjugation x)) +
        (gradeInvolution x * vec w * conjugation x) *
          (x * vec u * gradeInvolution (conjugation x)) := by
        rw [← hx.mul_vec_mul' w, ← hx.mul_vec_mul' u, hx.mul_vec_mul u, hx.mul_vec_mul w]
    _ = gradeInvolution x * (vec u * vec w + vec w * vec u) * gradeInvolution (conjugation x) := by
        rw [e, e]
        noncomm_ring
    _ = (2 * ∑ i, ε i * u i * w i) • (gradeInvolution x * gradeInvolution (conjugation x)) := by
        rw [vec_mul_vec_add_vec_mul, mul_smul_comm, mul_one, smul_mul_assoc]
    _ = (2 * ∑ i, ε i * u i * w i) • 1 := by
        rw [← gradeInvolution_mul, hx.1, gradeInvolution_one]

/-- The twisted matrix of an element of norm one preserves the form `∑ ε_i v_i w_i`:
`Mᵀ diag(ε) M = diag(ε)`, when `2` is invertible. -/
theorem IsNormOne.isometry [Invertible (2 : R)] (hx : IsNormOne x) :
    (twistedMatrix x)ᵀ * Matrix.diagonal ε * twistedMatrix x = Matrix.diagonal ε := by
  ext a b
  have h := hx.twice_form (Pi.single a 1) (Pi.single b 1)
  have h' := congrArg (⅟2 * ·) h
  simp only [← mul_assoc, invOf_mul_self, one_mul] at h'
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h'
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h'
  have hc : ∀ c i, (twistedMatrix x).col c i = twistedMatrix x i c := fun _ _ => rfl
  simp only [hc] at h'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [show (if a = b then ε a else 0) = if b = a then ε b else 0 by
    by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab], ← h']
  exact Finset.sum_congr rfl fun j _ => by ring

/-- An element of norm one has a twisted matrix with an explicit inverse
`diag(ε)⁻¹ Mᵀ diag(ε)`, when `2` and the coefficients `ε_i` are invertible. -/
theorem IsNormOne.inverse_mul [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsNormOne x) :
    (Matrix.diagonal (fun i => (↑((hε i).unit⁻¹) : R)) * (twistedMatrix x)ᵀ *
      Matrix.diagonal ε) * twistedMatrix x = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (twistedMatrix x)ᵀ, hx.isometry,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact (hε i).val_inv_mul

/-- The conjugate `x̄ = x⁻¹` of an element of norm one has norm one, when `2` and the
coefficients `ε_i` are invertible. -/
theorem IsNormOne.conjugation [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsNormOne x) :
    IsNormOne (conjugation x) := by
  refine ⟨by rw [conjugation_conjugation]; exact hx.conjugation_mul_self, fun i => ?_⟩
  set M := twistedMatrix x
  set N := Matrix.diagonal (fun i => (↑((hε i).unit⁻¹) : R)) * Mᵀ * Matrix.diagonal ε
  have hNM : N * M = 1 := hx.inverse_mul hε
  have hMN : M * N = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hNM
  have hgen : (gen i : StructAlg R (Blade.tensor ε)) =
      gradeInvolution x * vec (N *ᵥ Pi.single i 1) * Clifford.conjugation x := by
    rw [hx.mul_vec_mul, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, ← gen_eq_vec]
  rw [conjugation_conjugation, hgen,
    show gradeInvolution (Clifford.conjugation x) * (gradeInvolution x *
        vec (N *ᵥ Pi.single i 1) * Clifford.conjugation x) * x =
      gradeInvolution (Clifford.conjugation x) * gradeInvolution x *
        vec (N *ᵥ Pi.single i 1) * (Clifford.conjugation x * x) by noncomm_ring,
    ← gradeInvolution_mul, hx.conjugation_mul_self, gradeInvolution_one, one_mul, mul_one]
  exact isVector_vec _

theorem isEven_one : IsEven (1 : StructAlg R (Blade.tensor ε)) := fun a ha => by
  rw [one_apply, ite_eq_right]
  intro h
  simp [Blade.grade, h] at ha

theorem IsEven.mul (hx : IsEven x) (hy : IsEven y) : IsEven (x * y) := fun c hc => by
  rw [mul_apply_xor]
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases Nat.even_or_odd (Blade.grade m a) with ha | ha
  · have h := grade_xor_cast (m := m) (a : ℕ) ((a : ℕ) ^^^ (c : ℕ))
    rw [show (a : ℕ) ^^^ ((a : ℕ) ^^^ (c : ℕ)) = c by
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor], (ZMod.natCast_eq_one_iff_odd).mpr hc,
      (ZMod.natCast_eq_zero_iff_even).mpr ha, zero_add] at h
    rw [hy (xorIdx a c) (ZMod.natCast_eq_one_iff_odd.mp h.symm), mul_zero]
  · rw [hx a ha, mul_zero, zero_mul]

theorem IsEven.conjugation (hx : IsEven x) : IsEven (Clifford.conjugation x) := fun a ha => by
  rw [conjugation_apply, hx a ha, mul_zero]

theorem IsEven.gradeInvolution_eq (hx : IsEven x) : gradeInvolution x = x :=
  StructAlg.ext fun a => by
    rw [gradeInvolution_apply]
    rcases Nat.even_or_odd (Blade.grade m a) with h | h
    · rw [Even.neg_one_pow h, one_mul]
    · rw [hx a h, mul_zero]

/-- An even element of norm one has a twisted matrix of determinant `1`, when `2` is
invertible: the twisted images of `e_1, …, e_m` multiply to `x e_1 ⋯ e_m x̄`, which is the top
blade because it commutes with even elements. -/
theorem IsNormOne.det_eq_one [Invertible (2 : R)] (hx : IsNormOne x) (he : IsEven x) :
    (twistedMatrix x).det = 1 := by
  rw [← topForm_eq_det (ε := ε), topForm_apply]
  have hcol : ∀ i, (vec fun j => twistedMatrix x j i : StructAlg R (Blade.tensor ε)) =
      x * gen i * Clifford.conjugation x := fun i => by
    rw [← hx.gen_eq, he.gradeInvolution_eq]
  simp only [hcol]
  rw [prod_ofFn_conj hx.1 hx.conjugation_mul_self, prod_ofFn_gen, ← basis_top_mul_of_even he,
    mul_assoc, hx.1, mul_one, StructAlg.basis_apply]
  exact ite_eq_left rfl

/-- An element `x` with `α(x) e_i = e_i x` for every generator `e_i` is a scalar, when `2` and the
coefficients `ε_i` are invertible. -/
theorem eq_smul_one_of_gradeInvolution_mul_gen [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i))
    (hcomm : ∀ i, gradeInvolution x * gen i = gen i * x) : x = x ⟨0, Nat.two_pow_pos m⟩ • 1 := by
  refine StructAlg.ext fun b => ?_
  rw [StructAlg.smul_apply, one_apply]
  by_cases hb : (b : ℕ) = 0
  · have hb' : b = ⟨0, Nat.two_pow_pos m⟩ := Fin.ext hb
    subst hb'
    simp
  · rw [ite_eq_right hb, mul_zero]
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hb
    have him : i < m := by
      by_contra h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2
        (Nat.pow_le_pow_right two_pos (not_lt.mp h)))] at hi
      exact absurd hi (by simp)
    have e := congrFun (hcomm ⟨i, him⟩) (xorIdx b (Blade.vector m ⟨i, him⟩))
    change (gradeInvolution x * StructAlg.basis (Blade.vector m ⟨i, him⟩) :
        StructAlg R (Blade.tensor ε)) _ =
      (StructAlg.basis (Blade.vector m ⟨i, him⟩) * x : StructAlg R (Blade.tensor ε)) _ at e
    rw [mul_basis_apply, basis_mul_apply, Finset.sum_eq_single b, Finset.sum_eq_single b] at e
    · simp only [Blade.tensor, xorIdx_val, Nat.xor_comm (Blade.vector m ⟨i, him⟩ : ℕ),
        ↓reduceIte, gradeInvolution_apply] at e
      have hs := sign_vector_comm_of_testBit (ε := ε) (b : ℕ) ⟨i, him⟩ hi
      have hu := isUnit_sign hε (Blade.vector m ⟨i, him⟩ : ℕ) (b : ℕ)
      have h2 : (2 : R) * Blade.sign ε (Blade.vector m ⟨i, him⟩ : ℕ) b * x b = 0 := by
        linear_combination -e + x b * hs
      have h3 := congrArg (⅟2 * ·) h2
      simp only [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h3
      exact (hu.mul_right_eq_zero).mp h3
    · intro c _ hc
      simp only [Blade.tensor]
      split_ifs with h
      · exfalso
        apply hc
        apply Fin.ext
        simp only [xorIdx_val] at h
        calc (c : ℕ) = (Blade.vector m ⟨i, him⟩ : ℕ) ^^^ ((Blade.vector m ⟨i, him⟩ : ℕ) ^^^ c) := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          _ = (Blade.vector m ⟨i, him⟩ : ℕ) ^^^ ((b : ℕ) ^^^ (Blade.vector m ⟨i, him⟩ : ℕ)) := by
              rw [h]
          _ = b := by rw [Nat.xor_comm (b : ℕ), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · rw [zero_mul]
    · simp
    · intro c _ hc
      simp only [Blade.tensor]
      split_ifs with h
      · exfalso
        apply hc
        apply Fin.ext
        simp only [xorIdx_val] at h
        calc (c : ℕ) = ((c : ℕ) ^^^ (Blade.vector m ⟨i, him⟩ : ℕ)) ^^^ (Blade.vector m ⟨i, him⟩ : ℕ) := by
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          _ = ((b : ℕ) ^^^ (Blade.vector m ⟨i, him⟩ : ℕ)) ^^^ (Blade.vector m ⟨i, him⟩ : ℕ) := by
              rw [h]
          _ = b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rw [zero_mul]
    · simp

/-- An element of norm one with trivial twisted matrix is a scalar, when `2` and the
coefficients `ε_i` are invertible. -/
theorem IsNormOne.eq_smul_one [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsNormOne x)
    (h1 : twistedMatrix x = 1) : x = x ⟨0, Nat.two_pow_pos m⟩ • 1 := by
  refine eq_smul_one_of_gradeInvolution_mul_gen hε fun i => ?_
  have h := hx.gen_eq i
  have hv : (vec fun j => twistedMatrix x j i : StructAlg R (Blade.tensor ε)) = gen i := by
    rw [gen_eq_vec, h1]
    congr 1
    funext j
    simp only [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hv] at h
  calc gradeInvolution x * gen i
      = gradeInvolution x * gen i * (Clifford.conjugation x * x) := by
        rw [hx.conjugation_mul_self, mul_one]
    _ = (gradeInvolution x * gen i * Clifford.conjugation x) * x := by noncomm_ring
    _ = gen i * x := by rw [h]

theorem IsNormOne.mul_self_zero [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsNormOne x)
    (h1 : twistedMatrix x = 1) :
    x ⟨0, Nat.two_pow_pos m⟩ * x ⟨0, Nat.two_pow_pos m⟩ = 1 := by
  have h := hx.1
  rw [hx.eq_smul_one hε h1, map_smul, conjugation_one, smul_mul_smul_comm, mul_one] at h
  exact smul_one_injective (ε := ε) (h.trans (one_smul R 1).symm)

theorem isNormOne_smul_one {c : R} (hc : c * c = 1) :
    IsNormOne (c • (1 : StructAlg R (Blade.tensor ε))) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [map_smul, conjugation_one, smul_mul_smul_comm, mul_one, hc, one_smul]
  · rw [map_smul, map_smul, gradeInvolution_one, conjugation_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul, hc, one_smul]
    exact isVector_gen i

theorem twistedMatrix_smul_one {c : R} (hc : c * c = 1) :
    twistedMatrix (c • (1 : StructAlg R (Blade.tensor ε))) = 1 := by
  ext j i
  simp only [twistedMatrix, map_smul, gradeInvolution_one, conjugation_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_smul, hc, one_smul]
  rw [← twistedMatrix_one (ε := ε)]
  simp only [twistedMatrix, gradeInvolution_one, conjugation_one, one_mul, mul_one]

/-! ### Vectors -/

theorem swaps_vector_self (i : Fin m) :
    Blade.swaps m (Blade.vector m i : ℕ) (Blade.vector m i : ℕ) = 0 := by
  simp only [Blade.swaps, testBit_vector, decide_eq_true_eq]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨s, t⟩ _ ⟨hst, h1, h2⟩
  rw [Fin.lt_def] at hst
  omega

/-- The Clifford conjugation negates the generators. -/
theorem conjugation_gen (i : Fin m) :
    conjugation (gen i : StructAlg R (Blade.tensor ε)) = -gen i :=
  StructAlg.ext fun a => by
    rw [conjugation_apply, StructAlg.neg_apply, gen, StructAlg.basis_apply]
    split_ifs with h
    · subst h
      rw [grade_vector, swaps_vector_self]
      ring
    · rw [mul_zero, neg_zero]

/-- The Clifford conjugation negates the vectors. -/
theorem conjugation_vec (v : Fin m → R) :
    conjugation (vec v : StructAlg R (Blade.tensor ε)) = -vec v := by
  rw [vec_eq_sum, map_sum, ← Finset.sum_neg_distrib]
  simp only [map_smul, conjugation_gen, smul_neg]

/-- The quadratic form `Q(v) := ∑ ε_i v_i²`. -/
def quadForm (ε : Fin m → R) (v : Fin m → R) : R := ∑ i, ε i * v i * v i

/-- A vector squares to its quadratic form, `v² = Q(v)`, when `2` is invertible. -/
theorem vec_mul_self [Invertible (2 : R)] (v : Fin m → R) :
    (vec v * vec v : StructAlg R (Blade.tensor ε)) = quadForm ε v • 1 := by
  have h := vec_mul_vec_add_vec_mul (ε := ε) v v
  rw [← two_smul R (vec v * vec v)] at h
  calc (vec v * vec v : StructAlg R (Blade.tensor ε))
      = ((⅟2 : R) * (2 : R)) • (vec v * vec v) := by rw [invOf_mul_self, one_smul]
    _ = (⅟2 : R) • ((2 * ∑ i, ε i * v i * v i) • 1) := by rw [mul_smul, h]
    _ = quadForm ε v • 1 := by rw [smul_smul, ← mul_assoc, invOf_mul_self, one_mul, quadForm]

/-- The product `u w u` of vectors is the vector `2 B(u, w) u - Q(u) w`, when `2` is invertible. -/
theorem vec_mul_vec_mul_vec [Invertible (2 : R)] (u w : Fin m → R) :
    (vec u * vec w * vec u : StructAlg R (Blade.tensor ε)) =
      vec ((2 * ∑ i, ε i * u i * w i) • u - quadForm ε u • w) := by
  have h := vec_mul_vec_add_vec_mul (ε := ε) u w
  calc (vec u * vec w * vec u : StructAlg R (Blade.tensor ε))
      = (vec u * vec w + vec w * vec u) * vec u - vec w * (vec u * vec u) := by noncomm_ring
    _ = _ := by
      rw [h, vec_mul_self, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_sub, map_smul,
        map_smul]

/-! ### The Pin group -/

/-- The element `x` satisfies the equations of the Pin group: `x x̄ = c` for a scalar `c` with
`c² = 1`, and the twisted conjugation `v ↦ α(x) v x̄` maps every generator to a vector. -/
def IsPin (x : StructAlg R (Blade.tensor ε)) : Prop :=
  (∃ c : R, c * c = 1 ∧ x * conjugation x = c • 1) ∧
    ∀ i, IsVector (gradeInvolution x * gen i * conjugation x)

/-- The norm `N(x)`, the coordinate of `x x̄` at `e_∅`. -/
noncomputable def pinNorm (x : StructAlg R (Blade.tensor ε)) : R :=
  (x * conjugation x) ⟨0, Nat.two_pow_pos m⟩

private theorem smul_one_apply_zero (c : R) :
    (c • (1 : StructAlg R (Blade.tensor ε))) ⟨0, Nat.two_pow_pos m⟩ = c := by
  simp only [StructAlg.smul_apply, one_apply, ↓reduceIte, mul_one]

theorem IsPin.mul_conjugation_self (hx : IsPin x) : x * conjugation x = pinNorm x • 1 := by
  obtain ⟨c, -, hc⟩ := hx.1
  rw [pinNorm, hc, smul_one_apply_zero]

theorem IsPin.pinNorm_mul_self (hx : IsPin x) : pinNorm x * pinNorm x = 1 := by
  obtain ⟨c, hc1, hc⟩ := hx.1
  rw [pinNorm, hc, smul_one_apply_zero, hc1]

theorem IsPin.conjugation_mul_self (hx : IsPin x) : conjugation x * x = pinNorm x • 1 := by
  have h1 : x * (pinNorm x • conjugation x) = 1 := by
    rw [mul_smul_comm, hx.mul_conjugation_self, smul_smul, hx.pinNorm_mul_self, one_smul]
  have h2 := mul_eq_one_comm h1
  calc conjugation x * x = (pinNorm x * pinNorm x) • (conjugation x * x) := by
        rw [hx.pinNorm_mul_self, one_smul]
    _ = pinNorm x • ((pinNorm x • conjugation x) * x) := by rw [smul_mul_assoc, smul_smul]
    _ = pinNorm x • 1 := by rw [h2]

/-- The elements of norm one lie in the Pin group. -/
theorem IsNormOne.isPin (hx : IsNormOne x) : IsPin x :=
  ⟨⟨1, one_mul 1, by rw [hx.1, one_smul]⟩, hx.2⟩

theorem IsNormOne.pinNorm_eq_one (hx : IsNormOne x) : pinNorm x = 1 := by
  rw [pinNorm, hx.1, one_apply]
  rfl

theorem isPin_one : IsPin (1 : StructAlg R (Blade.tensor ε)) := isNormOne_one.isPin

theorem pinNorm_one : pinNorm (1 : StructAlg R (Blade.tensor ε)) = 1 :=
  isNormOne_one.pinNorm_eq_one

theorem IsPin.mul_mul_conjugation (hx : IsPin x) (hy : IsPin y) :
    x * y * conjugation (x * y) = (pinNorm x * pinNorm y) • 1 := by
  rw [conjugation_mul, show x * y * (conjugation y * conjugation x) =
      x * (y * conjugation y) * conjugation x by noncomm_ring, hy.mul_conjugation_self, mul_smul_comm,
    mul_one, smul_mul_assoc, hx.mul_conjugation_self, smul_smul, mul_comm (pinNorm y)]

/-- The norm is multiplicative on the Pin group. -/
theorem IsPin.pinNorm_mul (hx : IsPin x) (hy : IsPin y) :
    pinNorm (x * y) = pinNorm x * pinNorm y := by
  rw [pinNorm, hx.mul_mul_conjugation hy, smul_one_apply_zero]

theorem IsPin.mul (hx : IsPin x) (hy : IsPin y) : IsPin (x * y) := by
  refine ⟨⟨pinNorm x * pinNorm y, ?_, hx.mul_mul_conjugation hy⟩, twisted_mul hx.2 hy.2⟩
  calc pinNorm x * pinNorm y * (pinNorm x * pinNorm y) =
      (pinNorm x * pinNorm x) * (pinNorm y * pinNorm y) := by ring
    _ = 1 := by rw [hx.pinNorm_mul_self, hy.pinNorm_mul_self, one_mul]

/-- The twisted conjugation by an element of the Pin group preserves the bilinear form:
`α(x) (uw + wu) x̄ = uw + wu` read on the twisted images. -/
theorem IsPin.twice_form (hx : IsPin x) (u w : Fin m → R) :
    2 * ∑ i, ε i * (twistedMatrix x *ᵥ u) i * (twistedMatrix x *ᵥ w) i =
      2 * ∑ i, ε i * u i * w i := by
  set M := twistedMatrix x
  refine smul_one_injective (ε := ε) ?_
  have e : ∀ a b : Fin m → R, (gradeInvolution x * vec a * conjugation x) *
      (x * vec b * gradeInvolution (conjugation x)) =
        pinNorm x • (gradeInvolution x * (vec a * vec b) * gradeInvolution (conjugation x)) := by
    intro a b
    rw [show (gradeInvolution x * vec a * conjugation x) *
        (x * vec b * gradeInvolution (conjugation x)) =
        gradeInvolution x * vec a * (conjugation x * x) * vec b *
          gradeInvolution (conjugation x) by noncomm_ring, hx.conjugation_mul_self]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  calc (2 * ∑ i, ε i * (M *ᵥ u) i * (M *ᵥ w) i) • (1 : StructAlg R (Blade.tensor ε))
      = vec (M *ᵥ u) * vec (M *ᵥ w) + vec (M *ᵥ w) * vec (M *ᵥ u) :=
        (vec_mul_vec_add_vec_mul _ _).symm
    _ = (gradeInvolution x * vec u * conjugation x) *
          (x * vec w * gradeInvolution (conjugation x)) +
        (gradeInvolution x * vec w * conjugation x) *
          (x * vec u * gradeInvolution (conjugation x)) := by
        rw [← mul_vec_mul_of_twisted' hx.2 w, ← mul_vec_mul_of_twisted' hx.2 u,
          mul_vec_mul_of_twisted hx.2 u, mul_vec_mul_of_twisted hx.2 w]
    _ = pinNorm x • (gradeInvolution x * (vec u * vec w + vec w * vec u) *
          gradeInvolution (conjugation x)) := by
        rw [e, e, ← smul_add]
        noncomm_ring
    _ = (pinNorm x * (2 * ∑ i, ε i * u i * w i)) •
          (gradeInvolution x * gradeInvolution (conjugation x)) := by
        rw [vec_mul_vec_add_vec_mul, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul]
    _ = (2 * ∑ i, ε i * u i * w i) • 1 := by
        rw [← gradeInvolution_mul, hx.mul_conjugation_self, map_smul, gradeInvolution_one,
          smul_smul, show pinNorm x * (2 * ∑ i, ε i * u i * w i) * pinNorm x =
            (pinNorm x * pinNorm x) * (2 * ∑ i, ε i * u i * w i) by ring,
          hx.pinNorm_mul_self, one_mul]

/-- The twisted matrix of an element of the Pin group preserves the form `∑ ε_i v_i w_i`:
`Mᵀ diag(ε) M = diag(ε)`, when `2` is invertible. -/
theorem IsPin.isometry [Invertible (2 : R)] (hx : IsPin x) :
    (twistedMatrix x)ᵀ * Matrix.diagonal ε * twistedMatrix x = Matrix.diagonal ε := by
  ext a b
  have h := hx.twice_form (Pi.single a 1) (Pi.single b 1)
  have h' := congrArg (⅟2 * ·) h
  simp only [← mul_assoc, invOf_mul_self, one_mul] at h'
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h'
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h'
  have hc : ∀ c i, (twistedMatrix x).col c i = twistedMatrix x i c := fun _ _ => rfl
  simp only [hc] at h'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [show (if a = b then ε a else 0) = if b = a then ε b else 0 by
    by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab], ← h']
  exact Finset.sum_congr rfl fun j _ => by ring

/-- An element of the Pin group has a twisted matrix with the inverse `diag(ε)⁻¹ Mᵀ diag(ε)`,
when `2` and the coefficients `ε_i` are invertible. -/
theorem IsPin.inverse_mul [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsPin x) :
    (Matrix.diagonal (fun i => (↑((hε i).unit⁻¹) : R)) * (twistedMatrix x)ᵀ *
      Matrix.diagonal ε) * twistedMatrix x = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (twistedMatrix x)ᵀ, hx.isometry,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact (hε i).val_inv_mul

/-- The inverse `N(x) x̄` of an element `x` of the Pin group lies in the Pin group, when `2` and
the coefficients `ε_i` are invertible. -/
theorem IsPin.pinNorm_smul_conjugation [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i))
    (hx : IsPin x) : IsPin (pinNorm x • conjugation x) := by
  refine ⟨⟨pinNorm x, hx.pinNorm_mul_self, ?_⟩, fun i => ?_⟩
  · rw [map_smul, conjugation_conjugation, smul_mul_smul_comm, hx.conjugation_mul_self,
      hx.pinNorm_mul_self, one_smul]
  set M := twistedMatrix x
  set N := Matrix.diagonal (fun i => (↑((hε i).unit⁻¹) : R)) * Mᵀ * Matrix.diagonal ε
  have hNM : N * M = 1 := hx.inverse_mul hε
  have hMN : M * N = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hNM
  have hgen : (gen i : StructAlg R (Blade.tensor ε)) =
      gradeInvolution x * vec (N *ᵥ Pi.single i 1) * Clifford.conjugation x := by
    rw [mul_vec_mul_of_twisted hx.2, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, ← gen_eq_vec]
  rw [map_smul, map_smul, conjugation_conjugation, hgen,
    show (pinNorm x • gradeInvolution (Clifford.conjugation x)) * (gradeInvolution x *
        vec (N *ᵥ Pi.single i 1) * Clifford.conjugation x) * (pinNorm x • x) =
      (pinNorm x * pinNorm x) • (gradeInvolution (Clifford.conjugation x * x) *
        vec (N *ᵥ Pi.single i 1) * (Clifford.conjugation x * x)) by
      rw [gradeInvolution_mul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc],
    hx.pinNorm_mul_self, one_smul, hx.conjugation_mul_self, map_smul, gradeInvolution_one,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, hx.pinNorm_mul_self, one_smul]
  exact isVector_vec _

/-- An element of the Pin group whose twisted matrix times its norm is trivial is a scalar,
when `2` and the coefficients `ε_i` are invertible. -/
theorem IsPin.eq_smul_one [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i)) (hx : IsPin x)
    (h1 : pinNorm x • twistedMatrix x = 1) : x = x ⟨0, Nat.two_pow_pos m⟩ • 1 := by
  refine eq_smul_one_of_gradeInvolution_mul_gen hε fun i => ?_
  have hT : twistedMatrix x = pinNorm x • 1 := by
    calc twistedMatrix x = (pinNorm x * pinNorm x) • twistedMatrix x := by
          rw [hx.pinNorm_mul_self, one_smul]
      _ = pinNorm x • 1 := by rw [← smul_smul, h1]
  have h := gen_eq_of_twisted hx.2 i
  have hv : (vec fun j => twistedMatrix x j i : StructAlg R (Blade.tensor ε)) =
      pinNorm x • gen i := by
    rw [gen_eq_vec, ← map_smul, hT]
    congr 1
    funext j
    simp only [Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      eq_comm]
  rw [hv] at h
  calc gradeInvolution x * gen i
      = (pinNorm x * pinNorm x) • (gradeInvolution x * gen i) := by
        rw [hx.pinNorm_mul_self, one_smul]
    _ = pinNorm x • (gradeInvolution x * gen i * (Clifford.conjugation x * x)) := by
        rw [hx.conjugation_mul_self, mul_smul_comm, mul_one, smul_smul]
    _ = pinNorm x • ((gradeInvolution x * gen i * Clifford.conjugation x) * x) := by
        rw [← mul_assoc (gradeInvolution x * gen i)]
    _ = gen i * x := by rw [h, smul_mul_assoc, smul_smul, hx.pinNorm_mul_self, one_smul]

theorem pinNorm_smul_one (a : R) :
    pinNorm (a • (1 : StructAlg R (Blade.tensor ε))) = a * a := by
  rw [pinNorm, map_smul, conjugation_one, smul_mul_smul_comm, mul_one, smul_one_apply_zero]

theorem twistedMatrix_smul_one' (a : R) :
    twistedMatrix (a • (1 : StructAlg R (Blade.tensor ε))) = (a * a) • 1 := by
  ext j i
  have h : (gradeInvolution (a • 1) * gen i * conjugation (a • 1) :
      StructAlg R (Blade.tensor ε)) = (a * a) • gen i := by
    rw [map_smul, map_smul, gradeInvolution_one, conjugation_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  change (gradeInvolution (a • 1) * gen i * conjugation (a • 1) :
    StructAlg R (Blade.tensor ε)) (Blade.vector m j) = ((a * a) • (1 : Matrix (Fin m) (Fin m) R)) j i
  rw [h, StructAlg.smul_apply, Matrix.smul_apply, gen, StructAlg.basis_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Ne.symm hij, vector_injective.ne hij]

/-- A scalar `a` with `a⁴ = 1` lies in the Pin group. -/
theorem isPin_smul_one {a : R} (ha : a * a * (a * a) = 1) :
    IsPin (a • (1 : StructAlg R (Blade.tensor ε))) := by
  refine ⟨⟨a * a, ha, ?_⟩, fun i => ?_⟩
  · rw [map_smul, conjugation_one, smul_mul_smul_comm, mul_one]
  · rw [map_smul, map_smul, gradeInvolution_one, conjugation_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul]
    intro b hb
    rw [StructAlg.smul_apply, isVector_gen i b hb, mul_zero]

/-- A vector `v` with `Q(v)² = 1` lies in the Pin group, with norm `-Q(v)`, when `2` is
invertible. -/
theorem isPin_vec [Invertible (2 : R)] {v : Fin m → R} (hv : quadForm ε v * quadForm ε v = 1) :
    IsPin (vec v : StructAlg R (Blade.tensor ε)) := by
  refine ⟨⟨-quadForm ε v, by rw [neg_mul_neg, hv], ?_⟩, fun i => ?_⟩
  · rw [conjugation_vec, mul_neg, vec_mul_self, neg_smul]
  · rw [gradeInvolution_vec, conjugation_vec, gen_eq_vec, neg_mul, neg_mul, mul_neg, neg_neg,
      vec_mul_vec_mul_vec]
    exact isVector_vec _

theorem pinNorm_vec [Invertible (2 : R)] (v : Fin m → R) :
    pinNorm (vec v : StructAlg R (Blade.tensor ε)) = -quadForm ε v := by
  rw [pinNorm, conjugation_vec, mul_neg, vec_mul_self, StructAlg.neg_apply, smul_one_apply_zero]

/-- The twisted adjoint action of a vector `v` with `Q(v)² = 1` is the reflection
`w ↦ w - 2 Q(v) B(v, w) v` in the hyperplane orthogonal to `v`, when `2` is invertible. -/
theorem pinNorm_smul_twistedMatrix_vec [Invertible (2 : R)] {v : Fin m → R}
    (hv : quadForm ε v * quadForm ε v = 1) :
    pinNorm (vec v : StructAlg R (Blade.tensor ε)) • twistedMatrix (vec v : StructAlg R
      (Blade.tensor ε)) = 1 - (2 * quadForm ε v) • Matrix.vecMulVec v (fun i => ε i * v i) := by
  ext j i
  have h : (gradeInvolution (vec v) * gen i * conjugation (vec v) : StructAlg R (Blade.tensor ε))
      = vec ((2 * ∑ k, ε k * v k * (Pi.single i (1 : R) : Fin m → R) k) • v -
          quadForm ε v • (Pi.single i (1 : R) : Fin m → R)) := by
    rw [gradeInvolution_vec, conjugation_vec, gen_eq_vec, neg_mul, neg_mul, mul_neg, neg_neg,
      vec_mul_vec_mul_vec]
  rw [pinNorm_vec, Matrix.smul_apply, twistedMatrix, h, vec_apply_vector]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply]
  split_ifs with hji
  · subst hji
    linear_combination hv
  · ring

/-- The reflection `1 - 2 Q(v) v (diag(ε) v)ᵀ` of a vector with `Q(v)² = 1` has determinant `-1`. -/
theorem det_one_sub_vecMulVec {v : Fin m → R} (hv : quadForm ε v * quadForm ε v = 1) :
    (1 - (2 * quadForm ε v) • Matrix.vecMulVec v (fun i => ε i * v i)).det = -1 := by
  rw [sub_eq_add_neg, ← neg_smul, ← Matrix.vecMulVec_smul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hQ : ((-(2 * quadForm ε v)) • fun i => ε i * v i) ⬝ᵥ v =
      -(2 * quadForm ε v) * quadForm ε v := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, quadForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hQ]
  linear_combination (-2 : R) * hv

/-! ### Changing the coefficient ring -/

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] {ε : Fin m → A} {ε' : Fin m → B}

/-- A ring homomorphism applied to the coordinates, from the Clifford algebra of `ε` to that of
`ε'`; it is multiplicative when it maps `ε` to `ε'`. -/
def mapCl (f : A →+* B) (x : StructAlg A (Blade.tensor ε)) : StructAlg B (Blade.tensor ε') :=
  fun k => f (x k)

@[simp] theorem mapCl_apply (f : A →+* B) (x : StructAlg A (Blade.tensor ε)) (k : Fin (2 ^ m)) :
    (mapCl f x : StructAlg B (Blade.tensor ε')) k = f (x k) := rfl

variable (f : A →+* B) (hε : ∀ i, f (ε i) = ε' i)
include hε

theorem map_tensor (a b c : Fin (2 ^ m)) : f (Blade.tensor ε a b c) = Blade.tensor ε' a b c := by
  have h : f ∘ ε = ε' := funext hε
  simp only [Blade.tensor, apply_ite f, map_zero, Blade.map_sign, h]

theorem mapCl_mul (x y : StructAlg A (Blade.tensor ε)) :
    (mapCl f (x * y) : StructAlg B (Blade.tensor ε')) = mapCl f x * mapCl f y :=
  StructAlg.ext fun k => StructAlg.map_mul_apply f (map_tensor f hε) (fun _ => rfl) (fun _ => rfl) k

omit hε in
theorem mapCl_one :
    (mapCl f (1 : StructAlg A (Blade.tensor ε)) : StructAlg B (Blade.tensor ε')) = 1 :=
  StructAlg.ext fun k => by simp only [mapCl_apply, one_apply, apply_ite f, map_one, map_zero]

omit hε in
theorem mapCl_sub (x y : StructAlg A (Blade.tensor ε)) :
    (mapCl f (x - y) : StructAlg B (Blade.tensor ε')) = mapCl f x - mapCl f y :=
  StructAlg.ext fun k => by simp only [mapCl_apply, StructAlg.sub_apply, map_sub]

omit hε in
theorem mapCl_gradeInvolution (x : StructAlg A (Blade.tensor ε)) :
    (mapCl f (gradeInvolution x) : StructAlg B (Blade.tensor ε')) = gradeInvolution (mapCl f x) :=
  StructAlg.ext fun k => by simp only [mapCl_apply, gradeInvolution_apply, map_mul, map_pow,
    map_neg, map_one]

omit hε in
theorem mapCl_conjugation (x : StructAlg A (Blade.tensor ε)) :
    (mapCl f (conjugation x) : StructAlg B (Blade.tensor ε')) = conjugation (mapCl f x) :=
  StructAlg.ext fun k => by simp only [mapCl_apply, conjugation_apply, map_mul, map_pow,
    map_neg, map_one]

omit hε in
theorem mapCl_basis (j : Fin (2 ^ m)) :
    (mapCl f (StructAlg.basis j : StructAlg A (Blade.tensor ε)) : StructAlg B (Blade.tensor ε')) =
      StructAlg.basis j :=
  StructAlg.ext fun k => by simp only [mapCl_apply, StructAlg.basis_apply, apply_ite f, map_one,
    map_zero]

end BaseChange

end Clifford

open Clifford

namespace MatrixAlgGroup

variable {R : Type u} [CommRing R] {m : ℕ} (ε : Fin m → R)

/-- The coordinates of the polynomial ring of a matrix group of size `2^m`. -/
local notation "P" => MvPolynomial (Fin (2 ^ m * 2 ^ m + 1)) R

/-- The generic element of the Clifford algebra over the polynomial ring of the matrix group,
whose coordinates are the entries of the first column. -/
noncomputable def cliffordColumn : StructAlg P (Blade.tensor fun i => C (ε i)) :=
  fun k => X (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc

/-- The first column of an invertible matrix as an element of the Clifford algebra of `ε` over
the coefficient algebra. -/
def firstColumn {S : Type*} [CommRing S] [Algebra R S] (g : GL (Fin (2 ^ m)) S) :
    StructAlg S (Blade.tensor (algebraMap R S ∘ ε)) :=
  fun k => g.val k ⟨0, Nat.two_pow_pos m⟩

theorem mapCl_cliffordColumn {S : Type*} [CommRing S] [Algebra R S] (g : GL (Fin (2 ^ m)) S) :
    mapCl (aeval (coordinates g) : P →ₐ[R] S).toRingHom (cliffordColumn ε) = firstColumn ε g :=
  StructAlg.ext fun k => by
    simp only [mapCl_apply, cliffordColumn, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]
    rfl

/-- The equations making a matrix the left multiplication by its first column `x`:
`g_{ij} = (x e_j)_i`. -/
noncomputable def shapeEquation (p : Fin (2 ^ m) × Fin (2 ^ m)) : P :=
  X (finProdFinEquiv p).castSucc - (cliffordColumn ε * StructAlg.basis p.2 :
    StructAlg P (Blade.tensor fun i => C (ε i))) p.1

/-- The equations `x x̄ = 1` on the first column `x`. -/
noncomputable def normEquation (c : Fin (2 ^ m)) : P :=
  (cliffordColumn ε * conjugation (cliffordColumn ε) - 1 :
    StructAlg P (Blade.tensor fun i => C (ε i))) c

/-- The equations making `x x̄` a scalar `c` with `c² = 1` on the first column `x`: the
coordinates of `x x̄` outside `e_∅` vanish, and its coordinate `c` at `e_∅` satisfies `c² - 1 = 0`. -/
noncomputable def pinNormEquation (c : Fin (2 ^ m)) : P :=
  if (c : ℕ) = 0 then
    (cliffordColumn ε * conjugation (cliffordColumn ε) :
      StructAlg P (Blade.tensor fun i => C (ε i))) c *
    (cliffordColumn ε * conjugation (cliffordColumn ε) :
      StructAlg P (Blade.tensor fun i => C (ε i))) c - 1
  else (cliffordColumn ε * conjugation (cliffordColumn ε) :
    StructAlg P (Blade.tensor fun i => C (ε i))) c

/-- The equations making `α(x) e_i x̄` a vector: its coordinates outside the generators vanish. -/
noncomputable def vectorEquation (p : Fin m × Fin (2 ^ m)) : P :=
  if ∃ j, Blade.vector m j = p.2 then 0 else
    (gradeInvolution (cliffordColumn ε) * gen p.1 * conjugation (cliffordColumn ε) :
      StructAlg P (Blade.tensor fun i => C (ε i))) p.2

/-- The equations making `x` even: its coordinates at the blades of odd grade vanish. -/
noncomputable def evenEquation (c : Fin (2 ^ m)) : P :=
  if Odd (Blade.grade m c) then cliffordColumn ε c else 0

variable {ε}

section Evaluation

variable {S : Type*} [CommRing S] [Algebra R S] (g : GL (Fin (2 ^ m)) S)

private theorem hε_aeval :
    ∀ i, (aeval (coordinates g) : P →ₐ[R] S).toRingHom (C (ε i)) = (algebraMap R S ∘ ε) i :=
  fun i => by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, Function.comp_apply]

theorem aeval_shapeEquation (p : Fin (2 ^ m) × Fin (2 ^ m)) :
    aeval (coordinates g) (shapeEquation ε p) =
      g.val p.1 p.2 - (firstColumn ε g * StructAlg.basis p.2 :
        StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) p.1 := by
  have h := congrFun (mapCl_mul (aeval (coordinates g) : P →ₐ[R] S).toRingHom (hε_aeval g)
    (cliffordColumn ε) (StructAlg.basis p.2)) p.1
  rw [mapCl_cliffordColumn, mapCl_basis] at h
  simp only [shapeEquation, map_sub, aeval_X, coordinates_castSucc, vecOfMatrix,
    Equiv.symm_apply_apply]
  rw [← h]
  rfl

theorem aeval_normEquation (c : Fin (2 ^ m)) :
    aeval (coordinates g) (normEquation ε c) =
      (firstColumn ε g * conjugation (firstColumn ε g) - 1 :
        StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c := by
  have h : aeval (coordinates g) (normEquation ε c) =
      (mapCl (aeval (coordinates g) : P →ₐ[R] S).toRingHom
        (cliffordColumn ε * conjugation (cliffordColumn ε) - 1) :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c := rfl
  rw [h, mapCl_sub, mapCl_mul _ (hε_aeval g), mapCl_conjugation, mapCl_one, mapCl_cliffordColumn]

theorem aeval_vectorEquation (p : Fin m × Fin (2 ^ m)) :
    aeval (coordinates g) (vectorEquation ε p) =
      if ∃ j, Blade.vector m j = p.2 then 0 else
        (gradeInvolution (firstColumn ε g) * gen p.1 * conjugation (firstColumn ε g) :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) p.2 := by
  rw [vectorEquation, apply_ite (aeval (coordinates g)), map_zero]
  congr 1
  have h : aeval (coordinates g) ((gradeInvolution (cliffordColumn ε) * gen p.1 *
      conjugation (cliffordColumn ε) : StructAlg P (Blade.tensor fun i => C (ε i))) p.2) =
      (mapCl (aeval (coordinates g) : P →ₐ[R] S).toRingHom
        (gradeInvolution (cliffordColumn ε) * gen p.1 * conjugation (cliffordColumn ε)) :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) p.2 := rfl
  rw [h, mapCl_mul _ (hε_aeval g), mapCl_mul _ (hε_aeval g), mapCl_gradeInvolution,
    mapCl_conjugation, mapCl_basis, mapCl_cliffordColumn]

theorem aeval_pinNormEquation (c : Fin (2 ^ m)) :
    aeval (coordinates g) (pinNormEquation ε c) =
      if (c : ℕ) = 0 then
        (firstColumn ε g * conjugation (firstColumn ε g) :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c *
        (firstColumn ε g * conjugation (firstColumn ε g) :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c - 1
      else (firstColumn ε g * conjugation (firstColumn ε g) :
        StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c := by
  have h : aeval (coordinates g) ((cliffordColumn ε * conjugation (cliffordColumn ε) :
      StructAlg P (Blade.tensor fun i => C (ε i))) c) =
      (firstColumn ε g * conjugation (firstColumn ε g) :
        StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c := by
    have e : aeval (coordinates g) ((cliffordColumn ε * conjugation (cliffordColumn ε) :
        StructAlg P (Blade.tensor fun i => C (ε i))) c) =
        (mapCl (aeval (coordinates g) : P →ₐ[R] S).toRingHom
          (cliffordColumn ε * conjugation (cliffordColumn ε)) :
            StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) c := rfl
    rw [e, mapCl_mul _ (hε_aeval g), mapCl_conjugation, mapCl_cliffordColumn]
  rw [pinNormEquation, apply_ite (aeval (coordinates g)), map_sub, map_mul, map_one, h]

theorem aeval_evenEquation (c : Fin (2 ^ m)) :
    aeval (coordinates g) (evenEquation ε c) =
      if Odd (Blade.grade m c) then firstColumn ε g c else 0 := by
  rw [evenEquation, apply_ite (aeval (coordinates g)), map_zero]
  congr 1
  exact congrFun (mapCl_cliffordColumn ε g) c

end Evaluation

/-! ### The Pin and Spin groups -/

variable (ε) in
/-- The equations of the elements of norm one: the shape, norm, and vector equations. -/
noncomputable def normOneEquationFamily :
    (Fin (2 ^ m) × Fin (2 ^ m)) ⊕ Fin (2 ^ m) ⊕ (Fin m × Fin (2 ^ m)) → P :=
  Sum.elim (shapeEquation ε) (Sum.elim (normEquation ε) (vectorEquation ε))

variable (ε) in
/-- The equations of the Pin group: the shape equations, the equations making `x x̄` a scalar
whose square is `1`, and the vector equations. -/
noncomputable def pinEquationFamily :
    (Fin (2 ^ m) × Fin (2 ^ m)) ⊕ Fin (2 ^ m) ⊕ (Fin m × Fin (2 ^ m)) → P :=
  Sum.elim (shapeEquation ε) (Sum.elim (pinNormEquation ε) (vectorEquation ε))

variable (ε) in
/-- The equations of the Spin group: those of the elements of norm one and the evenness
equations. -/
noncomputable def spinEquationFamily :
    ((Fin (2 ^ m) × Fin (2 ^ m)) ⊕ Fin (2 ^ m) ⊕ (Fin m × Fin (2 ^ m))) ⊕ Fin (2 ^ m) → P :=
  Sum.elim (normOneEquationFamily ε) (evenEquation ε)

section Conditions

variable {S : Type*} [CommRing S] [Algebra R S]

theorem leftMatrix_smul {T : Type*} [CommRing T] {ε' : Fin m → T} (c : T)
    (y : StructAlg T (Blade.tensor ε')) : leftMatrix (c • y) = c • leftMatrix y := by
  ext i j
  change ((c • y) * StructAlg.basis j : StructAlg T (Blade.tensor ε')) i = c * (y * StructAlg.basis j :
    StructAlg T (Blade.tensor ε')) i
  rw [smul_mul_assoc, StructAlg.smul_apply]

/-- An invertible matrix solves the equations of the elements of norm one exactly when it is the
left multiplication by its first column `x` and `x` has norm one over `S`. -/
theorem normOneEquationFamily_iff (g : GL (Fin (2 ^ m)) S) :
    (∀ e, aeval (coordinates g) (normOneEquationFamily ε e) = 0) ↔
      g.val = leftMatrix (firstColumn ε g) ∧ IsNormOne (firstColumn ε g) := by
  simp only [normOneEquationFamily, Sum.forall, Sum.elim_inl, Sum.elim_inr, aeval_shapeEquation,
    aeval_normEquation, aeval_vectorEquation, Prod.forall, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Matrix.ext fun i j => h1 i j, StructAlg.ext fun c => by
      rw [← sub_eq_zero, ← StructAlg.sub_apply]; exact (h2 c).trans rfl, fun i a ha => ?_⟩
    have := h3 i a
    rwa [ite_eq_right (by simpa only [not_exists] using ha)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j => congrFun (congrFun h1 i) j, fun c => ?_, fun i a => ?_⟩
    · rw [StructAlg.sub_apply, h2, sub_self]
    · split_ifs with ha
      · rfl
      · exact h3 i a (by simpa only [not_exists] using ha)

/-- An invertible matrix solves the equations of the Pin group exactly when it is the left
multiplication by its first column `x` and `x` satisfies the Pin conditions over `S`. -/
theorem pinEquationFamily_iff (g : GL (Fin (2 ^ m)) S) :
    (∀ e, aeval (coordinates g) (pinEquationFamily ε e) = 0) ↔
      g.val = leftMatrix (firstColumn ε g) ∧ IsPin (firstColumn ε g) := by
  simp only [pinEquationFamily, Sum.forall, Sum.elim_inl, Sum.elim_inr, aeval_shapeEquation,
    aeval_pinNormEquation, aeval_vectorEquation, Prod.forall, sub_eq_zero]
  set y := (firstColumn ε g * conjugation (firstColumn ε g) :
    StructAlg S (Blade.tensor (algebraMap R S ∘ ε)))
  have hnorm : (∀ c : Fin (2 ^ m), (if (c : ℕ) = 0 then y c * y c - 1 else y c) = 0) ↔
      ∃ c : S, c * c = 1 ∧ y = c • 1 := by
    constructor
    · intro h
      refine ⟨y ⟨0, Nat.two_pow_pos m⟩, ?_, StructAlg.ext fun k => ?_⟩
      · have := h ⟨0, Nat.two_pow_pos m⟩
        simp only [↓reduceIte, sub_eq_zero] at this
        exact this
      · rw [StructAlg.smul_apply, Clifford.one_apply]
        by_cases hk : (k : ℕ) = 0
        · simp only [hk, ↓reduceIte, mul_one]
          exact congrArg y (Fin.ext hk)
        · have := h k
          simp only [hk, ↓reduceIte] at this
          simp only [hk, ↓reduceIte, mul_zero, this]
    · rintro ⟨c, hc, hy⟩ k
      rw [hy, StructAlg.smul_apply, Clifford.one_apply]
      split_ifs with hk
      · rw [mul_one, hc, sub_self]
      · rw [mul_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Matrix.ext fun i j => h1 i j, hnorm.mp h2, fun i a ha => ?_⟩
    have := h3 i a
    rwa [ite_eq_right (by simpa only [not_exists] using ha)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j => congrFun (congrFun h1 i) j, hnorm.mpr h2, fun i a => ?_⟩
    split_ifs with ha
    · rfl
    · exact h3 i a (by simpa only [not_exists] using ha)

theorem spinEquationFamily_iff (g : GL (Fin (2 ^ m)) S) :
    (∀ e, aeval (coordinates g) (spinEquationFamily ε e) = 0) ↔
      (g.val = leftMatrix (firstColumn ε g) ∧ IsNormOne (firstColumn ε g)) ∧
        IsEven (firstColumn ε g) := by
  rw [← normOneEquationFamily_iff]
  simp only [spinEquationFamily, Sum.forall, Sum.elim_inl, Sum.elim_inr, aeval_evenEquation]
  refine and_congr Iff.rfl ⟨fun h c hc => ?_, fun h c => ?_⟩
  · have := h c
    rwa [ite_eq_left hc] at this
  · split_ifs with hc
    · exact h c hc
    · rfl

theorem firstColumn_one : firstColumn ε (1 : GL (Fin (2 ^ m)) S) = 1 :=
  StructAlg.ext fun k => by
    simp only [firstColumn, Units.val_one, Matrix.one_apply, Clifford.one_apply, Fin.ext_iff]

theorem firstColumn_of_eq {g : GL (Fin (2 ^ m)) S}
    {y : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (h : g.val = leftMatrix y) :
    firstColumn ε g = y :=
  StructAlg.ext fun k => by
    change g.val k ⟨0, Nat.two_pow_pos m⟩ = y k
    rw [h, leftMatrix_apply_zero]

/-- The inverse of the left multiplication by `y` is the left multiplication by a right inverse
`z` of `y`. -/
theorem inv_val_of_mul_eq_one {g : GL (Fin (2 ^ m)) S}
    {y z : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (h : g.val = leftMatrix y)
    (hy : y * z = 1) : g⁻¹.val = leftMatrix z := by
  have hm : g.val * leftMatrix z = 1 := by
    rw [h, ← leftMatrix_mul, hy, leftMatrix_one]
  calc g⁻¹.val = g⁻¹.val * (g.val * leftMatrix z) := by rw [hm, Matrix.mul_one]
    _ = leftMatrix z := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem inv_val_of_eq {g : GL (Fin (2 ^ m)) S}
    {y : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (h : g.val = leftMatrix y)
    (hy : y * conjugation y = 1) : g⁻¹.val = leftMatrix (conjugation y) :=
  inv_val_of_mul_eq_one h hy

/-- `2` stays invertible in every algebra. -/
private abbrev invertibleTwoOf [Invertible (2 : R)] (S : Type*) [CommRing S] [Algebra R S] :
    Invertible (2 : S) :=
  (Invertible.map (algebraMap R S) 2).copy 2 (by rw [map_ofNat])

end Conditions

private theorem satisfies_comp_equiv {ι : Type*} [Fintype ι] (E : ι → P) {S : Type*}
    [CommRing S] [Algebra R S] (g : GL (Fin (2 ^ m)) S) :
    Satisfies (E ∘ (Fintype.equivFin ι).symm) g ↔ ∀ e, aeval (coordinates g) (E e) = 0 :=
  ⟨fun h e => by simpa using h (Fintype.equivFin ι e), fun h k => h _⟩

variable [Invertible (2 : R)]

variable (ε) in
/-- The Pin group of the quadratic form `∑ ε_i v_i^2`, for invertible `2` and `ε_i`, in the regular
representation of the Clifford algebra: the left multiplications `L_x` by the elements `x` of the
Clifford group with `x x̄ = ±1`, those for which `x x̄` is a scalar whose square is `1` and the
twisted conjugation `v ↦ α(x) v x̄` maps vectors to vectors. It contains the vectors `v` with
`Q(v) = ±1`. -/
noncomputable def pinGroup (hε : ∀ i, IsUnit (ε i)) : MatrixAlgGroup.{u, v} R (2 ^ m) where
  equationCount := Fintype.card ((Fin (2 ^ m) × Fin (2 ^ m)) ⊕ Fin (2 ^ m) ⊕ (Fin m × Fin (2 ^ m)))
  equations := pinEquationFamily ε ∘ (Fintype.equivFin _).symm
  one_mem {S} _ _ := by
    rw [satisfies_comp_equiv, pinEquationFamily_iff, firstColumn_one, leftMatrix_one]
    exact ⟨rfl, isPin_one⟩
  mul_mem {S} _ _ g h hg hh := by
    rw [satisfies_comp_equiv, pinEquationFamily_iff] at hg hh ⊢
    have hgh : (g * h).val = leftMatrix (firstColumn ε g * firstColumn ε h) := by
      rw [Units.val_mul, hg.1, hh.1, leftMatrix_mul]
    rw [firstColumn_of_eq hgh]
    exact ⟨hgh, hg.2.mul hh.2⟩
  inv_mem {S} _ _ g hg := by
    let _ := invertibleTwoOf (R := R) S
    rw [satisfies_comp_equiv, pinEquationFamily_iff] at hg ⊢
    have hinv := inv_val_of_mul_eq_one hg.1 (show firstColumn ε g *
        (pinNorm (firstColumn ε g) • conjugation (firstColumn ε g)) = 1 by
      rw [mul_smul_comm, hg.2.mul_conjugation_self, smul_smul, hg.2.pinNorm_mul_self, one_smul])
    rw [firstColumn_of_eq hinv]
    exact ⟨hinv, hg.2.pinNorm_smul_conjugation fun i => (hε i).map (algebraMap R S)⟩

variable (ε) in
/-- The Spin group of the quadratic form `∑ ε_i v_i^2`, for invertible `2` and `ε_i`, in the
regular representation of the Clifford algebra: the left multiplications `L_x` by the even
elements `x` of the Clifford group with `x x̄ = 1`. For an indefinite form these are the even
elements of spinor norm one, which over `ℝ` cover the identity component of `SO(p, q)` rather than
all of `SO(p, q)`. -/
noncomputable def spinGroup (hε : ∀ i, IsUnit (ε i)) : MatrixAlgGroup.{u, v} R (2 ^ m) where
  equationCount := Fintype.card
    (((Fin (2 ^ m) × Fin (2 ^ m)) ⊕ Fin (2 ^ m) ⊕ (Fin m × Fin (2 ^ m))) ⊕ Fin (2 ^ m))
  equations := spinEquationFamily ε ∘ (Fintype.equivFin _).symm
  one_mem {S} _ _ := by
    rw [satisfies_comp_equiv, spinEquationFamily_iff, firstColumn_one, leftMatrix_one]
    exact ⟨⟨rfl, isNormOne_one⟩, isEven_one⟩
  mul_mem {S} _ _ g h hg hh := by
    rw [satisfies_comp_equiv, spinEquationFamily_iff] at hg hh ⊢
    have hgh : (g * h).val = leftMatrix (firstColumn ε g * firstColumn ε h) := by
      rw [Units.val_mul, hg.1.1, hh.1.1, leftMatrix_mul]
    rw [firstColumn_of_eq hgh]
    exact ⟨⟨hgh, hg.1.2.mul hh.1.2⟩, hg.2.mul hh.2⟩
  inv_mem {S} _ _ g hg := by
    let _ := invertibleTwoOf (R := R) S
    rw [satisfies_comp_equiv, spinEquationFamily_iff] at hg ⊢
    have hinv := inv_val_of_eq hg.1.1 hg.1.2.1
    rw [firstColumn_of_eq hinv]
    exact ⟨⟨hinv, hg.1.2.conjugation fun i => (hε i).map (algebraMap R S)⟩, hg.2.conjugation⟩

variable {hε : ∀ i, IsUnit (ε i)} {S : Type v} [CommRing S] [Algebra R S]

/-- The points of the Pin group are the left multiplications by the elements of the Pin group of
the form over `S`. -/
theorem mem_pinGroup_points {g : GL (Fin (2 ^ m)) S} :
    g ∈ (pinGroup ε hε).points S ↔
      g.val = leftMatrix (firstColumn ε g) ∧ IsPin (firstColumn ε g) := by
  rw [mem_points]
  exact (satisfies_comp_equiv _ g).trans (pinEquationFamily_iff g)

/-- The points of the Spin group are the left multiplications by the even elements of norm one
over `S`. -/
theorem mem_spinGroup_points {g : GL (Fin (2 ^ m)) S} :
    g ∈ (spinGroup ε hε).points S ↔
      (g.val = leftMatrix (firstColumn ε g) ∧ IsNormOne (firstColumn ε g)) ∧
        IsEven (firstColumn ε g) := by
  rw [mem_points]
  exact (satisfies_comp_equiv _ g).trans (spinEquationFamily_iff g)

/-- The Spin group is a subgroup of the Pin group. -/
theorem spinGroup_points_le : (spinGroup ε hε).points S ≤ (pinGroup ε hε).points S := fun _ hg =>
  have h := mem_spinGroup_points.mp hg
  mem_pinGroup_points.mpr ⟨h.1.1, h.1.2.isPin⟩

variable (hε) in
/-- The point `L_x` of the Pin group for an element `x` of the Pin group over `S`, with inverse
`L_{N(x) x̄}`. -/
noncomputable def pinPoint {x : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))} (hx : IsPin x) :
    (pinGroup ε hε).points S :=
  ⟨⟨leftMatrix x, leftMatrix (pinNorm x • conjugation x),
    by rw [← leftMatrix_mul, mul_smul_comm, hx.mul_conjugation_self, smul_smul, hx.pinNorm_mul_self,
      one_smul, leftMatrix_one],
    by rw [← leftMatrix_mul, smul_mul_assoc, hx.conjugation_mul_self, smul_smul, hx.pinNorm_mul_self,
      one_smul, leftMatrix_one]⟩,
    by
      rw [mem_pinGroup_points]
      rw [firstColumn_of_eq (g := ⟨leftMatrix x, _, _, _⟩) (y := x) rfl]
      exact ⟨rfl, hx⟩⟩

@[simp] theorem pinPoint_val {x : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))}
    (hx : IsPin x) : (pinPoint hε hx).val.val = leftMatrix x := rfl

/-! ### The covering maps -/

section Covering

variable (hε) (S)

/-- The inverse `N(x) diag(ε)⁻¹ Mᵀ diag(ε)` of `N(x) M` for the twisted matrix `M` of a point of
the Pin group. -/
private noncomputable def pinInverse (g : (pinGroup ε hε).points S) :
    Matrix (Fin m) (Fin m) S :=
  pinNorm (firstColumn ε g.val) • (Matrix.diagonal
    (fun i => (↑((hε i).map (algebraMap R S)).unit⁻¹ : S)) *
      (twistedMatrix (firstColumn ε g.val))ᵀ * Matrix.diagonal (algebraMap R S ∘ ε))

private theorem pinInverse_mul (g : (pinGroup ε hε).points S) :
    pinInverse hε S g * (pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val)) =
      1 := by
  let _ := invertibleTwoOf (R := R) S
  have hg := (mem_pinGroup_points.mp g.2).2
  rw [pinInverse, smul_mul_smul_comm, hg.pinNorm_mul_self, one_smul]
  exact hg.inverse_mul fun i => (hε i).map (algebraMap R S)

/-- The covering map of the Pin group onto a subgroup of the orthogonal group of `diag(ε)`: a
point `L_x` goes to the matrix of the twisted adjoint action `v ↦ α(x) v x⁻¹ = N(x) α(x) v x̄` on
vectors. -/
noncomputable def pinCovering :
    (pinGroup ε hε).points S →* formIsometrySubgroup (Matrix.diagonal (algebraMap R S ∘ ε)) where
  toFun g := ⟨⟨pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val),
      pinInverse hε S g,
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (pinInverse_mul hε S g),
      pinInverse_mul hε S g⟩, by
    let _ := invertibleTwoOf (R := R) S
    have hg := (mem_pinGroup_points.mp g.2).2
    change (pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val))ᵀ *
      Matrix.diagonal (algebraMap R S ∘ ε) *
        (pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val)) =
      Matrix.diagonal (algebraMap R S ∘ ε)
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hg.pinNorm_mul_self, one_smul, hg.isometry]⟩
  map_one' := Subtype.ext (Units.ext (by
    change pinNorm (firstColumn ε (1 : GL (Fin (2 ^ m)) S)) •
      twistedMatrix (firstColumn ε (1 : GL (Fin (2 ^ m)) S)) = 1
    rw [firstColumn_one, twistedMatrix_one, pinNorm_one, one_smul]))
  map_mul' g h := Subtype.ext (Units.ext (by
    change pinNorm (firstColumn ε (g.val * h.val)) • twistedMatrix (firstColumn ε (g.val * h.val)) =
      (pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val)) *
        (pinNorm (firstColumn ε h.val) • twistedMatrix (firstColumn ε h.val))
    have hg := mem_pinGroup_points.mp g.2
    have hh := mem_pinGroup_points.mp h.2
    have hgh : (g.val * h.val).val = leftMatrix (firstColumn ε g.val * firstColumn ε h.val) := by
      rw [Units.val_mul, hg.1, hh.1, leftMatrix_mul]
    rw [firstColumn_of_eq hgh, hg.2.pinNorm_mul hh.2, twistedMatrix_mul_of_twisted hg.2.2 hh.2.2,
      smul_mul_smul_comm]))

theorem pinCovering_apply (g : (pinGroup ε hε).points S) :
    (pinCovering hε S g).val.val =
      pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val) := rfl

/-- The covering map of the Spin group onto the special orthogonal group of `diag(ε)`, the
restriction of the twisted adjoint action: `L_x ↦ (v ↦ x v x̄)`. -/
noncomputable def spinCovering :
    (spinGroup ε hε).points S →*
      specialFormIsometrySubgroup (Matrix.diagonal (algebraMap R S ∘ ε)) where
  toFun g :=
    ⟨⟨twistedMatrix (firstColumn ε g.val), by
      let _ := invertibleTwoOf (R := R) S
      exact (mem_spinGroup_points.mp g.2).1.2.det_eq_one (mem_spinGroup_points.mp g.2).2⟩, by
      let _ := invertibleTwoOf (R := R) S
      exact (mem_spinGroup_points.mp g.2).1.2.isometry⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change twistedMatrix (firstColumn ε (1 : GL (Fin (2 ^ m)) S)) = 1
    rw [firstColumn_one, twistedMatrix_one]))
  map_mul' g h := Subtype.ext (Subtype.ext (by
    change twistedMatrix (firstColumn ε (g.val * h.val)) =
      twistedMatrix (firstColumn ε g.val) * twistedMatrix (firstColumn ε h.val)
    have hg := (mem_spinGroup_points.mp g.2).1
    have hh := (mem_spinGroup_points.mp h.2).1
    have hgh : (g.val * h.val).val = leftMatrix (firstColumn ε g.val * firstColumn ε h.val) := by
      rw [Units.val_mul, hg.1, hh.1, leftMatrix_mul]
    rw [firstColumn_of_eq hgh, hg.2.twistedMatrix_mul hh.2]))

theorem spinCovering_apply (g : (spinGroup ε hε).points S) :
    (spinCovering hε S g).val.val = twistedMatrix (firstColumn ε g.val) := rfl

/-- A point of the Pin group lies in the kernel of the covering map exactly when it is a scalar
`a` with `a⁴ = 1`. -/
theorem pinCovering_eq_one_iff (g : (pinGroup ε hε).points S) :
    pinCovering hε S g = 1 ↔ ∃ a : S, a * a * (a * a) = 1 ∧ g.val.val = a • 1 := by
  let _ := invertibleTwoOf (R := R) S
  have hg := mem_pinGroup_points.mp g.2
  have hε' : ∀ i, IsUnit ((algebraMap R S ∘ ε) i) := fun i => (hε i).map (algebraMap R S)
  constructor
  · intro h
    have h1 : pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val) = 1 :=
      congrArg (fun k => k.val.val) h
    have hx := hg.2.eq_smul_one hε' h1
    refine ⟨firstColumn ε g.val ⟨0, Nat.two_pow_pos m⟩, ?_, ?_⟩
    · have hn := hg.2.pinNorm_mul_self
      rwa [hx, pinNorm_smul_one] at hn
    · rw [hg.1, hx, leftMatrix_smul, leftMatrix_one]
      congr 1
      rw [← hx]
  · rintro ⟨a, ha, hga⟩
    have hx : firstColumn ε g.val = a • 1 := by
      refine StructAlg.ext fun k => ?_
      change g.val.val k ⟨0, Nat.two_pow_pos m⟩ = _
      rw [hga, StructAlg.smul_apply, Clifford.one_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      simp only [Fin.ext_iff]
    exact Subtype.ext (Units.ext (by
      change pinNorm (firstColumn ε g.val) • twistedMatrix (firstColumn ε g.val) = 1
      rw [hx, pinNorm_smul_one, twistedMatrix_smul_one', smul_smul, ha, one_smul]))

/-- Over a domain in which `-1` is not a square, the kernel of the covering map of the Pin group
is `{1, -1}`. -/
theorem pinCovering_eq_one_iff_of_isDomain [IsDomain S] (hS : ∀ a : S, a * a ≠ -1)
    (g : (pinGroup ε hε).points S) :
    pinCovering hε S g = 1 ↔ g.val.val = 1 ∨ g.val.val = -1 := by
  rw [pinCovering_eq_one_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    have h2 : a * a = 1 := by
      have : (a * a - 1) * (a * a + 1) = 0 := by linear_combination ha
      rcases mul_eq_zero.mp this with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd (eq_neg_of_add_eq_zero_left h0) (hS a)
    rcases mul_self_eq_one_iff.mp h2 with rfl | rfl
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
  · rintro (h | h)
    · exact ⟨1, by norm_num, by rw [h, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩

/-- A vector `v` with `Q(v)² = 1` gives a point of the Pin group that covers the reflection
`w ↦ w - 2 Q(v) B(v, w) v`. -/
theorem pinCovering_pinPoint_vec [Invertible (2 : S)] {v : Fin m → S}
    (hv : quadForm (algebraMap R S ∘ ε) v * quadForm (algebraMap R S ∘ ε) v = 1) :
    (pinCovering hε S (pinPoint hε (isPin_vec hv))).val.val =
      1 - (2 * quadForm (algebraMap R S ∘ ε) v) •
        Matrix.vecMulVec v (fun i => (algebraMap R S ∘ ε) i * v i) := by
  rw [pinCovering_apply, firstColumn_of_eq (g := (pinPoint hε (isPin_vec hv)).val)
    (y := vec v) rfl, pinNorm_smul_twistedMatrix_vec hv]

/-- The reflection covered by a vector `v` with `Q(v)² = 1` has determinant `-1`, so the image of
the covering map of the Pin group is not contained in the special orthogonal group. -/
theorem det_pinCovering_pinPoint_vec [Invertible (2 : S)] {v : Fin m → S}
    (hv : quadForm (algebraMap R S ∘ ε) v * quadForm (algebraMap R S ∘ ε) v = 1) :
    (pinCovering hε S (pinPoint hε (isPin_vec hv))).val.val.det = -1 := by
  rw [pinCovering_pinPoint_vec hε S hv, det_one_sub_vecMulVec hv]

/-- A point of the Spin group lies in the kernel of the covering map exactly when it is a scalar
`c` with `c^2 = 1`. -/
theorem spinCovering_eq_one_iff (g : (spinGroup ε hε).points S) :
    spinCovering hε S g = 1 ↔ ∃ c : S, c * c = 1 ∧ g.val.val = c • 1 := by
  let _ := invertibleTwoOf (R := R) S
  have hg := (mem_spinGroup_points.mp g.2).1
  have hε' : ∀ i, IsUnit ((algebraMap R S ∘ ε) i) := fun i => (hε i).map (algebraMap R S)
  constructor
  · intro h
    have h1 : twistedMatrix (firstColumn ε g.val) = 1 := congrArg (fun k => k.val.val) h
    refine ⟨firstColumn ε g.val ⟨0, Nat.two_pow_pos m⟩, hg.2.mul_self_zero hε' h1, ?_⟩
    rw [hg.1, hg.2.eq_smul_one hε' h1, leftMatrix_smul, leftMatrix_one]
    congr 1
    rw [← hg.2.eq_smul_one hε' h1]
  · rintro ⟨c, hc, hgc⟩
    have hx : firstColumn ε g.val = c • 1 := by
      refine StructAlg.ext fun k => ?_
      change g.val.val k ⟨0, Nat.two_pow_pos m⟩ = _
      rw [hgc, StructAlg.smul_apply, Clifford.one_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      simp only [Fin.ext_iff]
    exact Subtype.ext (Subtype.ext (by
      change twistedMatrix (firstColumn ε g.val) = 1
      rw [hx, twistedMatrix_smul_one hc]))

/-- Over a domain, the kernel of the covering map of the Spin group is `{1, -1}`. -/
theorem spinCovering_eq_one_iff_of_isDomain [IsDomain S] (g : (spinGroup ε hε).points S) :
    spinCovering hε S g = 1 ↔ g.val.val = 1 ∨ g.val.val = -1 := by
  rw [spinCovering_eq_one_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    rcases mul_self_eq_one_iff.mp hc with rfl | rfl
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
  · rintro (h | h)
    · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩

end Covering

/-! ### The covering maps in coordinates -/

section Polynomials

variable (ε) in
/-- The generic element of the Clifford algebra, whose coordinates are the variables of the
polynomial ring. -/
noncomputable def genericElement :
    StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i)) :=
  fun k => X k

variable (ε) in
/-- The entries of the twisted matrix `v ↦ α(x) v x̄`, in row-major order, as polynomials in the
coordinates of `x` in the basis of blades. -/
noncomputable def twistedPoly : Fin (m * m) → MvPolynomial (Fin (2 ^ m)) R :=
  vecOfMatrix (twistedMatrix (genericElement ε))

omit [Invertible (2 : R)] in
/-- Evaluating the twisted polynomials at the coordinates of `x` gives the entries of its twisted
matrix. -/
theorem aeval_twistedPoly {T : Type*} [CommRing T] [Algebra R T]
    (x : StructAlg T (Blade.tensor (algebraMap R T ∘ ε))) (i : Fin (m * m)) :
    aeval (fun k => x k) (twistedPoly ε i) = vecOfMatrix (twistedMatrix x) i := by
  let φ := (aeval (fun k => x k) : MvPolynomial (Fin (2 ^ m)) R →ₐ[R] T).toRingHom
  have hφ : ∀ k, φ (C (ε k)) = (algebraMap R T ∘ ε) k := fun k => by
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, Function.comp_apply]
  have hX : (mapCl φ (genericElement ε) : StructAlg T (Blade.tensor (algebraMap R T ∘ ε))) = x :=
    StructAlg.ext fun k => aeval_X (R := R) (fun k => x k) k
  change φ ((gradeInvolution _ * gen _ * conjugation _ :
    StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i))) _) = _
  rw [← mapCl_apply (ε' := algebraMap R T ∘ ε), mapCl_mul φ hφ, mapCl_mul φ hφ,
    mapCl_gradeInvolution, mapCl_conjugation, mapCl_basis, hX]
  rfl

omit [Invertible (2 : R)] in
/-- The twisted polynomials are quadratic: each entry has total degree at most `2`. -/
theorem totalDegree_twistedPoly_le (i : Fin (m * m)) : (twistedPoly ε i).totalDegree ≤ 2 := by
  let DegLE : ℕ → StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i)) → Prop :=
    fun k y => ∀ a, (y a).totalDegree ≤ k
  have hT : ∀ a b c,
      (Blade.tensor (fun i => C (ε i)) a b c : MvPolynomial (Fin (2 ^ m)) R).totalDegree = 0 := by
    intro a b c
    rw [← map_tensor (C : R →+* MvPolynomial (Fin (2 ^ m)) R) (fun _ => rfl), totalDegree_C]
  have hmul : ∀ {k l y z}, DegLE k y → DegLE l z → DegLE (k + l) (y * z) := by
    intro k l y z hy hz c
    rw [StructAlg.mul_apply]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [hT, zero_add]
    exact Nat.add_le_add (hy a) (hz b)
  have hsign : ∀ {k y} (c : Fin (2 ^ m) → ℕ), DegLE k y →
      DegLE k (StructAlg.diagMap (fun a => (-1 : MvPolynomial (Fin (2 ^ m)) R) ^ c a) y) := by
    intro k y c hy a
    rw [StructAlg.diagMap_apply]
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_pow _ _) _).trans ?_
    rw [totalDegree_neg, totalDegree_one, mul_zero, zero_add]
    exact hy a
  have hX : DegLE 1 (genericElement ε) := fun a => by
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_single_index rfl]
    rfl
  have hα : DegLE 1 (gradeInvolution (genericElement ε)) := hsign _ hX
  have hconj : DegLE 1 (conjugation (genericElement ε)) := by
    rw [conjugation_eq]
    exact hsign _ (hsign _ hX)
  have hgen : ∀ j, DegLE 0
      (gen j : StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i))) :=
    fun j a => by
    rw [gen, StructAlg.basis_apply]
    split_ifs <;> simp
  exact hmul (hmul hα (hgen _)) hconj _

variable (ε) in
/-- The covering map of the Spin group in the coordinates of the matrix groups: the entries of the
twisted matrix as quadratic polynomials in the entries of the first column, followed by the
inverse determinant `1`. -/
noncomputable def spinCoveringPoly : Fin (m * m + 1) → MvPolynomial (Fin (2 ^ m * 2 ^ m + 1)) R :=
  Fin.lastCases 1 fun i =>
    rename (fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc) (twistedPoly ε i)

omit [Invertible (2 : R)] in
private theorem aeval_rename_twistedPoly {T : Type*} [CommRing T] [Algebra R T]
    (g : GL (Fin (2 ^ m)) T) (i : Fin (m * m)) :
    aeval (coordinates g) (rename (fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc)
      (twistedPoly ε i)) = vecOfMatrix (twistedMatrix (firstColumn ε g)) i := by
  have h : (coordinates g ∘ fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc) =
      fun k => firstColumn ε g k := funext fun k => by
    simp only [Function.comp_apply, coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]
    rfl
  rw [aeval_rename, h, aeval_twistedPoly]

/-- The covering polynomials of the Spin group evaluate to the coordinates of the covering map. -/
theorem aeval_spinCoveringPoly (g : (spinGroup ε hε).points S) (i : Fin (m * m + 1)) :
    aeval (coordinates g.val) (spinCoveringPoly ε i) =
      coordinates (SpecialLinearGroup.toGL (spinCovering hε S g).val) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [spinCoveringPoly, Fin.lastCases_last, map_one, coordinates_last]
    have h : (SpecialLinearGroup.toGL (spinCovering hε S g).val).det = 1 := Units.ext (by
      rw [GeneralLinearGroup.val_det_apply]
      exact (spinCovering hε S g).val.2)
    rw [h, inv_one, Units.val_one]
  · rw [spinCoveringPoly, Fin.lastCases_castSucc, aeval_rename_twistedPoly, coordinates_castSucc]
    rfl

variable (ε) in
/-- The norm `N(x)`, the coordinate of `x x̄` at `e_∅`, as a quadratic polynomial in the
coordinates of `x`. -/
noncomputable def pinNormPoly : MvPolynomial (Fin (2 ^ m)) R :=
  (genericElement ε * conjugation (genericElement ε) :
    StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i)))
      ⟨0, Nat.two_pow_pos m⟩

omit [Invertible (2 : R)] in
/-- Evaluating the norm polynomial at the coordinates of `x` gives its norm. -/
theorem aeval_pinNormPoly {T : Type*} [CommRing T] [Algebra R T]
    (x : StructAlg T (Blade.tensor (algebraMap R T ∘ ε))) :
    aeval (fun k => x k) (pinNormPoly ε) = pinNorm x := by
  let φ := (aeval (fun k => x k) : MvPolynomial (Fin (2 ^ m)) R →ₐ[R] T).toRingHom
  have hφ : ∀ k, φ (C (ε k)) = (algebraMap R T ∘ ε) k := fun k => by
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, Function.comp_apply]
  have hX : (mapCl φ (genericElement ε) : StructAlg T (Blade.tensor (algebraMap R T ∘ ε))) = x :=
    StructAlg.ext fun k => aeval_X (R := R) (fun k => x k) k
  change φ ((genericElement ε * conjugation (genericElement ε) :
    StructAlg (MvPolynomial (Fin (2 ^ m)) R) (Blade.tensor fun i => C (ε i))) _) = _
  rw [← mapCl_apply (ε' := algebraMap R T ∘ ε), mapCl_mul φ hφ, mapCl_conjugation, hX]
  rfl

variable (ε) in
/-- The covering map of the Pin group in the coordinates of the matrix groups: the entries of
`N(x) M`, for the twisted matrix `M`, as polynomials of degree at most `4` in the entries of the
first column, followed by the determinant, which is its own inverse. -/
noncomputable def pinCoveringPoly : Fin (m * m + 1) → MvPolynomial (Fin (2 ^ m * 2 ^ m + 1)) R :=
  Fin.lastCases
    (rename (fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc)
      (pinNormPoly ε • twistedMatrix (genericElement ε)).det)
    fun i => rename (fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc)
      (pinNormPoly ε * twistedPoly ε i)

omit [Invertible (2 : R)] in
private theorem aeval_rename_pinNormPoly {T : Type*} [CommRing T] [Algebra R T]
    (g : GL (Fin (2 ^ m)) T) :
    aeval (coordinates g) (rename (fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc)
      (pinNormPoly ε)) = pinNorm (firstColumn ε g) := by
  have h : (coordinates g ∘ fun k => (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc) =
      fun k => firstColumn ε g k := funext fun k => by
    simp only [Function.comp_apply, coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]
    rfl
  rw [aeval_rename, h, aeval_pinNormPoly]

/-- The covering polynomials of the Pin group evaluate to the coordinates of the covering map. -/
theorem aeval_pinCoveringPoly (g : (pinGroup ε hε).points S) (i : Fin (m * m + 1)) :
    aeval (coordinates g.val) (pinCoveringPoly ε i) = coordinates (pinCovering hε S g).val i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pinCoveringPoly, Fin.lastCases_last, coordinates_last, aeval_rename, AlgHom.map_det]
    set U := (pinCovering hε S g).val
    have hM : (aeval (coordinates g.val ∘ fun k =>
        (finProdFinEquiv (k, ⟨0, Nat.two_pow_pos m⟩)).castSucc) :
          MvPolynomial (Fin (2 ^ m)) R →ₐ[R] S).mapMatrix
            (pinNormPoly ε • twistedMatrix (genericElement ε)) = U.val := by
      ext a b
      have h := aeval_rename_twistedPoly (ε := ε) g.val (finProdFinEquiv (a, b))
      have hn := aeval_rename_pinNormPoly (ε := ε) g.val
      rw [aeval_rename] at h hn
      simp only [twistedPoly, vecOfMatrix, Equiv.symm_apply_apply] at h
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, h, hn]
      rfl
    rw [hM]
    have hiso := (pinCovering hε S g).2
    change U.valᵀ * Matrix.diagonal (algebraMap R S ∘ ε) * U.val =
      Matrix.diagonal (algebraMap R S ∘ ε) at hiso
    have hdet := congrArg Matrix.det hiso
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    have hΛ : IsUnit (Matrix.diagonal (algebraMap R S ∘ ε)).det := by
      rw [Matrix.det_diagonal]
      exact IsUnit.prod_univ_iff.mpr fun i => (hε i).map (algebraMap R S)
    have hsq : U.val.det * U.val.det = 1 := by
      have h' : (U.val.det * U.val.det) * (Matrix.diagonal (algebraMap R S ∘ ε)).det =
          1 * (Matrix.diagonal (algebraMap R S ∘ ε)).det := by linear_combination hdet
      exact hΛ.mul_right_cancel h'
    have hU : U.det * U.det = 1 := Units.ext (by
      rw [Units.val_mul, GeneralLinearGroup.val_det_apply, Units.val_one]
      exact hsq)
    rw [inv_eq_of_mul_eq_one_right hU, GeneralLinearGroup.val_det_apply]
  · rw [pinCoveringPoly, Fin.lastCases_castSucc, map_mul, map_mul, aeval_rename_pinNormPoly,
      aeval_rename_twistedPoly, coordinates_castSucc]
    rfl

end Polynomials

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
