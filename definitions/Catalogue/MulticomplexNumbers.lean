import Catalogue.Support.Hypercomplex

/-! The multicomplex numbers and their maps: O000308 (Multicomplex numbers), M001037 (Multicomplex
multiplication), M001038 (Multicomplex squaring), M001039 (Multicomplex conjugation), M001040
(Multicomplex norm), and M001041 (Multicomplex inverse).

The algebra `ℂ_n(R) := R[i_1, …, i_n]/(i_1^2 + 1, …, i_n^2 + 1)` is given by its structure
constants in the basis `e_S := ∏_{s ∈ S} i_s`, `S ⊆ {1, …, n}`, ordered by `∑ s ∈ S, 2^(s-1)`:
the basis element with index `a` has as `S` the binary digits of `a`, digit `s` (from `0`)
standing for `i_{s+1}`, and `e_S e_T := (-1)^|S ∩ T| e_{S △ T}`, where the index of `S △ T` is
the exclusive or of the indices of `S` and `T`. The product is associative and commutative with
identity `e_∅`, which makes `ℂ_n(R)` a commutative `R`-algebra. The basis of `ℂ_{n-1}(R)`, the
indices below `2^(n-1)`, followed by its products with `i_n` is the basis of `ℂ_n(R)`, so that an
element is `z₁ + z₂ i_n` with `z₁, z₂ ∈ ℂ_{n-1}(R)` given by the first and the second half of its
coordinates. The conjugation and the norm need `n ≥ 1`, and the inverse is defined by recursion
on `n` over a field. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The sign `(-1)^|S ∩ T|` of the product `e_S e_T`, where `S` and `T` are the sets of binary
digits of `a` and `b`. -/
def MulticomplexNumbers.sign (n : ℕ) (R : Type*) [CommRing R] (a b : ℕ) : R :=
  (-1) ^ (univ.filter fun s : Fin n => a.testBit s ∧ b.testBit s).card

/-- The structure constants of `ℂ_n(R)` in the basis `e_S`:
`e_S e_T := (-1)^|S ∩ T| e_{S △ T}`, where the index of `S △ T` is the exclusive or of the
indices of `S` and `T`. -/
def MulticomplexNumbers.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ n) (2 ^ n) (2 ^ n) R :=
  fun a b c => if (a : ℕ) ^^^ (b : ℕ) = c then MulticomplexNumbers.sign n R a b else 0

/-- The multicomplex numbers `ℂ_n(R) := R[i_1, …, i_n]/(i_1^2 + 1, …, i_n^2 + 1)` with `n`
commuting imaginary units over a commutative ring `R`, with the basis `e_S := ∏_{s ∈ S} i_s` and
the product `e_S e_T = (-1)^|S ∩ T| e_{S △ T}`. -/
abbrev MulticomplexNumbers (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (MulticomplexNumbers.tensor n R)

/-- The basis `e_S` of `ℂ_n(R)`, where `e_S` has the index `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def MulticomplexNumbers.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ n)) R (MulticomplexNumbers n R) :=
  StructAlg.basis

namespace MulticomplexNumbers

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem neg_one_pow_card_filter {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (-1 : R) ^ (univ.filter P).card = ∏ x, if P x then -1 else 1 := by
  rw [prod_ite]
  simp

/-- The signs form a cocycle, which makes the product associative. -/
theorem sign_cocycle (a b c : ℕ) :
    sign n R a b * sign n R (a ^^^ b) c = sign n R b c * sign n R a (b ^^^ c) := by
  simp only [sign, neg_one_pow_card_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  simp only [Nat.testBit_xor]
  cases a.testBit s <;> cases b.testBit s <;> cases c.testBit s <;> simp

/-- The structure constants are symmetric, which makes the product commutative. -/
theorem tensor_comm (i j k : Fin (2 ^ n)) : tensor n R i j k = tensor n R j i k := by
  simp only [tensor, sign, Nat.xor_comm (i : ℕ), and_comm]

/-- The basis element `e_∅` is a left identity. -/
theorem tensor_zero_left (j k : Fin (2 ^ n)) :
    tensor n R ⟨0, Nat.two_pow_pos _⟩ j k = if j = k then 1 else 0 := by
  simp [tensor, sign, Fin.ext_iff]

/-- The basis element `e_∅` is a right identity. -/
theorem tensor_zero_right (i k : Fin (2 ^ n)) :
    tensor n R i ⟨0, Nat.two_pow_pos _⟩ k = if i = k then 1 else 0 := by
  simp [tensor, sign, Fin.ext_iff]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc (i j k l : Fin (2 ^ n)) :
    ∑ m, tensor n R i j m * tensor n R m k l = ∑ m, tensor n R j k m * tensor n R i m l := by
  rw [sum_eq_single ⟨(i : ℕ) ^^^ j, Nat.xor_lt_two_pow i.2 j.2⟩
      (fun m _ hm => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hm)]) (by simp),
    sum_eq_single ⟨(j : ℕ) ^^^ k, Nat.xor_lt_two_pow j.2 k.2⟩
      (fun m _ hm => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hm)]) (by simp)]
  simp only [tensor, ↓reduceIte, Nat.xor_assoc, mul_ite, mul_zero]
  split_ifs
  · exact sign_cocycle _ _ _
  · rfl

private theorem mul_comm' (x y : MulticomplexNumbers n R) : x * y = y * x :=
  StructAlg.ext fun k => by
    rw [StructAlg.mul_apply, StructAlg.mul_apply, Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [tensor_comm]; ring

end MulticomplexNumbers

/-- `ℂ_n(R)` is a commutative ring with identity `e_∅`. -/
noncomputable instance MulticomplexNumbers.instCommRing (n : ℕ) (R : Type*) [CommRing R] :
    CommRing (MulticomplexNumbers n R) :=
  { StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
      (StructAlg.basis_mul_of_tensor MulticomplexNumbers.tensor_zero_left)
      (StructAlg.mul_basis_of_tensor MulticomplexNumbers.tensor_zero_right)
      (StructAlg.mul_assoc_of_tensor MulticomplexNumbers.tensor_assoc) with
    mul_comm := MulticomplexNumbers.mul_comm' }

/-- `ℂ_n(R)` is a commutative `R`-algebra. -/
noncomputable instance MulticomplexNumbers.instAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    Algebra R (MulticomplexNumbers n R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Multicomplex multiplication, the bilinear map `(x, y) ↦ xy` of `ℂ_n(R)`, whose coordinates
are `z_U := ∑_{S △ T = U} (-1)^|S ∩ T| x_S y_T`. -/
noncomputable def multicomplexMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    MulticomplexNumbers n R →ₗ[R] MulticomplexNumbers n R →ₗ[R] MulticomplexNumbers n R :=
  LinearMap.mul R (MulticomplexNumbers n R)

/-- Multicomplex squaring `x ↦ x^2 := xx`: the coordinates `∑_{S △ T = U} (-1)^|S ∩ T| x_S x_T` of
`x^2` in the basis `e_S` as polynomials in the coordinates of `x`. -/
noncomputable def multicomplexSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin (2 ^ n)) R :=
  diagonalPolynomial (MulticomplexNumbers.basis n R) (MulticomplexNumbers.basis n R)
    (LinearMap.mul R (MulticomplexNumbers n R))

/-- The multicomplex conjugation `z₁ + z₂ i_n ↦ z₁ - z₂ i_n` for `n ≥ 1`, which negates the
coordinates of the `e_S` with `n ∈ S`, the indices whose binary digit `n - 1` is `1`. -/
noncomputable def multicomplexConjugation (n : ℕ) (R : Type*) [CommRing R] (_hn : 0 < n) :
    MulticomplexNumbers n R →ₗ[R] MulticomplexNumbers n R :=
  Hypercomplex.diagonalMap (MulticomplexNumbers.basis n R) fun a =>
    if (a : ℕ).testBit (n - 1) then -1 else 1

/-- The multicomplex norm `N(Z) := Z Z† = z₁^2 + z₂^2` of `Z = z₁ + z₂ i_n` for `n ≥ 1`, an element
of `ℂ_{n-1}(R)`: its coordinates in the basis of `ℂ_{n-1}(R)` as polynomials in the coordinates of
`Z`, where `z₁` and `z₂` have the first and the second half of the coordinates of `Z`, so that
`N_k = ∑ a b, T a b k (z₁_a z₁_b + z₂_a z₂_b)` with the structure constants `T` of `ℂ_{n-1}(R)`. -/
noncomputable def multicomplexNorm (n : ℕ) (R : Type*) [CommRing R] (hn : 0 < n) :
    Fin (2 ^ (n - 1)) → MvPolynomial (Fin (2 ^ n)) R :=
  have h : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  let z₁ : Fin (2 ^ (n - 1)) → MvPolynomial (Fin (2 ^ n)) R := fun a => X ⟨a, by have := a.2; omega⟩
  let z₂ : Fin (2 ^ (n - 1)) → MvPolynomial (Fin (2 ^ n)) R :=
    fun a => X ⟨2 ^ (n - 1) + a, by have := a.2; omega⟩
  fun k => ∑ a, ∑ b, C (MulticomplexNumbers.tensor (n - 1) R a b k) * (z₁ a * z₁ b + z₂ a * z₂ b)

/-- The inverse in `ℂ_n(K)` over a field `K`, on coordinates, by recursion on `n`: for `n = 0` the
inverse in `K`, and for `Z = z₁ + z₂ i_{n+1}` the element
`Z⁻¹ := N(Z)⁻¹ Z† = N(Z)⁻¹ z₁ - (N(Z)⁻¹ z₂) i_{n+1}`, where `N(Z) := z₁^2 + z₂^2` is inverted in
`ℂ_n(K)` by the same rule and the products are computed with the structure constants of
`ℂ_n(K)`. -/
noncomputable def MulticomplexNumbers.inv {K : Type*} [Field K] :
    (n : ℕ) → (Fin (2 ^ n) → K) → (Fin (2 ^ n) → K)
  | 0, z => fun _ => (z ⟨0, Nat.two_pow_pos 0⟩)⁻¹
  | n + 1, z =>
    have h : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    let z₁ : Fin (2 ^ n) → K := fun a => z ⟨a, by have := a.2; omega⟩
    let z₂ : Fin (2 ^ n) → K := fun a => z ⟨2 ^ n + a, by have := a.2; omega⟩
    let T := MulticomplexNumbers.tensor n K
    let w := MulticomplexNumbers.inv n (T.eval z₁ z₁ + T.eval z₂ z₂)
    fun c => if hc : (c : ℕ) < 2 ^ n then T.eval w z₁ ⟨c, hc⟩
      else -T.eval w z₂ ⟨c - 2 ^ n, by have := c.2; omega⟩

/-- The multicomplex inverse `Z⁻¹ := N(Z)⁻¹ Z†`, with `N(Z)` inverted in `ℂ_{n-1}` by the same
rule and the inverse in the field for `n = 0` (`MulticomplexNumbers.inv`), as rational functions of
the coordinates of `Z` over a field `F`. -/
noncomputable def multicomplexInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ n) → StraightLine.Division.RatFun (2 ^ n) F :=
  MulticomplexNumbers.inv n (StraightLine.Division.vars (2 ^ n) F)

end Catalogue
