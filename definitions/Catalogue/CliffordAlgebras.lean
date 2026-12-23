import Catalogue.Basic

/-! The Clifford algebras `Cl_{p,q}(R)` and their maps: O000127 (Clifford algebras), M000327
(Clifford product), M000691 (Clifford squaring), and M000693 (Clifford reversion).

The algebra `Cl_{p,q}(R)` is given by its structure constants in the basis of blades `e_S`,
`S ⊆ {1, …, p + q}`, ordered by `∑ s ∈ S, 2^(s-1)`. The blade with index `a` therefore has as
`S` the binary digits of `a`, with digit `s` (from `0`) standing for the generator `e_{s+1}`, and
the symmetric difference of two blades is the exclusive or of their indices. The product is
associative with identity `e_∅`, which makes `Cl_{p,q}(R)` an `R`-algebra. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The sign `(-1)^N(S, T) ε(S ∩ T)` of the product `e_S e_T`, where `S` and `T` are the sets of
binary digits of `a` and `b` (digit `s` standing for the generator `e_{s+1}`): `N(S, T)` counts
the pairs `(s, t) ∈ S × T` with `s > t`, and `ε(S ∩ T)` is `-1` raised to the number of elements
of `S ∩ T` whose generators square to `-1`, the digits `s ≥ p`. -/
def CliffordAlgebras.sign (p q : ℕ) (R : Type*) [CommRing R] (a b : ℕ) : R :=
  (-1) ^ (univ.filter fun st : Fin (p + q) × Fin (p + q) =>
      st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card *
    (-1) ^ (univ.filter fun s : Fin (p + q) => p ≤ (s : ℕ) ∧ a.testBit s ∧ b.testBit s).card

/-- The structure constants of `Cl_{p,q}(R)` in the basis of blades:
`e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`, where the index of `S △ T` is the exclusive or of
the indices of `S` and `T`. -/
def CliffordAlgebras.tensor (p q : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ (p + q)) (2 ^ (p + q)) (2 ^ (p + q)) R :=
  fun a b c => if (a : ℕ) ^^^ (b : ℕ) = c then CliffordAlgebras.sign p q R a b else 0

/-- The Clifford algebra `Cl_{p,q}(R)` of the quadratic form
`x_1^2 + ⋯ + x_p^2 - x_{p+1}^2 - ⋯ - x_{p+q}^2` over a commutative ring `R`, with the basis of
blades `e_S` and the product `e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`. -/
abbrev CliffordAlgebras (p q : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (CliffordAlgebras.tensor p q R)

/-- The basis of blades `e_S` of `Cl_{p,q}(R)`, where `e_S` has the index `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def CliffordAlgebras.basis (p q : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (p + q))) R (CliffordAlgebras p q R) :=
  StructAlg.basis

namespace CliffordAlgebras

variable {p q : ℕ} {R : Type*} [CommRing R]

private theorem neg_one_pow_card_filter {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (-1 : R) ^ (univ.filter P).card = ∏ x, if P x then -1 else 1 := by
  rw [prod_ite]
  simp

/-- The sign of a product with `e_∅` on the left is `1`. -/
theorem sign_zero_left (b : ℕ) : sign p q R 0 b = 1 := by
  simp [sign]

/-- The sign of a product with `e_∅` on the right is `1`. -/
theorem sign_zero_right (a : ℕ) : sign p q R a 0 = 1 := by
  simp [sign]

private theorem pair_factor (A B B' C' : Bool) (h : Prop) [Decidable h] :
    ((if h ∧ A = true ∧ B' = true then -1 else 1 : R) *
        if h ∧ (A ^^ B) = true ∧ C' = true then -1 else 1) =
      (if h ∧ B = true ∧ C' = true then -1 else 1) *
        if h ∧ A = true ∧ (B' ^^ C') = true then -1 else 1 := by
  by_cases hh : h <;> cases A <;> cases B <;> cases B' <;> cases C' <;> simp [hh]

/-- The signs form a cocycle, which makes the product associative. -/
theorem sign_cocycle (a b c : ℕ) :
    sign p q R a b * sign p q R (a ^^^ b) c = sign p q R b c * sign p q R a (b ^^^ c) := by
  have key : ∀ x y z w x' y' z' w' : R, x * z = x' * z' → y * w = y' * w' →
      x * y * (z * w) = x' * y' * (z' * w') := fun x y z w x' y' z' w' h₁ h₂ => by
    rw [mul_mul_mul_comm, h₁, h₂, mul_mul_mul_comm]
  simp only [sign, neg_one_pow_card_filter]
  refine key _ _ _ _ _ _ _ _ ?_ ?_ <;> rw [← prod_mul_distrib, ← prod_mul_distrib]
  · refine prod_congr rfl fun st _ => ?_
    simp only [Nat.testBit_xor]
    exact pair_factor _ _ _ _ _
  · refine prod_congr rfl fun s _ => ?_
    simp only [Nat.testBit_xor]
    exact pair_factor _ _ _ _ _

/-- The blade `e_∅` is a left identity. -/
theorem tensor_zero_left (j k : Fin (2 ^ (p + q))) :
    tensor p q R ⟨0, Nat.two_pow_pos _⟩ j k = if j = k then 1 else 0 := by
  simp [tensor, sign_zero_left, Fin.ext_iff]

/-- The blade `e_∅` is a right identity. -/
theorem tensor_zero_right (i k : Fin (2 ^ (p + q))) :
    tensor p q R i ⟨0, Nat.two_pow_pos _⟩ k = if i = k then 1 else 0 := by
  simp [tensor, sign_zero_right, Fin.ext_iff]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc (i j k l : Fin (2 ^ (p + q))) :
    ∑ m, tensor p q R i j m * tensor p q R m k l = ∑ m, tensor p q R j k m * tensor p q R i m l := by
  rw [sum_eq_single ⟨(i : ℕ) ^^^ j, Nat.xor_lt_two_pow i.2 j.2⟩
      (fun m _ hm => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hm)]) (by simp),
    sum_eq_single ⟨(j : ℕ) ^^^ k, Nat.xor_lt_two_pow j.2 k.2⟩
      (fun m _ hm => by simp [tensor, Ne.symm (Fin.val_ne_of_ne hm)]) (by simp)]
  simp only [tensor, ↓reduceIte, Nat.xor_assoc, mul_ite, mul_zero]
  split_ifs
  · exact sign_cocycle _ _ _
  · rfl

end CliffordAlgebras

/-- `Cl_{p,q}(R)` is an associative ring with identity `e_∅`. -/
noncomputable instance CliffordAlgebras.instRing (p q : ℕ) (R : Type*) [CommRing R] :
    Ring (CliffordAlgebras p q R) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor CliffordAlgebras.tensor_zero_left)
    (StructAlg.mul_basis_of_tensor CliffordAlgebras.tensor_zero_right)
    (StructAlg.mul_assoc_of_tensor CliffordAlgebras.tensor_assoc)

/-- `Cl_{p,q}(R)` is an associative unital `R`-algebra. -/
noncomputable instance CliffordAlgebras.instAlgebra (p q : ℕ) (R : Type*) [CommRing R] :
    Algebra R (CliffordAlgebras p q R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The Clifford product, the bilinear map `(x, y) ↦ xy` of `Cl_{p,q}(R)`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T`. -/
noncomputable def cliffordProduct (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  LinearMap.mul R (CliffordAlgebras p q R)

/-- Squaring in `Cl_{p,q}(R)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of blades as
polynomials in the coordinates of `x`. -/
noncomputable def cliffordSquaring (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin (2 ^ (p + q))) R :=
  diagonalPolynomial (CliffordAlgebras.basis p q R) (CliffordAlgebras.basis p q R)
    (LinearMap.mul R (CliffordAlgebras p q R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S e_S` of `Cl_{p,q}(R)`, the linear map that
multiplies each blade `e_S` by `(-1)^(|S|(|S|-1)/2)`, where `|S|` is the number of binary digits
of its index. -/
noncomputable def cliffordReversion (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  (CliffordAlgebras.basis p q R).constr R fun a =>
    let k := (univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card
    (-1 : R) ^ (k * (k - 1) / 2) • CliffordAlgebras.basis p q R a

end Catalogue
