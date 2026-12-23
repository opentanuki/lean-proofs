import Catalogue.DegenerateCliffordAlgebras

/-! The even Clifford algebras `Cl⁺_{p,q,r}(R)` and their maps: O000341 (Even Clifford algebras),
M001206 (Even Clifford product), M001207 (Even Clifford squaring), M001208 (Even Clifford
reversion), M001608 (Even Clifford squared norm), and M001609 (Even Clifford inverse).

The algebra `Cl⁺_{p,q,r}(R)` is spanned by the blades `e_S` of `Cl_{p,q,r}(R)` with `|S|` even, in
increasing order of `∑ s ∈ S, 2^(s-1)`, with the product of `Cl_{p,q,r}(R)`. The `k`-th of these
blades has the index `Blade.even (p + q + r) k = 2k + π(k)` among all blades, where `π(k)` is the
parity of the number of binary digits of `k`: these indices are increasing
(`Blade.even_strictMono`), of even grade (`Blade.parity_even`), and every index of even grade below
`2^(p+q+r)` is one of them (`Blade.even_div_two_of_parity`). The structure constants are those of
`Cl_{p,q,r}(R)` at these indices (`EvenCliffordAlgebras.tensor_eq_degenerate`), and the product is
associative with identity `e_∅`, which makes `Cl⁺_{p,q,r}(R)` an `R`-algebra.

The record asks for `p + q + r ≥ 1`. The definitions also cover `p + q + r = 0`, where the
dimension `2^(p+q+r-1)` is `1` with truncated subtraction and the algebra is `R`. The inverse is
defined over a field. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The structure constants of `Cl⁺_{p,q,r}(R)` in its basis of blades of even grade: the `k`-th
basis element is the blade with index `Blade.even (p + q + r) k`, and
`e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}` as in `Cl_{p,q,r}(R)`. -/
def EvenCliffordAlgebras.tensor (p q r : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ (p + q + r - 1)) (2 ^ (p + q + r - 1)) (2 ^ (p + q + r - 1)) R :=
  fun a b c =>
    if Blade.even (p + q + r) a ^^^ Blade.even (p + q + r) b = Blade.even (p + q + r) c then
      DegenerateCliffordAlgebras.sign p q r R (Blade.even (p + q + r) a) (Blade.even (p + q + r) b)
    else 0

/-- The even Clifford algebra `Cl⁺_{p,q,r}(R)` over a commutative ring `R`: the span of the blades
of even grade of the degenerate Clifford algebra `Cl_{p,q,r}(R)`, in increasing order of their
indices, with the product of `Cl_{p,q,r}(R)`. -/
abbrev EvenCliffordAlgebras (p q r : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (EvenCliffordAlgebras.tensor p q r R)

/-- The basis of blades `e_S` of even grade of `Cl⁺_{p,q,r}(R)`, ordered by
`∑ s ∈ S, 2^(s-1)`; the `k`-th is the blade with index `Blade.even (p + q + r) k`. -/
noncomputable def EvenCliffordAlgebras.basis (p q r : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (p + q + r - 1))) R (EvenCliffordAlgebras p q r R) :=
  StructAlg.basis

namespace EvenCliffordAlgebras

variable {p q r : ℕ} {R : Type*} [CommRing R]

/-- The coordinates in the basis of blades are the entries. -/
@[simp] theorem basis_repr (x : EvenCliffordAlgebras p q r R) (k : Fin (2 ^ (p + q + r - 1))) :
    (basis p q r R).repr x k = x k := rfl

/-- The structure tensor of `Cl⁺_{p,q,r}(R)` in its basis is `tensor p q r R`. -/
theorem structureTensor_basis : structureTensor (basis p q r R) = tensor p q r R :=
  StructAlg.structureTensor_basis

/-- The structure constants are those of `Cl_{p,q,r}(R)` at the blades of even grade. -/
theorem tensor_eq_degenerate (a b c : Fin (2 ^ (p + q + r - 1))) :
    tensor p q r R a b c = DegenerateCliffordAlgebras.tensor p q r R
      (Blade.evenIndex _ a) (Blade.evenIndex _ b) (Blade.evenIndex _ c) := rfl

/-- The structure constants are those of the even subalgebra of the Clifford algebra whose
generators square to `DegenerateCliffordAlgebras.square p q r R`. -/
theorem tensor_eq : tensor p q r R = Blade.evenTensor (DegenerateCliffordAlgebras.square p q r R) :=
  rfl

/-- A ring homomorphism maps the structure constants over `R` to those over its target. -/
theorem map_tensor {S : Type*} [CommRing S] (f : R →+* S) (a b c : Fin (2 ^ (p + q + r - 1))) :
    f (tensor p q r R a b c) = tensor p q r S a b c := by
  rw [tensor_eq_degenerate, DegenerateCliffordAlgebras.map_tensor, tensor_eq_degenerate]

end EvenCliffordAlgebras

/-- `Cl⁺_{p,q,r}(R)` is an associative ring with identity `e_∅`. -/
noncomputable instance EvenCliffordAlgebras.instRing (p q r : ℕ) (R : Type*) [CommRing R] :
    Ring (EvenCliffordAlgebras p q r R) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor (Blade.evenTensor_zero_left _))
    (StructAlg.mul_basis_of_tensor (Blade.evenTensor_zero_right _))
    (StructAlg.mul_assoc_of_tensor (Blade.evenTensor_assoc _))

/-- `Cl⁺_{p,q,r}(R)` is an associative unital `R`-algebra. -/
noncomputable instance EvenCliffordAlgebras.instAlgebra (p q r : ℕ) (R : Type*) [CommRing R] :
    Algebra R (EvenCliffordAlgebras p q r R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The product of `Cl⁺_{p,q,r}(R)`, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T` for the subsets `U` of even size. -/
noncomputable def evenCliffordProduct (p q r : ℕ) (R : Type*) [CommRing R] :
    EvenCliffordAlgebras p q r R →ₗ[R] EvenCliffordAlgebras p q r R →ₗ[R]
      EvenCliffordAlgebras p q r R :=
  LinearMap.mul R (EvenCliffordAlgebras p q r R)

/-- Squaring in `Cl⁺_{p,q,r}(R)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of blades
of even grade as polynomials in the coordinates of `x`. -/
noncomputable def evenCliffordSquaring (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q + r - 1)) → MvPolynomial (Fin (2 ^ (p + q + r - 1))) R :=
  diagonalPolynomial (EvenCliffordAlgebras.basis p q r R) (EvenCliffordAlgebras.basis p q r R)
    (LinearMap.mul R (EvenCliffordAlgebras p q r R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|/2) x_S e_S` of `Cl⁺_{p,q,r}(R)`, the linear map that
multiplies each blade `e_S` of even grade by `(-1)^(|S|/2)`, where `|S|` is the number of binary
digits of its index `Blade.even (p + q + r) k`. -/
noncomputable def evenCliffordReversion (p q r : ℕ) (R : Type*) [CommRing R] :
    EvenCliffordAlgebras p q r R →ₗ[R] EvenCliffordAlgebras p q r R :=
  (EvenCliffordAlgebras.basis p q r R).constr R fun k =>
    (-1 : R) ^ ((univ.filter fun s : Fin (p + q + r) =>
      (Blade.even (p + q + r) k).testBit s).card / 2) • EvenCliffordAlgebras.basis p q r R k

/-- The squared norm `N(x) := ∑_S ε(S) x_S^2` of `Cl⁺_{p,q,r}(R)`, where `S` runs over the subsets
of even size and `ε(S)` is the product of the squares of the generators in `S`, as a polynomial in
the coordinates of `x`. -/
noncomputable def evenCliffordSquaredNorm (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (p + q + r - 1))) R :=
  fun _ => ∑ k : Fin (2 ^ (p + q + r - 1)),
    C (∏ s : Fin (p + q + r), if (Blade.even (p + q + r) k).testBit s then
      DegenerateCliffordAlgebras.square p q r R s else 1) * X k ^ 2

/-- The inverse `x⁻¹ := L_x⁻¹ u` in `Cl⁺_{p,q,r}(F)` over a field `F`, where `L_x` is the matrix of
left multiplication by `x` in the basis of blades of even grade and `u` the coordinate vector of
`1`: its coordinates as rational functions of the coordinates of `x`. -/
noncomputable def evenCliffordInverse (p q r : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (p + q + r - 1)) → StraightLine.Division.RatFun (2 ^ (p + q + r - 1)) F :=
  inverseRational (EvenCliffordAlgebras.basis p q r F)

/-- The coordinates of the reversion of `x`: the coordinate at `e_S` is multiplied by
`(-1)^(|S|/2)`. -/
theorem evenCliffordReversion_apply {p q r : ℕ} {R : Type*} [CommRing R]
    (x : EvenCliffordAlgebras p q r R) (k : Fin (2 ^ (p + q + r - 1))) :
    evenCliffordReversion p q r R x k =
      (-1) ^ ((univ.filter fun s : Fin (p + q + r) =>
        (Blade.even (p + q + r) k).testBit s).card / 2) * x k :=
  StructAlg.constr_smul_basis_apply _ x k

end Catalogue
