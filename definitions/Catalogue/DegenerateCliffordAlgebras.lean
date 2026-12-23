import Catalogue.CliffordAlgebras
import Catalogue.Support.CliffordLie

/-! The degenerate Clifford algebras `Cl_{p,q,r}(R)` and their maps: O000340 (Degenerate Clifford
algebras), M001200 (Degenerate Clifford product), M001201 (Degenerate Clifford squaring), M001202
(Degenerate Clifford reversion), M001203 (Degenerate Clifford outer product), M001204 (Degenerate
Clifford inner product), M001205 (Degenerate Clifford sandwich product), M001606 (Degenerate
Clifford squared bulk norm), and M001607 (Degenerate Clifford inverse).

The algebra `Cl_{p,q,r}(R)` is given by its structure constants in the basis of blades `e_S`,
`S ⊆ {1, …, p + q + r}`, ordered by `∑ s ∈ S, 2^(s-1)`, so that the blade with index `a` has as
`S` the binary digits of `a`, digit `s` (from `0`) standing for the generator `e_{s+1}`. The first
`r` generators square to `0`, the next `p` to `1`, and the last `q` to `-1`. The product is
associative with identity `e_∅`, which makes `Cl_{p,q,r}(R)` an `R`-algebra, and for `r = 0` its
structure constants are those of `Cl_{p,q}(R)` (`DegenerateCliffordAlgebras.tensor_zero`).

The sandwich product takes an element of the even subalgebra by its coordinates in the blades of
even grade in increasing order (the `k`-th of them has index `Blade.even (p + q + r) k`) and a
vector by its coordinates in `e_1, …, e_{p+q+r}`; its variables are these coordinates in this
order. The inverse is defined over a field. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The square `ε_{i+1}` of the generator `e_{i+1}` of `Cl_{p,q,r}(R)`: `0` for the first `r`
generators, `1` for the next `p`, and `-1` for the last `q`. -/
def DegenerateCliffordAlgebras.square (p q r : ℕ) (R : Type*) [CommRing R] (i : Fin (p + q + r)) :
    R :=
  if (i : ℕ) < r then 0 else if (i : ℕ) < r + p then 1 else -1

/-- The sign `(-1)^N(S, T) ε(S ∩ T)` of the product `e_S e_T`, where `S` and `T` are the sets of
binary digits of `a` and `b`: `N(S, T)` counts the pairs `(s, t) ∈ S × T` with `s > t`, and
`ε(S ∩ T)` is the product of the squares of the generators in `S ∩ T`. -/
def DegenerateCliffordAlgebras.sign (p q r : ℕ) (R : Type*) [CommRing R] (a b : ℕ) : R :=
  (-1) ^ (univ.filter fun st : Fin (p + q + r) × Fin (p + q + r) =>
      st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card *
    ∏ s : Fin (p + q + r),
      if a.testBit s ∧ b.testBit s then DegenerateCliffordAlgebras.square p q r R s else 1

/-- The structure constants of `Cl_{p,q,r}(R)` in the basis of blades:
`e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`, where the index of `S △ T` is the exclusive or of
the indices of `S` and `T`. -/
def DegenerateCliffordAlgebras.tensor (p q r : ℕ) (R : Type*) [CommRing R] :
    Tensor (2 ^ (p + q + r)) (2 ^ (p + q + r)) (2 ^ (p + q + r)) R :=
  fun a b c => if (a : ℕ) ^^^ (b : ℕ) = c then DegenerateCliffordAlgebras.sign p q r R a b else 0

/-- The degenerate Clifford algebra `Cl_{p,q,r}(R)` over a commutative ring `R`, the Clifford
algebra of the quadratic form `x_{r+1}^2 + ⋯ + x_{r+p}^2 - x_{r+p+1}^2 - ⋯ - x_{p+q+r}^2`, with
the basis of blades `e_S` and the product `e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`. -/
abbrev DegenerateCliffordAlgebras (p q r : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (DegenerateCliffordAlgebras.tensor p q r R)

/-- The basis of blades `e_S` of `Cl_{p,q,r}(R)`, where `e_S` has the index `∑ s ∈ S, 2^(s-1)`. -/
noncomputable def DegenerateCliffordAlgebras.basis (p q r : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ (p + q + r))) R (DegenerateCliffordAlgebras p q r R) :=
  StructAlg.basis

namespace DegenerateCliffordAlgebras

variable {p q r : ℕ} {R : Type*} [CommRing R]

/-- The coordinates in the basis of blades are the entries. -/
@[simp] theorem basis_repr (x : DegenerateCliffordAlgebras p q r R) (k : Fin (2 ^ (p + q + r))) :
    (basis p q r R).repr x k = x k := rfl

/-- The structure tensor of `Cl_{p,q,r}(R)` in the basis of blades is `tensor p q r R`. -/
theorem structureTensor_basis : structureTensor (basis p q r R) = tensor p q r R :=
  StructAlg.structureTensor_basis

/-- The structure constants are those of the Clifford algebra whose generators square to
`square p q r R`. -/
theorem tensor_eq : tensor p q r R = Blade.tensor (square p q r R) := rfl

/-- For `r = 0` the signs are those of `Cl_{p,q}(R)`. -/
theorem sign_zero (a b : ℕ) : sign p q 0 R a b = CliffordAlgebras.sign p q R a b := by
  simp only [sign, CliffordAlgebras.sign, Blade.neg_one_pow_card_filter]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  simp only [square, Nat.not_lt_zero, ↓reduceIte, zero_add]
  by_cases hs : (s : ℕ) < p
  · simp [hs, Nat.not_le.mpr hs]
  · simp [hs, Nat.le_of_not_lt hs]

/-- For `r = 0` the structure constants are those of the Clifford algebra `Cl_{p,q}(R)`, with the
same basis of blades. -/
theorem tensor_zero : tensor p q 0 R = CliffordAlgebras.tensor p q R := by
  funext a b c
  simp only [tensor, CliffordAlgebras.tensor, sign_zero]

/-- A ring homomorphism maps the structure constants over `R` to those over its target. -/
theorem map_tensor {S : Type*} [CommRing S] (f : R →+* S) (a b c : Fin (2 ^ (p + q + r))) :
    f (tensor p q r R a b c) = tensor p q r S a b c := by
  simp only [tensor_eq, Blade.tensor, apply_ite f, map_zero, Blade.map_sign]
  congr 3
  funext i
  simp only [Function.comp_apply, square, apply_ite f, map_zero, map_one, map_neg]

end DegenerateCliffordAlgebras

/-- `Cl_{p,q,r}(R)` is an associative ring with identity `e_∅`. -/
noncomputable instance DegenerateCliffordAlgebras.instRing (p q r : ℕ) (R : Type*) [CommRing R] :
    Ring (DegenerateCliffordAlgebras p q r R) :=
  StructAlg.ring (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩)
    (StructAlg.basis_mul_of_tensor (Blade.tensor_zero_left _))
    (StructAlg.mul_basis_of_tensor (Blade.tensor_zero_right _))
    (StructAlg.mul_assoc_of_tensor (Blade.tensor_assoc _))

/-- `Cl_{p,q,r}(R)` is an associative unital `R`-algebra. -/
noncomputable instance DegenerateCliffordAlgebras.instAlgebra (p q r : ℕ) (R : Type*)
    [CommRing R] : Algebra R (DegenerateCliffordAlgebras p q r R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The product of `Cl_{p,q,r}(R)`, the bilinear map `(x, y) ↦ xy`, whose coordinates are
`z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T`. -/
noncomputable def degenerateCliffordProduct (p q r : ℕ) (R : Type*) [CommRing R] :
    DegenerateCliffordAlgebras p q r R →ₗ[R] DegenerateCliffordAlgebras p q r R →ₗ[R]
      DegenerateCliffordAlgebras p q r R :=
  LinearMap.mul R (DegenerateCliffordAlgebras p q r R)

/-- Squaring in `Cl_{p,q,r}(R)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of blades
as polynomials in the coordinates of `x`. -/
noncomputable def degenerateCliffordSquaring (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q + r)) → MvPolynomial (Fin (2 ^ (p + q + r))) R :=
  diagonalPolynomial (DegenerateCliffordAlgebras.basis p q r R)
    (DegenerateCliffordAlgebras.basis p q r R)
    (LinearMap.mul R (DegenerateCliffordAlgebras p q r R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S e_S` of `Cl_{p,q,r}(R)`, the linear map that
multiplies each blade `e_S` by `(-1)^(|S|(|S|-1)/2)`, where `|S|` is the number of binary digits
of its index. -/
noncomputable def degenerateCliffordReversion (p q r : ℕ) (R : Type*) [CommRing R] :
    DegenerateCliffordAlgebras p q r R →ₗ[R] DegenerateCliffordAlgebras p q r R :=
  (DegenerateCliffordAlgebras.basis p q r R).constr R fun a =>
    let k := (univ.filter fun s : Fin (p + q + r) => (a : ℕ).testBit s).card
    (-1 : R) ^ (k * (k - 1) / 2) • DegenerateCliffordAlgebras.basis p q r R a

/-- The outer product of `Cl_{p,q,r}(R)`, the bilinear map with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`: the products of blades with disjoint index
sets, whose indices `a` and `b` have no common binary digit. -/
noncomputable def degenerateCliffordOuterProduct (p q r : ℕ) (R : Type*) [CommRing R] :
    DegenerateCliffordAlgebras p q r R →ₗ[R] DegenerateCliffordAlgebras p q r R →ₗ[R]
      DegenerateCliffordAlgebras p q r R :=
  tensorBilin fun a b c =>
    if (a : ℕ) &&& (b : ℕ) = 0 ∧ (a : ℕ) ||| (b : ℕ) = c then
      (-1) ^ (univ.filter fun st : Fin (p + q + r) × Fin (p + q + r) =>
        st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card
    else 0

/-- The inner product of `Cl_{p,q,r}(R)`, the bilinear map with coordinates
`z_U := ∑_{S △ T = U, S ⊆ T or T ⊆ S} (-1)^N(S, T) ε(S ∩ T) x_S y_T`: the products of blades one
of whose index sets contains the other, that is, whose indices `a` and `b` satisfy
`a &&& b = a` or `a &&& b = b`. -/
noncomputable def degenerateCliffordInnerProduct (p q r : ℕ) (R : Type*) [CommRing R] :
    DegenerateCliffordAlgebras p q r R →ₗ[R] DegenerateCliffordAlgebras p q r R →ₗ[R]
      DegenerateCliffordAlgebras p q r R :=
  tensorBilin fun a b c =>
    if (a : ℕ) ^^^ (b : ℕ) = c ∧ ((a : ℕ) &&& (b : ℕ) = a ∨ (a : ℕ) &&& (b : ℕ) = b) then
      DegenerateCliffordAlgebras.sign p q r R a b
    else 0

/-- The sandwich product `w := ⟨V x Ṽ⟩_1` of `Cl_{p,q,r}(R)` for an even element
`V = ∑_k V_k e_{S_k}`, where `S_k` is the `k`-th subset of even size in increasing order, and a
vector `x = ∑_i x_i e_i`: the coordinates of `w` in `e_1, …, e_{p+q+r}` as polynomials in the
coordinates of `V` followed by those of `x`. The product is computed in `Cl_{p,q,r}` over the
polynomial ring, and `⟨y⟩_1` keeps the coordinates of `y` at the generators. The record asks for
`p + q + r ≥ 1`; the definition also allows `p + q + r = 0`, where there is no vector coordinate. -/
noncomputable def degenerateCliffordSandwichProduct (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin (p + q + r) → MvPolynomial (Fin (2 ^ (p + q + r - 1) + (p + q + r))) R :=
  let S := MvPolynomial (Fin (2 ^ (p + q + r - 1) + (p + q + r))) R
  let V : DegenerateCliffordAlgebras p q r S := ∑ k, (X (Fin.castAdd (p + q + r) k) : S) •
    DegenerateCliffordAlgebras.basis p q r S (Blade.evenIndex (p + q + r) k)
  let x : DegenerateCliffordAlgebras p q r S := ∑ i, (X (Fin.natAdd (2 ^ (p + q + r - 1)) i) : S) •
    DegenerateCliffordAlgebras.basis p q r S (Blade.vector (p + q + r) i)
  fun i => (DegenerateCliffordAlgebras.basis p q r S).repr
    (V * x * degenerateCliffordReversion p q r S V) (Blade.vector (p + q + r) i)

/-- The squared bulk norm `‖x‖² := ∑_{S ∩ {1, …, r} = ∅} ε(S) x_S^2` of `Cl_{p,q,r}(R)`, where
`ε(S)` is the product of the squares of the generators in `S`, as a polynomial in the coordinates
of `x`; the sum runs over the blades without a null generator, whose indices have no binary digit
below `r`. -/
noncomputable def degenerateCliffordSquaredBulkNorm (p q r : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ (p + q + r))) R :=
  fun _ => ∑ a : Fin (2 ^ (p + q + r)),
    if ∀ s : Fin (p + q + r), (s : ℕ) < r → (a : ℕ).testBit s = false then
      C (∏ s : Fin (p + q + r),
        if (a : ℕ).testBit s then DegenerateCliffordAlgebras.square p q r R s else 1) * X a ^ 2
    else 0

/-- The inverse `x⁻¹ := L_x⁻¹ u` in `Cl_{p,q,r}(F)` over a field `F`, where `L_x` is the matrix of
left multiplication by `x` in the basis of blades and `u` the coordinate vector of `1`: its
coordinates as rational functions of the coordinates of `x`. -/
noncomputable def degenerateCliffordInverse (p q r : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (p + q + r)) → StraightLine.Division.RatFun (2 ^ (p + q + r)) F :=
  inverseRational (DegenerateCliffordAlgebras.basis p q r F)

/-- The coordinates of the reversion of `x`: the coordinate at `e_S` is multiplied by
`(-1)^(|S|(|S|-1)/2)`. -/
theorem degenerateCliffordReversion_apply {p q r : ℕ} {R : Type*} [CommRing R]
    (x : DegenerateCliffordAlgebras p q r R) (a : Fin (2 ^ (p + q + r))) :
    degenerateCliffordReversion p q r R x a =
      (-1) ^ ((univ.filter fun s : Fin (p + q + r) => (a : ℕ).testBit s).card *
        ((univ.filter fun s : Fin (p + q + r) => (a : ℕ).testBit s).card - 1) / 2) * x a :=
  StructAlg.constr_smul_basis_apply _ x a

/-- Evaluating the sandwich product at the coordinates `v` of `V` and `x` over `R` gives the
coordinates of `⟨V x Ṽ⟩_1` computed in `Cl_{p,q,r}(R)`, where `V` and `x` are given by their
coordinates in the basis of blades and `Ṽ` multiplies the coordinate of `V` at `e_S` by
`(-1)^(|S|(|S|-1)/2)`. -/
theorem eval_degenerateCliffordSandwichProduct {p q r : ℕ} {R : Type*} [CommRing R]
    (v : Fin (2 ^ (p + q + r - 1) + (p + q + r)) → R) (i : Fin (p + q + r)) :
    eval v (degenerateCliffordSandwichProduct p q r R i) =
      let V : DegenerateCliffordAlgebras p q r R := StructAlg.equivFun.symm fun a =>
        ∑ k, if Blade.evenIndex (p + q + r) k = a then v (Fin.castAdd (p + q + r) k) else 0
      let x : DegenerateCliffordAlgebras p q r R := StructAlg.equivFun.symm fun a =>
        ∑ j, if Blade.vector (p + q + r) j = a then v (Fin.natAdd (2 ^ (p + q + r - 1)) j) else 0
      let W : DegenerateCliffordAlgebras p q r R := StructAlg.equivFun.symm fun a =>
        (-1) ^ ((univ.filter fun s : Fin (p + q + r) => (a : ℕ).testBit s).card *
          ((univ.filter fun s : Fin (p + q + r) => (a : ℕ).testBit s).card - 1) / 2) * V a
      (V * x * W) (Blade.vector (p + q + r) i) := by
  have hT := DegenerateCliffordAlgebras.map_tensor (p := p) (q := q) (r := r) (eval v)
  have hsum : ∀ {ι : Type} [Fintype ι]
      (c : ι → MvPolynomial (Fin (2 ^ (p + q + r - 1) + (p + q + r))) R) (c' : ι → R)
      (e : ι → Fin (2 ^ (p + q + r))), (∀ j, eval v (c j) = c' j) → ∀ k : Fin (2 ^ (p + q + r)),
      eval v ((∑ j, c j • DegenerateCliffordAlgebras.basis p q r _ (e j) :
        DegenerateCliffordAlgebras p q r _) k) = ∑ j, if e j = k then c' j else 0 := by
    intro ι _ c c' e hc k
    simp only [StructAlg.sum_apply, StructAlg.smul_apply, DegenerateCliffordAlgebras.basis,
      StructAlg.basis_apply, map_sum, apply_ite (eval v), map_zero, hc, mul_ite, mul_one,
      mul_zero]
  have hV := hsum (fun k => X (Fin.castAdd (p + q + r) k)) (fun k => v (Fin.castAdd (p + q + r) k))
    (fun k => Blade.evenIndex _ k) (fun _ => eval_X _)
  have hx := hsum (fun k => X (Fin.natAdd (2 ^ (p + q + r - 1)) k))
    (fun k => v (Fin.natAdd (2 ^ (p + q + r - 1)) k)) (fun k => Blade.vector _ k)
    (fun _ => eval_X _)
  simp only [degenerateCliffordSandwichProduct, DegenerateCliffordAlgebras.basis_repr]
  refine StructAlg.map_mul_apply _ hT (StructAlg.map_mul_apply _ hT hV hx) (fun k => ?_) _
  rw [degenerateCliffordReversion_apply, map_mul, hV]
  simp only [map_pow, map_neg, map_one]
  rfl

end Catalogue
