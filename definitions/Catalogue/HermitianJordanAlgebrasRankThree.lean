import Catalogue.Support.JordanNonassociative
import OpenTanuki.Standard.CayleyDickson

/-! The Hermitian Jordan algebras of rank three over the real composition algebras and their
maps: O000231 (Hermitian Jordan algebras of rank three over the real composition algebras), M000481
(Jordan product of Hermitian 3 by 3 matrices over a real composition algebra), M000730 (Rank-three
Hermitian Jordan algebra squaring), M000731 (Rank-three Hermitian Jordan algebra associator),
M000733 (Rank-three Hermitian Jordan algebra triple product), M000732 (Rank-three Hermitian Jordan
algebra quadratic representation), M001563 (Rank-three Hermitian Jordan algebra trace), M001564
(Rank-three Hermitian Jordan algebra determinant), and M001565 (Rank-three Hermitian Jordan algebra
inverse).

Let `A` be the Cayley-Dickson algebra of dimension `m` (record O000006) with the basis
`e_0, …, e_{m-1}`, for `m = 1, 2, 4, 8` the algebra obtained from the base field by `log₂ m`
doublings: its elements are given by their coordinate vectors `Fin m → R`, its product is
`e_i e_j = s(i, j) e_{i ⊕ j}` with the library's sign `cdSign (Nat.log 2 m)` and the bitwise
exclusive or `⊕`, and its conjugation fixes `e_0` and negates `e_1, …, e_{m-1}`. For an `m` that is
not a power of `2` the same formula gives a product on the span of `e_0, …, e_{m-1}` in which
`e_i e_j := 0` when `i ⊕ j ≥ m`; this is not a Cayley-Dickson algebra (for `m = 3`, `e_1 e_2 = 0`).
The algebra `H_3(A)` of Hermitian `3 × 3` matrices over `A` with the product
`X ∘ Y := (XY + YX) / 2` is given by its structure constants in the basis `E_11, E_22, E_33`
(indices `0, 1, 2`) followed, for each position `(i, j) ∈ {(1,2), (1,3), (2,3)}` (numbered
`p = 0, 1, 2`) and each `u ∈ {e_0, …, e_{m-1}}`, by the matrix with `u` at `(i, j)` and `ū` at
`(j, i)` (index `3 + p m + u`). The coordinates of a Hermitian matrix in this basis are its real
diagonal entries `ξ_1, ξ_2, ξ_3` and the coordinates of its entries `x_12, x_13, x_23` above the
diagonal. The structure constants are the coordinates `jordanCoords` of the Jordan products of
basis matrices, and `mul_eq_jordanCoords` says that the product of any two elements is given by
`jordanCoords` as well. The records take the real numbers as base field and `m ∈ {1, 2, 4, 8}`; the
definitions are stated for every `m` and every field `F`. In the product `1/2` is `2⁻¹`, so that
over a field of characteristic `2` the product is zero; it is the record's product whenever `2` is
invertible, in particular over `ℝ`. Polynomial and rational maps take as variables the
coordinates of their inputs in this basis, all coordinates of the first input and then those of
the second. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

namespace HermitianJordanAlgebrasRankThree

/-- The product of the Cayley-Dickson algebra `A` of dimension `m` on coordinate vectors:
`(ab)_k := ∑_{i ⊕ j = k} s(i, j) a_i b_j`, with the sign `s := cdSign (log₂ m)` of
`e_i e_j = s(i, j) e_{i ⊕ j}`. -/
def cdMul (m : ℕ) (R : Type*) [CommRing R] (a b : Fin m → R) : Fin m → R :=
  fun k => ∑ i : Fin m, ∑ j : Fin m,
    if (i : ℕ) ^^^ (j : ℕ) = k then (cdSign (Nat.log 2 m) i j : R) * a i * b j else 0

/-- The conjugation `a ↦ ā` of the Cayley-Dickson algebra `A` on coordinate vectors, which fixes
`e_0` and negates `e_1, …, e_{m-1}`. -/
def cdConj (m : ℕ) (R : Type*) [CommRing R] (a : Fin m → R) : Fin m → R :=
  fun k => if (k : ℕ) = 0 then a k else -a k

/-- The coordinate of index `k` of a vector `x`, and `0` when `k` is out of range. -/
def coordAt {R : Type*} [Zero R] {d : ℕ} (x : Fin d → R) (k : ℕ) : R :=
  if h : k < d then x ⟨k, h⟩ else 0

/-- The entry `x_ij ∈ A` of the Hermitian matrix with coordinates `x` (indices from `0`): the real
diagonal entry `ξ_{i+1} e_0` for `i = j`, the entry of the position `p := i + j - 1` above the
diagonal, whose coordinates have the indices `3 + p m, …, 3 + p m + m - 1`, for `i < j`, and the
conjugate of `x_ji` for `i > j`. -/
def entry (m : ℕ) (R : Type*) [CommRing R] (x : Fin (3 + 3 * m) → R) (i j : Fin 3) : Fin m → R :=
  if i = j then fun u => if (u : ℕ) = 0 then coordAt x i else 0
  else if i < j then fun u => coordAt x (3 + ((i : ℕ) + j - 1) * m + u)
  else cdConj m R fun u => coordAt x (3 + ((i : ℕ) + j - 1) * m + u)

/-- The product `XY` of `3 × 3` matrices over `A`, `(XY)_ik := ∑ j, X_ij Y_jk`, formed with the
product of `A`. -/
def matMul (m : ℕ) (R : Type*) [CommRing R] (X Y : Fin 3 → Fin 3 → Fin m → R) :
    Fin 3 → Fin 3 → Fin m → R :=
  fun i k => ∑ j : Fin 3, cdMul m R (X i j) (Y j k)

/-- The coordinate with index `c` of a Hermitian matrix `Z` over `A`: the `e_0`-coordinate of the
diagonal entry `Z_cc` for `c < 3`, and the `u`-th coordinate of the entry at the position
`p` for `c = 3 + p m + u`, where the positions `p = 0, 1, 2` are `(1,2), (1,3), (2,3)`. -/
def coord (m : ℕ) (R : Type*) [CommRing R] (Z : Fin 3 → Fin 3 → Fin m → R)
    (c : Fin (3 + 3 * m)) : R :=
  if h : (c : ℕ) < 3 then coordAt (Z ⟨c, h⟩ ⟨c, h⟩) 0
  else
    let p := ((c : ℕ) - 3) / m
    let u := ((c : ℕ) - 3) % m
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin m,
      if (i : ℕ) < j ∧ (i : ℕ) + j - 1 = p ∧ (k : ℕ) = u then Z i j k else 0

/-- The coordinates of the Jordan product `x ∘ y := (XY + YX) / 2` of the Hermitian matrices `X`
and `Y` over `A` with coordinates `x` and `y`. -/
def jordanCoords (m : ℕ) (K : Type*) [Field K] (x y : Fin (3 + 3 * m) → K) :
    Fin (3 + 3 * m) → K :=
  coord m K fun i k u => (2 : K)⁻¹ * (matMul m K (entry m K x) (entry m K y) i k u +
    matMul m K (entry m K y) (entry m K x) i k u)

/-- The structure constants of `H_3(A)` in its basis: the coordinates of `E_a ∘ E_b`. -/
def tensor (m : ℕ) (F : Type*) [Field F] : Tensor (3 + 3 * m) (3 + 3 * m) (3 + 3 * m) F :=
  fun a b c => jordanCoords m F (Pi.single a 1) (Pi.single b 1) c

/-- The norm `n(a) := a ā` of `a ∈ A`, an element of the base ring: the `e_0`-coordinate of
`a ā`. -/
def norm (m : ℕ) (R : Type*) [CommRing R] (a : Fin m → R) : R :=
  coordAt (cdMul m R a (cdConj m R a)) 0

/-- The determinant
`det(x) := ξ_1 ξ_2 ξ_3 - ξ_1 n(x_23) - ξ_2 n(x_13) - ξ_3 n(x_12) + 2 Re(x_12 x_23 x_31)` of the
Hermitian matrix with coordinates `x`, where `Re(a)` is the `e_0`-coordinate of `a` and the product
`x_12 x_23 x_31` is bracketed as `(x_12 x_23) x_31`. -/
def det (m : ℕ) (R : Type*) [CommRing R] (x : Fin (3 + 3 * m) → R) : R :=
  coordAt x 0 * coordAt x 1 * coordAt x 2 - coordAt x 0 * norm m R (entry m R x 1 2) -
    coordAt x 1 * norm m R (entry m R x 0 2) - coordAt x 2 * norm m R (entry m R x 0 1) +
    2 * coordAt (cdMul m R (cdMul m R (entry m R x 0 1) (entry m R x 1 2)) (entry m R x 2 0)) 0

/-- The adjoint `x^# := x^2 - tr(x) x + σ(x) I` of the Hermitian matrix with coordinates `x`, with
`x^2 := x ∘ x`, `tr(x) := ξ_1 + ξ_2 + ξ_3`, and
`σ(x) := ξ_1 ξ_2 + ξ_1 ξ_3 + ξ_2 ξ_3 - n(x_12) - n(x_13) - n(x_23)`, as coordinates. -/
def sharp (m : ℕ) (K : Type*) [Field K] (x : Fin (3 + 3 * m) → K) : Fin (3 + 3 * m) → K :=
  let tr := coordAt x 0 + coordAt x 1 + coordAt x 2
  let σ := coordAt x 0 * coordAt x 1 + coordAt x 0 * coordAt x 2 + coordAt x 1 * coordAt x 2 -
    norm m K (entry m K x 0 1) - norm m K (entry m K x 0 2) - norm m K (entry m K x 1 2)
  fun c => jordanCoords m K x x c - tr * x c + σ * (if (c : ℕ) < 3 then 1 else 0)

section Linear

variable {m : ℕ} {R : Type*} [CommRing R]

/-- `coordAt` is additive. -/
theorem coordAt_add {d : ℕ} (x x' : Fin d → R) (k : ℕ) :
    coordAt (x + x') k = coordAt x k + coordAt x' k := by
  unfold coordAt; split_ifs <;> simp

/-- `coordAt` is homogeneous. -/
theorem coordAt_smul {d : ℕ} (r : R) (x : Fin d → R) (k : ℕ) :
    coordAt (r • x) k = r * coordAt x k := by
  unfold coordAt; split_ifs <;> simp

/-- The entries of the Hermitian matrix with given coordinates are additive in the coordinates. -/
theorem entry_add (x x' : Fin (3 + 3 * m) → R) (i j : Fin 3) :
    entry m R (x + x') i j = entry m R x i j + entry m R x' i j := by
  funext u
  simp only [entry]
  split_ifs <;> simp only [cdConj, coordAt_add, Pi.add_apply] <;> split_ifs <;> ring

/-- The entries of the Hermitian matrix with given coordinates are homogeneous in the
coordinates. -/
theorem entry_smul (r : R) (x : Fin (3 + 3 * m) → R) (i j : Fin 3) :
    entry m R (r • x) i j = r • entry m R x i j := by
  funext u
  simp only [entry]
  split_ifs <;> simp only [cdConj, coordAt_smul, Pi.smul_apply, smul_eq_mul] <;> split_ifs <;> ring

/-- The product of `A` is additive in its first factor. -/
theorem cdMul_add_left (a a' b : Fin m → R) :
    cdMul m R (a + a') b = cdMul m R a b + cdMul m R a' b := by
  funext k
  simp only [cdMul, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The product of `A` is additive in its second factor. -/
theorem cdMul_add_right (a b b' : Fin m → R) :
    cdMul m R a (b + b') = cdMul m R a b + cdMul m R a b' := by
  funext k
  simp only [cdMul, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The product of `A` is homogeneous in its first factor. -/
theorem cdMul_smul_left (r : R) (a b : Fin m → R) : cdMul m R (r • a) b = r • cdMul m R a b := by
  funext k
  simp only [cdMul, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The product of `A` is homogeneous in its second factor. -/
theorem cdMul_smul_right (r : R) (a b : Fin m → R) : cdMul m R a (r • b) = r • cdMul m R a b := by
  funext k
  simp only [cdMul, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The coordinates of a matrix are additive. -/
theorem coord_add (Z Z' : Fin 3 → Fin 3 → Fin m → R) (c : Fin (3 + 3 * m)) :
    coord m R (Z + Z') c = coord m R Z c + coord m R Z' c := by
  unfold coord
  split_ifs with h
  · simp only [Pi.add_apply, coordAt_add]
  · simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

/-- The coordinates of a matrix are homogeneous. -/
theorem coord_smul (r : R) (Z : Fin 3 → Fin 3 → Fin m → R) (c : Fin (3 + 3 * m)) :
    coord m R (r • Z) c = r * coord m R Z c := by
  unfold coord
  split_ifs with h
  · simp only [Pi.smul_apply, coordAt_smul]
  · simp only [Pi.smul_apply, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

end Linear

/-- The Jordan product `jordanCoords` on coordinates, as a bilinear map. -/
noncomputable def jordanCoordsₗ (m : ℕ) (K : Type*) [Field K] :
    (Fin (3 + 3 * m) → K) →ₗ[K] (Fin (3 + 3 * m) → K) →ₗ[K] (Fin (3 + 3 * m) → K) :=
  LinearMap.mk₂ K (jordanCoords m K)
    (fun x x' y => by
      funext c
      rw [Pi.add_apply, jordanCoords, jordanCoords, jordanCoords, ← coord_add]
      congr 1
      funext i k u
      simp only [matMul, entry_add, cdMul_add_left, cdMul_add_right, sum_add_distrib, Pi.add_apply]
      ring)
    (fun r x y => by
      funext c
      rw [Pi.smul_apply, jordanCoords, jordanCoords, smul_eq_mul, ← coord_smul]
      congr 1
      funext i k u
      simp only [matMul, entry_smul, cdMul_smul_left, cdMul_smul_right, Pi.smul_apply, smul_eq_mul,
        ← mul_sum, Finset.sum_apply]
      ring)
    (fun x y y' => by
      funext c
      rw [Pi.add_apply, jordanCoords, jordanCoords, jordanCoords, ← coord_add]
      congr 1
      funext i k u
      simp only [matMul, entry_add, cdMul_add_left, cdMul_add_right, sum_add_distrib, Pi.add_apply]
      ring)
    (fun r x y => by
      funext c
      rw [Pi.smul_apply, jordanCoords, jordanCoords, smul_eq_mul, ← coord_smul]
      congr 1
      funext i k u
      simp only [matMul, entry_smul, cdMul_smul_left, cdMul_smul_right, Pi.smul_apply, smul_eq_mul,
        ← mul_sum, Finset.sum_apply]
      ring)

/-- The coordinates of the inverse `x⁻¹ := det(x)⁻¹ x^#` of the element with coordinates `x`, over a
field `K`. -/
noncomputable def inverse (m : ℕ) (K : Type*) [Field K] (x : Fin (3 + 3 * m) → K) :
    Fin (3 + 3 * m) → K :=
  fun c => sharp m K x c / det m K x

section Map

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- `coordAt` commutes with ring homomorphisms. -/
theorem coordAt_map {d : ℕ} (x : Fin d → R) (k : ℕ) :
    f (coordAt x k) = coordAt (fun i => f (x i)) k := by
  simp only [coordAt, apply_dite f, map_zero]

/-- The product of `A` commutes with ring homomorphisms of the coefficients. -/
theorem cdMul_map (a b : Fin m → R) :
    (fun k => f (cdMul m R a b k)) = cdMul m S (fun k => f (a k)) (fun k => f (b k)) := by
  funext k
  simp only [cdMul, map_sum, apply_ite f, map_mul, map_intCast, map_zero]

/-- The conjugation of `A` commutes with ring homomorphisms of the coefficients. -/
theorem cdConj_map (a : Fin m → R) :
    (fun k => f (cdConj m R a k)) = cdConj m S (fun k => f (a k)) := by
  funext k
  simp only [cdConj, apply_ite f, map_neg]

/-- The entries of the Hermitian matrix with given coordinates commute with ring
homomorphisms. -/
theorem entry_map (x : Fin (3 + 3 * m) → R) (i j : Fin 3) :
    (fun u => f (entry m R x i j u)) = entry m S (fun a => f (x a)) i j := by
  funext u
  simp only [entry]
  split_ifs
  · simp only [apply_ite f, coordAt_map, map_zero]
  · simp only [coordAt_map]
  · simp only [cdConj, apply_ite f, map_neg, coordAt_map]

/-- The norm of `A` commutes with ring homomorphisms of the coefficients. -/
theorem norm_map (a : Fin m → R) : f (norm m R a) = norm m S (fun k => f (a k)) := by
  rw [norm, coordAt_map, cdMul_map, cdConj_map, norm]

/-- The determinant commutes with ring homomorphisms: the value of the determinant polynomial at
a point is the determinant of the Hermitian matrix with those coordinates. -/
theorem det_map (x : Fin (3 + 3 * m) → R) : f (det m R x) = det m S (fun a => f (x a)) := by
  simp only [det, map_add, map_sub, map_mul, map_ofNat, coordAt_map, norm_map, entry_map,
    cdMul_map]

end Map

end HermitianJordanAlgebrasRankThree

/-- The Jordan algebra `H_3(A)` of the Hermitian `3 × 3` matrices over the Cayley-Dickson algebra
`A` of dimension `m`, as a vector space over the field `F`, with the product
`X ∘ Y := (XY + YX) / 2`; for `F = ℝ` and `m = 1, 2, 4, 8` it is the real algebra `H_3(A)` over the
real numbers, the complex numbers, the quaternions, or the octonions. -/
abbrev HermitianJordanAlgebrasRankThree (m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (HermitianJordanAlgebrasRankThree.tensor m F)

/-- The basis `E_11, E_22, E_33`, then the matrices with `u` at `(i, j)` and `ū` at `(j, i)` for
the positions `(1,2), (1,3), (2,3)` and the units `u = e_0, …, e_{m-1}`, of `H_3(A)`. -/
noncomputable def HermitianJordanAlgebrasRankThree.basis (m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (3 + 3 * m)) F (HermitianJordanAlgebrasRankThree m F) :=
  StructAlg.basis

/-- The product of two elements of `H_3(A)` is the Jordan product `jordanCoords` of their
coordinates. -/
theorem HermitianJordanAlgebrasRankThree.mul_eq_jordanCoords (m : ℕ) (F : Type*) [Field F]
    (x y : HermitianJordanAlgebrasRankThree m F) :
    StructAlg.equivFun (x * y) =
      HermitianJordanAlgebrasRankThree.jordanCoords m F (StructAlg.equivFun x)
        (StructAlg.equivFun y) :=
  StructAlg.mul_eq_of_bilin (HermitianJordanAlgebrasRankThree.jordanCoordsₗ m F)
    (fun _ _ _ => rfl) x y

/-- The Jordan product of `H_3(A)`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def hermitianRankThreeJordanProduct (m : ℕ) (F : Type*) [Field F] :
    HermitianJordanAlgebrasRankThree m F →ₗ[F] HermitianJordanAlgebrasRankThree m F →ₗ[F]
      HermitianJordanAlgebrasRankThree m F :=
  LinearMap.mul F (HermitianJordanAlgebrasRankThree m F)

/-- Squaring in `H_3(A)`, `x ↦ x^2 := x ∘ x`: the coordinates of `x^2` as polynomials in the
coordinates of `x`. -/
noncomputable def hermitianRankThreeJordanSquaring (m : ℕ) (F : Type*) [Field F] :
    Fin (3 + 3 * m) → MvPolynomial (Fin (3 + 3 * m)) F :=
  diagonalPolynomial (HermitianJordanAlgebrasRankThree.basis m F)
    (HermitianJordanAlgebrasRankThree.basis m F)
    (LinearMap.mul F (HermitianJordanAlgebrasRankThree m F))

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of `H_3(A)`, a trilinear map. -/
noncomputable def hermitianRankThreeJordanAssociator (m : ℕ) (F : Type*) [Field F] :
    HermitianJordanAlgebrasRankThree m F →ₗ[F] HermitianJordanAlgebrasRankThree m F →ₗ[F]
      HermitianJordanAlgebrasRankThree m F →ₗ[F] HermitianJordanAlgebrasRankThree m F :=
  associatorMap F (HermitianJordanAlgebrasRankThree m F)

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of `H_3(A)`, a
trilinear map. -/
noncomputable def hermitianRankThreeJordanTripleProduct (m : ℕ) (F : Type*) [Field F] :
    HermitianJordanAlgebrasRankThree m F →ₗ[F] HermitianJordanAlgebrasRankThree m F →ₗ[F]
      HermitianJordanAlgebrasRankThree m F →ₗ[F] HermitianJordanAlgebrasRankThree m F :=
  jordanTripleMap F (HermitianJordanAlgebrasRankThree m F)

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `H_3(A)`: the coordinates of
`U_x y` as polynomials in the coordinates of `x` and then of `y`. -/
noncomputable def hermitianRankThreeJordanQuadraticRepresentation (m : ℕ) (F : Type*) [Field F] :
    Fin (3 + 3 * m) → MvPolynomial (Fin (3 + 3 * m + (3 + 3 * m))) F :=
  quadraticRepresentationPolynomial (HermitianJordanAlgebrasRankThree.basis m F)

/-- The trace `tr(x) := ξ_1 + ξ_2 + ξ_3` of `x` in `H_3(A)`, the sum of its diagonal entries, as a
vector with one coordinate. -/
noncomputable def hermitianRankThreeJordanTrace (m : ℕ) (F : Type*) [Field F] :
    HermitianJordanAlgebrasRankThree m F →ₗ[F] (Fin 1 → F) where
  toFun x := fun _ => HermitianJordanAlgebrasRankThree.coordAt x 0 +
    HermitianJordanAlgebrasRankThree.coordAt x 1 + HermitianJordanAlgebrasRankThree.coordAt x 2
  map_add' x y := funext fun _ => by
    simp only [HermitianJordanAlgebrasRankThree.coordAt, StructAlg.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := funext fun _ => by
    simp only [HermitianJordanAlgebrasRankThree.coordAt, StructAlg.smul_apply, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The determinant
`det(x) := ξ_1 ξ_2 ξ_3 - ξ_1 n(x_23) - ξ_2 n(x_13) - ξ_3 n(x_12) + 2 Re(x_12 x_23 x_31)` of `x` in
`H_3(A)`, with `n(a) := a ā`, as a polynomial in the coordinates of `x`. -/
noncomputable def hermitianRankThreeJordanDeterminant (m : ℕ) (F : Type*) [Field F] :
    Fin 1 → MvPolynomial (Fin (3 + 3 * m)) F :=
  fun _ => HermitianJordanAlgebrasRankThree.det m _ fun a => X a

/-- The inverse `x⁻¹ := det(x)⁻¹ x^# = (x^2 - tr(x) x + σ(x) I) / det(x)` of `x` in `H_3(A)`: its
coordinates as rational functions of the coordinates of `x` over a field `F`, the function
`inverse` at the generic point. -/
noncomputable def hermitianRankThreeJordanInverse (m : ℕ) (F : Type*) [Field F] :
    Fin (3 + 3 * m) → StraightLine.Division.RatFun (3 + 3 * m) F :=
  HermitianJordanAlgebrasRankThree.inverse m _ (StraightLine.Division.vars _ F)

end Catalogue
