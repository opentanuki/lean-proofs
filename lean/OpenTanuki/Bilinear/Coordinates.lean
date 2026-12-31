import OpenTanuki.Bilinear.Quantities

/-! The coordinate polynomials of a bilinear map `f : M → N → P` in bases `bM`, `bN`, and `bP`:
the output `o` is `∑ i j, T i j o * x i * y j` for the coordinate tensor `T` of `f`, in a first
block of variables `x` and a second block `y`. Evaluating them at the coordinates of two vectors
gives the coordinates of their image.

The number of products of a program for these polynomials does not depend on the bases, but the
total number of operations does, so a total-operation count names its bases. For a bilinear map
between coordinate spaces `Fin a → R`, `Fin b → R`, and `Fin c → R` the standard bases are the
natural choice, and `coordinatePolynomials f` uses them. When `f` evaluates a tensor `T`, these
are the coordinate polynomials `T.bilinearPolynomial` of `T`, so every count for `T` is a count
for `f`.

The coordinate polynomials of a linear map are linear forms, one per output coordinate. -/

namespace OpenTanuki

open Module MvPolynomial Finset StraightLine

/-! ### Bilinear maps -/

section Bilinear

variable {R : Type*} [CommRing R] {a b c m n k d r : ℕ}
variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The coordinate polynomials of a bilinear map in the bases `bM`, `bN`, and `bP`: the output
`o` is `∑ i j, T i j o * X i * X (m + j)` for the coordinate tensor `T`. -/
noncomputable def coordinatePolynomialsIn (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) : Fin k → MvPolynomial (Fin (m + n)) R :=
  (bilinearTensor bM bN bP f).bilinearPolynomial

/-- The coordinate polynomials of a bilinear map between coordinate spaces in the standard
bases: the output `o` is `∑ i j, f (eᵢ) (eⱼ) o * X i * X (a + j)`. -/
noncomputable def coordinatePolynomials (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    Fin c → MvPolynomial (Fin (a + b)) R :=
  (bilinearTensor (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b)) (Pi.basisFun R (Fin c))
    f).bilinearPolynomial

theorem coordinatePolynomials_eq_coordinatePolynomialsIn
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    coordinatePolynomials f = coordinatePolynomialsIn (Pi.basisFun R (Fin a))
      (Pi.basisFun R (Fin b)) (Pi.basisFun R (Fin c)) f := rfl

/-- The coefficients of the coordinate polynomials in the standard bases are the values of `f`
on pairs of standard basis vectors. -/
theorem coordinatePolynomials_apply (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (o : Fin c) :
    coordinatePolynomials f o = ∑ i, ∑ j,
      (f (Pi.single i 1) (Pi.single j 1) o • X (Fin.castAdd b i)) * X (Fin.natAdd a j) := by
  simp only [coordinatePolynomials, Tensor.bilinearPolynomial_eq_sum, bilinearTensor,
    Pi.basisFun_apply, Pi.basisFun_repr]

/-- The coordinate polynomials of a bilinear map in the standard bases are those of its
coordinate tensor in the standard bases. -/
theorem coordinatePolynomials_eq_bilinearPolynomial
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    coordinatePolynomials f = (bilinearTensor (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b))
      (Pi.basisFun R (Fin c)) f).bilinearPolynomial := rfl

/-- Evaluating the coordinate polynomials in the bases `bM`, `bN`, and `bP` at the coordinates
of `x` and `y` gives the coordinates of `f x y`. -/
theorem eval_coordinatePolynomialsIn (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) (o : Fin k) :
    eval (Fin.append (bM.repr x) (bN.repr y)) (coordinatePolynomialsIn bM bN bP f o) =
      bP.repr (f x y) o := by
  have hx : f x y = ∑ i, ∑ j, (bM.repr x i * bN.repr y j) • f (bM i) (bN j) := by
    conv_lhs => rw [← bM.sum_repr x, ← bN.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      by rw [mul_comm])
  rw [hx]
  simp only [coordinatePolynomialsIn, Tensor.bilinearPolynomial_eq_sum, bilinearTensor, map_sum,
    map_mul, smul_eval, eval_X, Fin.append_left, Fin.append_right, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Evaluating the coordinate polynomials at the coordinates of `x` and `y` gives the
coordinates of `f x y`. -/
theorem eval_coordinatePolynomials (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (x : Fin a → R) (y : Fin b → R) (o : Fin c) :
    eval (Fin.append x y) (coordinatePolynomials f o) = f x y o := by
  have h := eval_coordinatePolynomialsIn (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b))
    (Pi.basisFun R (Fin c)) f x y o
  have hx : ⇑((Pi.basisFun R (Fin a)).repr x) = x := funext fun i => by simp only [Pi.basisFun_repr]
  have hy : ⇑((Pi.basisFun R (Fin b)).repr y) = y := funext fun j => by simp only [Pi.basisFun_repr]
  rwa [hx, hy, Pi.basisFun_repr] at h

/-- A bilinear map between coordinate spaces evaluates its coordinate tensor in the standard
bases. -/
theorem eval_bilinearTensor_basisFun (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (x : Fin a → R) (y : Fin b → R) :
    (bilinearTensor (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b)) (Pi.basisFun R (Fin c))
      f).eval x y = f x y := by
  funext o
  rw [← eval_coordinatePolynomials f x y o, coordinatePolynomials, Tensor.bilinearPolynomial_eq_sum]
  simp only [Tensor.eval, map_sum, map_mul, smul_eval, eval_X, Fin.append_left, Fin.append_right]

/-- The coordinate polynomials in the standard bases of a bilinear map that evaluates `T` are
the coordinate polynomials of `T`. -/
theorem coordinatePolynomials_of_eval (T : Tensor a b c R)
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (hf : ∀ x y, f x y = T.eval x y) :
    coordinatePolynomials f = T.bilinearPolynomial := by
  rw [coordinatePolynomials, bilinearTensor_basisFun_of_eval T f hf]

/-- The coordinate polynomials of the multiplication of an algebra in a basis `b` are those of
its structure tensor. -/
theorem coordinatePolynomialsIn_mul {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (bA : Basis (Fin d) R A) :
    coordinatePolynomialsIn bA bA bA (LinearMap.mul R A) =
      (structureTensor bA).bilinearPolynomial := rfl

/-- The cost under any weights of a program for a bilinear map that evaluates `T`, in the
standard bases, is that for `T`. -/
theorem complexity_coordinatePolynomials_of_eval (w : Costs) (T : Tensor a b c R)
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (hf : ∀ x y, f x y = T.eval x y) :
    complexity w (coordinatePolynomials f) = complexity w T.bilinearPolynomial := by
  rw [coordinatePolynomials_of_eval T f hf]

/-- The total number of operations for a bilinear map that evaluates `T`, in the standard
bases, is that for `T`. -/
theorem totalComplexity_coordinatePolynomials_of_eval (T : Tensor a b c R)
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (hf : ∀ x y, f x y = T.eval x y) :
    totalComplexity (coordinatePolynomials f) = totalComplexity T.bilinearPolynomial := by
  rw [coordinatePolynomials_of_eval T f hf]

/-- Some program computes the coordinate polynomials, under any weights. -/
theorem exists_computableWithin_coordinatePolynomialsIn (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) (w : Costs) :
    ∃ c₀, ComputableWithin w (coordinatePolynomialsIn bM bN bP f) c₀ :=
  Tensor.exists_computableWithin_bilinearPolynomial _ w

/-- Some program computes the coordinate polynomials in the standard bases, under any
weights. -/
theorem exists_computableWithin_coordinatePolynomials
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (w : Costs) :
    ∃ c₀, ComputableWithin w (coordinatePolynomials f) c₀ :=
  Tensor.exists_computableWithin_bilinearPolynomial _ w

/-- A program performs at least as many operations as products. -/
theorem multiplicativeComplexity_le_totalComplexity_coordinatePolynomialsIn
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (coordinatePolynomialsIn bM bN bP f) ≤
      totalComplexity (coordinatePolynomialsIn bM bN bP f) :=
  Tensor.multiplicativeComplexity_le_totalComplexity _

/-- A program performs at least as many operations as products. -/
theorem multiplicativeComplexity_le_totalComplexity_coordinatePolynomials
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    multiplicativeComplexity (coordinatePolynomials f) ≤
      totalComplexity (coordinatePolynomials f) :=
  Tensor.multiplicativeComplexity_le_totalComplexity _

/-- A decomposition of the coordinate tensor in the standard bases gives a program with as many
products. -/
theorem multiplicativeComplexity_coordinatePolynomials_le_of_decomposition
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (D : Decomposition (bilinearTensor (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b))
      (Pi.basisFun R (Fin c)) f) r) :
    multiplicativeComplexity (coordinatePolynomials f) ≤ r :=
  (complexity_le_iff ⟨r, computableWithin_of_decomposition D⟩).mpr
    (computableWithin_of_decomposition D)

section Rank

variable [StrongRankCondition R]

/-- The number of products of a straight-line program for the coordinate polynomials in any
bases is that for `bilinearPolynomials f`. -/
theorem multiplicativeComplexity_coordinatePolynomialsIn [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] [Module.Free R P] [Module.Finite R P]
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (coordinatePolynomialsIn bM bN bP f) =
      multiplicativeComplexity (bilinearPolynomials f) :=
  (multiplicativeComplexity_bilinearPolynomials bM bN bP f).symm

/-- The number of products of a quadratic algorithm for the coordinate polynomials in any bases
is that for `bilinearPolynomials f`. -/
theorem quadraticComplexity_coordinatePolynomialsIn [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N] [Module.Free R P] [Module.Finite R P]
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) :
    quadraticComplexity (coordinatePolynomialsIn bM bN bP f) =
      quadraticComplexity (bilinearPolynomials f) :=
  (quadraticComplexity_bilinearPolynomials bM bN bP f).symm

/-- Products do not depend on the bases: the number of products of a straight-line program for
the coordinate polynomials in the standard bases is that for `bilinearPolynomials f`. -/
theorem multiplicativeComplexity_coordinatePolynomials
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    multiplicativeComplexity (coordinatePolynomials f) =
      multiplicativeComplexity (bilinearPolynomials f) :=
  multiplicativeComplexity_coordinatePolynomialsIn _ _ _ f

/-- Products do not depend on the bases: the number of products of a quadratic algorithm for
the coordinate polynomials in the standard bases is that for `bilinearPolynomials f`. -/
theorem quadraticComplexity_coordinatePolynomials
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    quadraticComplexity (coordinatePolynomials f) =
      quadraticComplexity (bilinearPolynomials f) :=
  quadraticComplexity_coordinatePolynomialsIn _ _ _ f

/-- A program for the coordinate polynomials in any bases performs at least as many operations
as the least number of products for `f`. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_totalComplexity_coordinatePolynomialsIn
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N] [Module.Free R P]
    [Module.Finite R P] (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N)
    (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) ≤
      totalComplexity (coordinatePolynomialsIn bM bN bP f) :=
  multiplicativeComplexity_bilinearPolynomials_le_totalComplexity bM bN bP f

/-- A program for the coordinate polynomials in the standard bases performs at least as many
operations as the least number of products for `f`. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_totalComplexity_coordinatePolynomials
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    multiplicativeComplexity (bilinearPolynomials f) ≤
      totalComplexity (coordinatePolynomials f) :=
  multiplicativeComplexity_bilinearPolynomials_le_totalComplexity _ _ _ f

/-- Half a lower bound on the rank, rounded up, bounds the total number of operations from
below. -/
theorem le_totalComplexity_coordinatePolynomials_of_le_bilinearRank
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) (h : r ≤ bilinearRank f) :
    (r + 1) / 2 ≤ totalComplexity (coordinatePolynomials f) :=
  (le_multiplicativeComplexity_bilinearPolynomials_of_le_bilinearRank f h).trans
    (multiplicativeComplexity_bilinearPolynomials_le_totalComplexity_coordinatePolynomials f)

end Rank

end Bilinear

section Field

variable {F : Type*} [Field F] {a b c d : ℕ}

/-- If selected coordinate polynomials are linearly independent, every program uses at least
one operation per selected polynomial. -/
theorem le_totalComplexity_coordinatePolynomials_of_linearIndependent
    (f : (Fin a → F) →ₗ[F] (Fin b → F) →ₗ[F] (Fin c → F)) (s : Fin d → Fin c)
    (hli : LinearIndependent F fun t => coordinatePolynomials f (s t)) :
    d ≤ totalComplexity (coordinatePolynomials f) :=
  Tensor.le_totalComplexity_of_linearIndependent _ s hli

/-- Half a lower bound on the border rank, rounded up, bounds the total number of operations
from below. -/
theorem le_totalComplexity_coordinatePolynomials_of_le_bilinearBorderRank
    (f : (Fin a → F) →ₗ[F] (Fin b → F) →ₗ[F] (Fin c → F)) {r : ℕ}
    (h : r ≤ bilinearBorderRank f) :
    (r + 1) / 2 ≤ totalComplexity (coordinatePolynomials f) :=
  (le_multiplicativeComplexity_bilinearPolynomials_of_le_bilinearBorderRank f h).trans
    (multiplicativeComplexity_bilinearPolynomials_le_totalComplexity_coordinatePolynomials f)

end Field

/-! ### Linear maps -/

section Linear

variable {R : Type*} [CommRing R] {a c m k : ℕ}
variable {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- The coordinate polynomials of a linear map in the bases `bM` and `bP`: the output `o` is
the linear form `∑ i, A o i * X i` of the matrix `A` of the map. -/
noncomputable def linearCoordinatePolynomialsIn (bM : Basis (Fin m) R M) (bP : Basis (Fin k) R P)
    (g : M →ₗ[R] P) : Fin k → MvPolynomial (Fin m) R :=
  fun o => ∑ i, C (bP.repr (g (bM i)) o) * X i

/-- The coordinate polynomials of a linear map between coordinate spaces in the standard bases:
the output `o` is `∑ i, g (eᵢ) o * X i`. -/
noncomputable def linearCoordinatePolynomials (g : (Fin a → R) →ₗ[R] (Fin c → R)) :
    Fin c → MvPolynomial (Fin a) R :=
  fun o => ∑ i, C (g (Pi.single i 1) o) * X i

theorem linearCoordinatePolynomials_eq_linearCoordinatePolynomialsIn
    (g : (Fin a → R) →ₗ[R] (Fin c → R)) :
    linearCoordinatePolynomials g =
      linearCoordinatePolynomialsIn (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin c)) g := by
  funext o
  simp only [linearCoordinatePolynomials, linearCoordinatePolynomialsIn, Pi.basisFun_apply,
    Pi.basisFun_repr]

/-- Evaluating the coordinate polynomials at the coordinates of `x` gives the coordinates of
`g x`. -/
theorem eval_linearCoordinatePolynomialsIn (bM : Basis (Fin m) R M) (bP : Basis (Fin k) R P)
    (g : M →ₗ[R] P) (x : M) (o : Fin k) :
    eval (bM.repr x) (linearCoordinatePolynomialsIn bM bP g o) = bP.repr (g x) o := by
  conv_rhs => rw [← bM.sum_repr x]
  simp only [linearCoordinatePolynomialsIn, map_sum, map_mul, eval_C, eval_X, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Evaluating the coordinate polynomials at `x` gives `g x`. -/
theorem eval_linearCoordinatePolynomials (g : (Fin a → R) →ₗ[R] (Fin c → R)) (x : Fin a → R)
    (o : Fin c) : eval x (linearCoordinatePolynomials g o) = g x o := by
  rw [linearCoordinatePolynomials_eq_linearCoordinatePolynomialsIn]
  exact eval_linearCoordinatePolynomialsIn (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin c)) g x o

/-- The coordinate polynomials of the linear map of a matrix are its rows as linear forms. -/
theorem linearCoordinatePolynomials_toLin' (A : Matrix (Fin c) (Fin a) R) :
    linearCoordinatePolynomials (Matrix.toLin' A) = fun o => ∑ i, C (A o i) * X i := by
  funext o
  simp only [linearCoordinatePolynomials, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

end Linear

end OpenTanuki
