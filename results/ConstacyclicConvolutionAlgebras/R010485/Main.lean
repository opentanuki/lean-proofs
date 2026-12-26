import Catalogue.ComplexNumbers
import Catalogue.ConstacyclicConvolutionAlgebras
import ComplexNumbers.R009015.Main

/-! Over every nonzero commutative ring `R`, negacyclic convolution of length `2` has tensor rank at
most `3`. It is multiplication in `R[x]/(x^2 - c)` for `c = -1`, that is in `R[x]/(x^2 + 1)`, which
is complex multiplication with `x` in the role of `i`. The two quotients are taken by the same
polynomial, so the two products have the same coordinate tensor in the bases `1, x` and `1, i`, and
Karatsuba's three products for complex multiplication, result R009015, compute negacyclic
convolution of length `2` as well. -/

namespace ConstacyclicConvolutionAlgebras.R010485

open OpenTanuki Catalogue Module

/-- Let `R` be a commutative ring and `p = q` two equal polynomials over `R`, monic of degree `n`.
Then multiplication in `R[x]/(p)` and in `R[x]/(q)` have the same coordinate tensor in the bases
`1, x, …, x^(n - 1)`. -/
theorem quotient_tensor_eq {R : Type*} [CommRing R] {p q : Polynomial R} (h : p = q) (n : ℕ)
    (hp : p.degree ≤ n) (hp' : p.coeff n = 1) (hq : q.degree ≤ n) (hq' : q.coeff n = 1) :
    bilinearTensor (monicQuotientBasis p n hp hp') (monicQuotientBasis p n hp hp')
        (monicQuotientBasis p n hp hp') (LinearMap.mul R (AdjoinRoot p)) =
      bilinearTensor (monicQuotientBasis q n hq hq') (monicQuotientBasis q n hq hq')
        (monicQuotientBasis q n hq hq') (LinearMap.mul R (AdjoinRoot q)) := by
  subst h
  rfl

/-- Let `R` be a commutative ring. Then `x^2 + 1 = x^2 - c` for `c = -1` in `R[x]`. -/
theorem polynomial_eq (R : Type*) [CommRing R] :
    (Polynomial.X ^ 2 + 1 : Polynomial R) = Polynomial.X ^ 2 - Polynomial.C ((-1 : Rˣ) : R) := by
  simp [sub_eq_add_neg]

/-- Let `R` be a commutative ring. Then complex multiplication in the basis `1, i` and negacyclic
convolution of length `2` in the basis `1, x` have the same coordinate tensor. -/
theorem tensor_eq (R : Type*) [CommRing R] :
    bilinearTensor (ComplexNumbers.basis R) (ComplexNumbers.basis R) (ComplexNumbers.basis R)
        (complexMultiplication R) =
      bilinearTensor (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
        (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
        (ConstacyclicConvolutionAlgebras.basis 2 R (-1)) (constacyclicConvolution 2 R (-1)) :=
  quotient_tensor_eq (polynomial_eq R) 2 _ _ _ _

/-- Let `R` be a commutative ring and `f` a bilinear map with bases of its inputs and output. Then
the value of `f` at the elements with coordinates `x` and `y` has the coordinates
`∑ i, ∑ j, x_i y_j T_ijo`, where `T` is the coordinate tensor of `f`. -/
theorem repr_eq_sum {R : Type*} [CommRing R] {m n k : ℕ} {M N P : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) (x : Fin m → R) (y : Fin n → R) (o : Fin k) :
    bP.repr (f (∑ i, x i • bM i) (∑ j, y j • bN j)) o =
      ∑ i, ∑ j, x i * y j * bilinearTensor bM bN bP f i j o := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bilinearTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Let `R` be a commutative ring and `x, y ∈ R^2`. Then complex multiplication at the elements with
coordinates `x` and `y` in the basis `1, i` and negacyclic convolution of length `2` at the elements
with coordinates `x` and `y` in the basis `1, x` give values with the same coordinates. -/
theorem coords (R : Type*) [CommRing R] (x y : Fin 2 → R) (k : Fin 2) :
    (ComplexNumbers.basis R).repr (complexMultiplication R
      (∑ i, x i • ComplexNumbers.basis R i) (∑ i, y i • ComplexNumbers.basis R i)) k =
      (ConstacyclicConvolutionAlgebras.basis 2 R (-1)).repr (constacyclicConvolution 2 R (-1)
        (∑ i, x i • ConstacyclicConvolutionAlgebras.basis 2 R (-1) i)
        (∑ i, y i • ConstacyclicConvolutionAlgebras.basis 2 R (-1) i)) k := by
  rw [repr_eq_sum, repr_eq_sum, tensor_eq]

/-- Let `R` be a commutative ring with the strong rank condition. Then negacyclic convolution of
length `2` and complex multiplication have the same tensor rank. -/
theorem bilinearRank_eq' (R : Type*) [CommRing R] [StrongRankCondition R] :
    haveI := Module.Free.of_basis (ComplexNumbers.basis R)
    haveI := Module.Finite.of_basis (ComplexNumbers.basis R)
    haveI := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
    haveI := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
    bilinearRank (constacyclicConvolution 2 R (-1)) = bilinearRank (complexMultiplication R) := by
  have := Module.Free.of_basis (ComplexNumbers.basis R)
  have := Module.Finite.of_basis (ComplexNumbers.basis R)
  have := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
  have := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
  rw [bilinearRank_eq (ComplexNumbers.basis R) (ComplexNumbers.basis R) (ComplexNumbers.basis R),
    bilinearRank_eq (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
      (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
      (ConstacyclicConvolutionAlgebras.basis 2 R (-1)), tensor_eq]

/-- Let `R` be a commutative ring with the strong rank condition, which every nonzero commutative
ring has. Then negacyclic convolution of length `2` has tensor rank at most `3`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    haveI := Module.Free.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
    haveI := Module.Finite.of_basis (ConstacyclicConvolutionAlgebras.basis 2 R (-1))
    bilinearRank (constacyclicConvolution 2 R (-1)) ≤ 3 := by
  rw [bilinearRank_eq' R]
  exact ComplexNumbers.R009015.main R

end ConstacyclicConvolutionAlgebras.R010485
