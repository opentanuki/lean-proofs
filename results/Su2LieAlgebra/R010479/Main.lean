import Catalogue.Su2LieAlgebra
import Catalogue.Quaternions
import OpenTanuki.Bilinear

/-! The bracket of `su(2)` in the basis `u_1, u_2, u_3`, the bracket of `so(3)` in the basis
`L_1, L_2, L_3`, and the cross product of pure quaternions in the coordinates of `i`, `j`, and `k`
are the same bilinear map. The structure constants of both Lie algebras are the Levi-Civita symbol,
so their brackets have the coordinates `(x_2 y_3 - x_3 y_2, x_3 y_1 - x_1 y_3, x_1 y_2 - x_2 y_1)`
of the cross product, over every commutative ring for `so(3)` and over every field for `su(2)`.
Equal coordinates give equal coordinate tensors and hence equal tensor ranks, so the tensor rank
five of the cross product over every field is also that of the bracket of `su(2)`. -/

namespace Su2LieAlgebra.R010479

open OpenTanuki Catalogue Module

/-- Let `R` be a commutative ring, and let `f` and `f'` be bilinear maps with bases of their inputs
and outputs. If at all inputs with equal coordinates the values of `f` and `f'` have equal
coordinates, then `f` and `f'` have the same coordinate tensor. -/
theorem bilinearTensor_eq_of_coords {R : Type*} [CommRing R] {m n k : ℕ}
    {M N P M' N' P' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [AddCommGroup P'] [Module R P']
    (bM : Basis (Fin m) R M) (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P)
    (bM' : Basis (Fin m) R M') (bN' : Basis (Fin n) R N') (bP' : Basis (Fin k) R P')
    (f : M →ₗ[R] N →ₗ[R] P) (f' : M' →ₗ[R] N' →ₗ[R] P')
    (h : ∀ (x : Fin m → R) (y : Fin n → R) (o : Fin k),
      bP.repr (f (∑ i, x i • bM i) (∑ j, y j • bN j)) o =
        bP'.repr (f' (∑ i, x i • bM' i) (∑ j, y j • bN' j)) o) :
    bilinearTensor bM bN bP f = bilinearTensor bM' bN' bP' f' := by
  funext i j o
  have := h (Pi.single i 1) (Pi.single j 1) o
  simpa [bilinearTensor, Pi.single_apply, ite_smul] using this

/-- Let `R` be a commutative ring and `x, y ∈ R^3`. Then the bracket of `so(3)_R` at the elements
with coordinates `x` and `y` in the basis `L_1, L_2, L_3` has the coordinates of the cross product
of the pure quaternions with coordinates `x` and `y`. -/
theorem so3_coords (R : Type*) [CommRing R] (x y : Fin 3 → R) (k : Fin 3) :
    (So3LieAlgebra.basis R).repr
      (so3LieBracket R (∑ i, x i • So3LieAlgebra.basis R i)
        (∑ i, y i • So3LieAlgebra.basis R i)) k =
      pureQuaternionCrossProduct R x y k := by
  have hx : (∑ i, x i • So3LieAlgebra.basis R i : So3LieAlgebra R) = x :=
    (So3LieAlgebra.basis R).sum_repr x
  have hy : (∑ i, y i • So3LieAlgebra.basis R i : So3LieAlgebra R) = y :=
    (So3LieAlgebra.basis R).sum_repr y
  rw [hx, hy]
  show (∑ i, ∑ j, So3LieAlgebra.tensor R i j k * x i * y j) = _
  fin_cases k <;>
    simp [So3LieAlgebra.tensor, Fin.sum_univ_three, pureQuaternionCrossProduct, Quaternions.ofPure,
      Quaternions.imPart]
  all_goals ring

/-- Let `F` be a field and `x, y ∈ F^3`. Then the bracket of `su(2)` at the elements with
coordinates `x` and `y` in the basis `u_1, u_2, u_3` has the coordinates of the bracket of `so(3)_F`
at the elements with coordinates `x` and `y` in the basis `L_1, L_2, L_3`. -/
theorem su2_coords_so3 (F : Type*) [Field F] (x y : Fin 3 → F) (k : Fin 3) :
    (Su2LieAlgebra.basis F).repr
      (su2LieBracket F (∑ i, x i • Su2LieAlgebra.basis F i)
        (∑ i, y i • Su2LieAlgebra.basis F i)) k =
      (So3LieAlgebra.basis F).repr (so3LieBracket F
        (∑ i, x i • So3LieAlgebra.basis F i) (∑ i, y i • So3LieAlgebra.basis F i)) k :=
  rfl

/-- Let `F` be a field and `x, y ∈ F^3`. Then the bracket of `su(2)` at the elements with
coordinates `x` and `y` in the basis `u_1, u_2, u_3` has the coordinates of the cross product of the
pure quaternions with coordinates `x` and `y`. -/
theorem su2_coords (F : Type*) [Field F] (x y : Fin 3 → F) (k : Fin 3) :
    (Su2LieAlgebra.basis F).repr
      (su2LieBracket F (∑ i, x i • Su2LieAlgebra.basis F i)
        (∑ i, y i • Su2LieAlgebra.basis F i)) k =
      pureQuaternionCrossProduct F x y k :=
  (su2_coords_so3 F x y k).trans (so3_coords F x y k)

/-- Let `R` be a commutative ring and `x, y ∈ R^3`. Then the coordinates of the cross product of the
pure quaternions with coordinates `x` and `y` in the standard basis of `R^3` are its entries. -/
theorem cross_coords (R : Type*) [CommRing R] (x y : Fin 3 → R) (k : Fin 3) :
    (Pi.basisFun R (Fin 3)).repr (pureQuaternionCrossProduct R
      (∑ i, x i • Pi.basisFun R (Fin 3) i) (∑ i, y i • Pi.basisFun R (Fin 3) i)) k =
      pureQuaternionCrossProduct R x y k := by
  have hx : (∑ i, x i • Pi.basisFun R (Fin 3) i) = x := by
    simpa using (Pi.basisFun R (Fin 3)).sum_repr x
  have hy : (∑ i, y i • Pi.basisFun R (Fin 3) i) = y := by
    simpa using (Pi.basisFun R (Fin 3)).sum_repr y
  rw [hx, hy, Pi.basisFun_repr]

/-- Let `R` be a commutative ring. Then the coordinate tensor of the bracket of `so(3)_R` in the
basis `L_1, L_2, L_3` is that of the cross product in the standard basis of `R^3`. -/
theorem so3_tensor (R : Type*) [CommRing R] :
    bilinearTensor (So3LieAlgebra.basis R) (So3LieAlgebra.basis R) (So3LieAlgebra.basis R)
        (so3LieBracket R) =
      bilinearTensor (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3)) (Pi.basisFun R (Fin 3))
        (pureQuaternionCrossProduct R) :=
  bilinearTensor_eq_of_coords _ _ _ _ _ _ _ _ fun x y k =>
    (so3_coords R x y k).trans (cross_coords R x y k).symm

/-- Let `F` be a field. Then the bracket of `so(3)_F` and the cross product of pure quaternions over
`F` have the same tensor rank. -/
theorem so3_bilinearRank (F : Type*) [Field F] :
    bilinearRank (so3LieBracket F) = bilinearRank (pureQuaternionCrossProduct F) := by
  rw [bilinearRank_eq (So3LieAlgebra.basis F) (So3LieAlgebra.basis F) (So3LieAlgebra.basis F),
    bilinearRank_eq (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3)) (Pi.basisFun F (Fin 3)),
    so3_tensor]

/-- Let `F` be a field. Then the bracket of `su(2)` and the cross product of pure quaternions over
`F` have the same tensor rank, so the tensor rank five of the cross product is that of the bracket.
-/
theorem main (F : Type*) [Field F] :
    bilinearRank (su2LieBracket F) = bilinearRank (pureQuaternionCrossProduct F) :=
  so3_bilinearRank F

end Su2LieAlgebra.R010479
