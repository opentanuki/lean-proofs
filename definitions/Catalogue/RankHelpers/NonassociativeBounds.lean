import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Tensor.Flattening
import Catalogue.Basic
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.IdealOperations

/-! Tensor rank bounds for algebras given by structure constants, `StructAlg R T`, and for their
commutators. The multiplication of `StructAlg R T` has coordinate tensor `T` in the standard
basis, and its commutator `(x, y) ↦ x y - y x` has the coordinate tensor
`T i j k - T j i k`, so both ranks are tensor ranks of explicit tensors.

The lower bounds come from the three flattenings. Suppose that `q` rows of a flattening and `q`
of its columns are listed so that the square submatrix they cut out is triangular, with nonzero
entries on the diagonal and zeros below it. Then the submatrix is invertible, the flattening has
rank at least `q`, and so has the tensor. For the first flattening this bounds the rank by
`n` minus the dimension of the left annihilator, for the second by `n` minus the dimension of
the right annihilator, and for the third by the dimension of the span of all products.

The upper bounds count pairs of basis vectors with a nonzero product. When the structure
constants are the images of integers, both the triangular pattern and the number of such pairs
are finite checks over `ℤ`, which `decide` performs, and the cast moves them to every field or
commutative ring. -/

namespace OpenTanuki.Phase1

open Catalogue Module

/-! ### Triangular submatrices of the flattenings -/

section Triangular

variable {F : Type*} [Field F] {m n k q : ℕ}

/-- Let `T` be a tensor of format `m × n × k` over a field, and choose `q` indices `rows a` of
the first mode and `q` pairs `cols a` of indices of the other two modes. If the entry
`T (rows a) (cols b)` vanishes whenever `b < a` and is nonzero when `b = a`, then the tensor
rank of `T` is at least `q`. -/
theorem le_tensorRank_of_triangular_first (T : Tensor m n k F) (rows : Fin q → Fin m)
    (cols : Fin q → Fin n × Fin k)
    (hlow : ∀ a b : Fin q, b < a → T (rows a) (cols b).1 (cols b).2 = 0)
    (hdiag : ∀ a, T (rows a) (cols a).1 (cols a).2 ≠ 0) : q ≤ tensorRank T := by
  refine (le_rank_of_det_submatrix_ne_zero T.flatFirst rows cols ?_).trans (rank_flatFirst_le T)
  have hM : (T.flatFirst.submatrix rows cols).IsUpperTriangular := fun a b hab => hlow a b hab
  rw [Matrix.det_of_isUpperTriangular hM]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => hdiag a

/-- The triangular criterion for the second flattening: choose `q` indices `rows a` of the second
mode and `q` pairs `cols a = (o, i)` of indices of the third and first modes. If the entry
`T i (rows a) o` at `cols b = (o, i)` vanishes whenever `b < a` and is nonzero when `b = a`, then
the tensor rank of `T` is at least `q`. -/
theorem le_tensorRank_of_triangular_second (T : Tensor m n k F) (rows : Fin q → Fin n)
    (cols : Fin q → Fin k × Fin m)
    (hlow : ∀ a b : Fin q, b < a → T (cols b).2 (rows a) (cols b).1 = 0)
    (hdiag : ∀ a, T (cols a).2 (rows a) (cols a).1 ≠ 0) : q ≤ tensorRank T := by
  refine (le_rank_of_det_submatrix_ne_zero T.flatSecond rows cols ?_).trans
    (rank_flatSecond_le T)
  have hM : (T.flatSecond.submatrix rows cols).IsUpperTriangular := fun a b hab => hlow a b hab
  rw [Matrix.det_of_isUpperTriangular hM]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => hdiag a

/-- The triangular criterion for the third flattening: choose `q` indices `rows a` of the third
mode and `q` pairs `cols a = (i, j)` of indices of the first two modes. If the entry
`T i j (rows a)` at `cols b = (i, j)` vanishes whenever `b < a` and is nonzero when `b = a`, then
the tensor rank of `T` is at least `q`. For the structure tensor of an algebra this says that
the products span a subspace of dimension at least `q`. -/
theorem le_tensorRank_of_triangular_third (T : Tensor m n k F) (rows : Fin q → Fin k)
    (cols : Fin q → Fin m × Fin n)
    (hlow : ∀ a b : Fin q, b < a → T (cols b).1 (cols b).2 (rows a) = 0)
    (hdiag : ∀ a, T (cols a).1 (cols a).2 (rows a) ≠ 0) : q ≤ tensorRank T := by
  refine (le_rank_of_det_submatrix_ne_zero T.flatThird rows cols ?_).trans
    (rank_flatThird_le T)
  have hM : (T.flatThird.submatrix rows cols).IsUpperTriangular := fun a b hab => hlow a b hab
  rw [Matrix.det_of_isUpperTriangular hM]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => hdiag a

end Triangular

/-! ### Integer tensors -/

section Integer

variable {m n k q : ℕ}

/-- The image of an integer that is `1` or `-1` is nonzero in every nontrivial ring. -/
theorem intCast_ne_zero_of_unit {R : Type*} [Ring R] [Nontrivial R] {x : ℤ}
    (h : x = 1 ∨ x = -1) : (x : R) ≠ 0 := by
  rcases h with h | h <;> simp [h]

variable {F : Type*} [Field F]

/-- The triangular criterion for the first flattening of a tensor whose entries are the images
of the entries of an integer tensor `Tz`: the entries below the diagonal of the chosen
submatrix of `Tz` are zero and the diagonal entries are `1` or `-1`, which `decide` checks. -/
theorem le_tensorRank_of_int_first (T : Tensor m n k F) (Tz : Tensor m n k ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (rows : Fin q → Fin m)
    (cols : Fin q → Fin n × Fin k)
    (hlow : ∀ a b : Fin q, b < a → Tz (rows a) (cols b).1 (cols b).2 = 0)
    (hdiag : ∀ a, Tz (rows a) (cols a).1 (cols a).2 = 1 ∨ Tz (rows a) (cols a).1 (cols a).2 = -1) :
    q ≤ tensorRank T :=
  le_tensorRank_of_triangular_first T rows cols
    (fun a b hab => by rw [hT, hlow a b hab, Int.cast_zero])
    (fun a => by rw [hT]; exact intCast_ne_zero_of_unit (hdiag a))

/-- The triangular criterion for the second flattening of the image of an integer tensor. -/
theorem le_tensorRank_of_int_second (T : Tensor m n k F) (Tz : Tensor m n k ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (rows : Fin q → Fin n)
    (cols : Fin q → Fin k × Fin m)
    (hlow : ∀ a b : Fin q, b < a → Tz (cols b).2 (rows a) (cols b).1 = 0)
    (hdiag : ∀ a, Tz (cols a).2 (rows a) (cols a).1 = 1 ∨ Tz (cols a).2 (rows a) (cols a).1 = -1) :
    q ≤ tensorRank T :=
  le_tensorRank_of_triangular_second T rows cols
    (fun a b hab => by rw [hT, hlow a b hab, Int.cast_zero])
    (fun a => by rw [hT]; exact intCast_ne_zero_of_unit (hdiag a))

/-- The triangular criterion for the third flattening of the image of an integer tensor. -/
theorem le_tensorRank_of_int_third (T : Tensor m n k F) (Tz : Tensor m n k ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (rows : Fin q → Fin k)
    (cols : Fin q → Fin m × Fin n)
    (hlow : ∀ a b : Fin q, b < a → Tz (cols b).1 (cols b).2 (rows a) = 0)
    (hdiag : ∀ a, Tz (cols a).1 (cols a).2 (rows a) = 1 ∨ Tz (cols a).1 (cols a).2 (rows a) = -1) :
    q ≤ tensorRank T :=
  le_tensorRank_of_triangular_third T rows cols
    (fun a b hab => by rw [hT, hlow a b hab, Int.cast_zero])
    (fun a => by rw [hT]; exact intCast_ne_zero_of_unit (hdiag a))

/-- The image of an integer `±u` is nonzero in a field in which the image of `u` is nonzero. -/
theorem intCast_ne_zero_of_eq_or_eq_neg {x u : ℤ} (hu : (u : F) ≠ 0) (h : x = u ∨ x = -u) :
    (x : F) ≠ 0 := by
  rcases h with h | h <;> simp [h, hu]

/-- The triangular criterion for the first flattening of the image of an integer tensor whose
chosen diagonal entries are `u` or `-u`, for an integer `u` whose image in the field is not zero. -/
theorem le_tensorRank_of_int_first_scaled (T : Tensor m n k F) (Tz : Tensor m n k ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (rows : Fin q → Fin m)
    (cols : Fin q → Fin n × Fin k) (u : ℤ) (hu : (u : F) ≠ 0)
    (hlow : ∀ a b : Fin q, b < a → Tz (rows a) (cols b).1 (cols b).2 = 0)
    (hdiag : ∀ a, Tz (rows a) (cols a).1 (cols a).2 = u ∨ Tz (rows a) (cols a).1 (cols a).2 = -u) :
    q ≤ tensorRank T :=
  le_tensorRank_of_triangular_first T rows cols
    (fun a b hab => by rw [hT, hlow a b hab, Int.cast_zero])
    (fun a => by rw [hT]; exact intCast_ne_zero_of_eq_or_eq_neg hu (hdiag a))

/-- Let `T` be a tensor over a commutative ring that vanishes wherever an integer tensor `Tz`
vanishes. Then the tensor rank of `T` is at most the number of pairs `(i, j)` of indices of the
first two modes for which some entry `Tz i j o` is not zero, a number that `decide` computes. -/
theorem tensorRank_le_card_int_support {R : Type*} [CommRing R] (T : Tensor m n k R)
    (Tz : Tensor m n k ℤ) (hT : ∀ a b c, Tz a b c = 0 → T a b c = 0) :
    tensorRank T ≤
      (Finset.univ.filter fun p : Fin m × Fin n => ∃ o, Tz p.1 p.2 o ≠ 0).card := by
  refine tensorRank_le_card_support_pairs T _ fun i j hij o => hT i j o ?_
  by_contra h
  exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, o, h⟩)

/-- If the structure tensor `T` is the image of an integer tensor `Tz`, then the tensor
`T i j k - T j i k` of the commutator is the image of `Tz i j k - Tz j i k`. -/
theorem commutator_cast {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R} {Tz : Tensor d d d ℤ}
    (hT : ∀ a b c, T a b c = (Tz a b c : R)) (a b c : Fin d) :
    T a b c - T b a c = ((Tz a b c - Tz b a c : ℤ) : R) := by
  rw [hT, hT, Int.cast_sub]

end Integer

/-! ### Algebras given by structure constants -/

section StructAlg

variable {R : Type*} [CommRing R] [StrongRankCondition R] {d : ℕ}

/-- The multiplication rank of `StructAlg R T` is the tensor rank of its structure tensor `T`. -/
theorem algebraRank_structAlg (T : Tensor d d d R) :
    algebraRank R (StructAlg R T) = tensorRank T := by
  rw [algebraRank_eq StructAlg.basis, StructAlg.structureTensor_basis]

omit [StrongRankCondition R] in
/-- The coordinate tensor of the commutator `(x, y) ↦ x y - y x` of `StructAlg R T` in the
standard basis is `T i j k - T j i k`. -/
theorem bilinearTensor_structAlg_commutator (T : Tensor d d d R) :
    bilinearTensor StructAlg.basis StructAlg.basis StructAlg.basis
        (LinearMap.mul R (StructAlg R T) - (LinearMap.mul R (StructAlg R T)).flip) =
      fun i j k => T i j k - T j i k := by
  funext i j k
  simp only [bilinearTensor, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    StructAlg.basis_repr, StructAlg.sub_apply, StructAlg.basis_mul_basis_apply]

/-- The rank of the commutator `(x, y) ↦ x y - y x` of `StructAlg R T` is the tensor rank of
`T i j k - T j i k`. -/
theorem bilinearRank_structAlg_commutator (T : Tensor d d d R) :
    bilinearRank (LinearMap.mul R (StructAlg R T) - (LinearMap.mul R (StructAlg R T)).flip) =
      tensorRank (fun i j k => T i j k - T j i k : Tensor d d d R) := by
  rw [bilinearRank_eq StructAlg.basis StructAlg.basis StructAlg.basis,
    bilinearTensor_structAlg_commutator]

end StructAlg

/-! ### Simple Lie algebras -/

section SimpleLie

variable {F : Type*} [Field F] {d : ℕ}

/-- Let `StructAlg F T` be a Lie algebra whose bracket is its product, through the structure
`StructAlg.lieRing`, and suppose that it is simple. Then its derived algebra `[L, L]` is a nonzero
ideal, since `L` is not abelian, so it is all of `L`: the brackets span `L`, and the
multiplication rank is at least the dimension `d`. -/
theorem le_algebraRank_of_isSimpleLie {T : Tensor d d d F}
    (hself : ∀ x : StructAlg F T, x * x = 0)
    (hleib : ∀ x y z : StructAlg F T, x * (y * z) = x * y * z + y * (x * z))
    (hs : @LieAlgebra.IsSimple F (StructAlg F T) _ (StructAlg.lieRing hself hleib)
      (StructAlg.lieAlgebra hself hleib)) : d ≤ algebraRank F (StructAlg F T) := by
  let _ := StructAlg.lieRing hself hleib
  let _ := StructAlg.lieAlgebra hself hleib
  have htop : (⁅(⊤ : LieIdeal F (StructAlg F T)), ⊤⁆ : LieIdeal F (StructAlg F T)) = ⊤ := by
    rcases hs.eq_bot_or_eq_top ⁅(⊤ : LieIdeal F (StructAlg F T)), ⊤⁆ with h | h
    · exfalso
      refine hs.non_abelian ⟨fun x y => ?_⟩
      exact (LieSubmodule.lie_eq_bot_iff _ _).mp h x (LieSubmodule.mem_top x) y (LieSubmodule.mem_top y)
    · exact h
  have hspan : Submodule.span F (Set.range fun p : StructAlg F T × StructAlg F T => p.1 * p.2) =
      ⊤ := by
    have e := LieSubmodule.lieIdeal_oper_eq_linear_span (R := F) (L := StructAlg F T)
      (⊤ : LieIdeal F (StructAlg F T)) (⊤ : LieIdeal F (StructAlg F T))
    rw [htop, LieSubmodule.top_toSubmodule] at e
    refine eq_top_iff.mpr (le_of_eq_of_le e (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, y, rfl⟩
    exact Submodule.subset_span ⟨((x : StructAlg F T), (y : StructAlg F T)), rfl⟩
  have h := finrank_span_mul_le_algebraRank (F := F) (A := StructAlg F T)
  rw [hspan, finrank_top, finrank_eq_of_basis StructAlg.basis] at h
  exact h

end SimpleLie

end OpenTanuki.Phase1
