import OpenTanuki.Tensor.Flattening

/-! Contractions and slice spaces. A linear functional on one mode of a tensor `T` is given by a
vector `φ`, acting by the standard pairing. Contracting `T` by `φ` applies the functional on that
mode and keeps the other two, so the result is a matrix. Each contraction is the product of a
flattening of `T` with a fixed matrix, hence its rank is at most the rank of either flattening
that keeps its row or column mode, and at most the tensor rank of `T`.

The coordinate slices of `T` in a mode are the contractions by the coordinate functionals of that
mode. Their span, the slice space, is the image of the contraction map, and its dimension is the
rank of the flattening of `T` in that mode. The coordinate slices are linearly independent exactly
when that flattening has full row rank. Linear maps on the second and third modes do not raise
the rank, as for the first mode. -/

namespace OpenTanuki

open Finset Matrix

variable {m n k m' n' k' : ℕ}

namespace Tensor

section Ring

variable {R : Type*} [CommRing R]

/-- The contraction of a tensor `T` by the linear functional `x ↦ φ · x` on the first mode. It is
the matrix with entries `∑ i, φ i * T i j o`, with rows indexed by the second mode and columns by
the third. -/
def contractFirst (T : Tensor m n k R) (φ : Vec m R) : Matrix (Fin n) (Fin k) R :=
  fun j o => ∑ i, φ i * T i j o

/-- The contraction of a tensor `T` by the linear functional `y ↦ ψ · y` on the second mode. It is
the matrix with entries `∑ j, ψ j * T i j o`, with rows indexed by the first mode and columns by
the third. -/
def contractSecond (T : Tensor m n k R) (ψ : Vec n R) : Matrix (Fin m) (Fin k) R :=
  fun i o => ∑ j, ψ j * T i j o

/-- The contraction of a tensor `T` by the linear functional `w ↦ χ · w` on the third mode. It is
the matrix with entries `∑ o, χ o * T i j o`, with rows indexed by the first mode and columns by
the second. -/
def contractThird (T : Tensor m n k R) (χ : Vec k R) : Matrix (Fin m) (Fin n) R :=
  fun i j => ∑ o, χ o * T i j o

/-- Contracting by a coordinate functional of the first mode gives a coordinate slice. -/
@[simp] theorem contractFirst_single (T : Tensor m n k R) (i : Fin m) :
    T.contractFirst (Pi.single i 1) = Matrix.of (T i) := by
  ext j o
  simp [contractFirst, Pi.single_apply]

/-- Contracting by a coordinate functional of the second mode gives a coordinate slice. -/
@[simp] theorem contractSecond_single (T : Tensor m n k R) (j : Fin n) :
    T.contractSecond (Pi.single j 1) = Matrix.of fun i o => T i j o := by
  ext i o
  simp [contractSecond, Pi.single_apply]

/-- Contracting by a coordinate functional of the third mode gives a coordinate slice. -/
@[simp] theorem contractThird_single (T : Tensor m n k R) (o : Fin k) :
    T.contractThird (Pi.single o 1) = Matrix.of fun i j => T i j o := by
  ext i j
  simp [contractThird, Pi.single_apply]

/-- A contraction in the first mode is the combination `∑ i, φ i • T i` of the coordinate
slices. -/
theorem contractFirst_eq_sum (T : Tensor m n k R) (φ : Vec m R) :
    T.contractFirst φ = ∑ i, φ i • Matrix.of (T i) := by
  ext j o
  simp [contractFirst, Matrix.sum_apply]

/-- A contraction in the second mode is the combination of the coordinate slices of that mode. -/
theorem contractSecond_eq_sum (T : Tensor m n k R) (ψ : Vec n R) :
    T.contractSecond ψ = ∑ j, ψ j • Matrix.of fun i o => T i j o := by
  ext i o
  simp [contractSecond, Matrix.sum_apply]

/-- A contraction in the third mode is the combination of the coordinate slices of that mode. -/
theorem contractThird_eq_sum (T : Tensor m n k R) (χ : Vec k R) :
    T.contractThird χ = ∑ o, χ o • Matrix.of fun i j => T i j o := by
  ext i j
  simp [contractThird, Matrix.sum_apply]

/-- A contraction in the second mode is the transpose of a contraction in the first mode of the
cycled tensor. -/
theorem contractSecond_eq_transpose (T : Tensor m n k R) (ψ : Vec n R) :
    T.contractSecond ψ = (T.cycle.contractFirst ψ)ᵀ := rfl

/-- A contraction in the third mode is a contraction in the first mode of the twice-cycled
tensor. -/
theorem contractThird_eq_contractFirst (T : Tensor m n k R) (χ : Vec k R) :
    T.contractThird χ = T.cycle.cycle.contractFirst χ := rfl

/-- The contraction map of `T` on the first mode, the linear map `φ ↦ T.contractFirst φ`. -/
def contractFirstLinear (T : Tensor m n k R) : Vec m R →ₗ[R] Matrix (Fin n) (Fin k) R where
  toFun φ := T.contractFirst φ
  map_add' φ ψ := by
    ext j o
    simp [contractFirst, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext j o
    simp [contractFirst, Finset.mul_sum, mul_assoc]

/-- The contraction map of `T` on the second mode, the linear map `ψ ↦ T.contractSecond ψ`. -/
def contractSecondLinear (T : Tensor m n k R) : Vec n R →ₗ[R] Matrix (Fin m) (Fin k) R where
  toFun ψ := T.contractSecond ψ
  map_add' φ ψ := by
    ext i o
    simp [contractSecond, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext i o
    simp [contractSecond, Finset.mul_sum, mul_assoc]

/-- The contraction map of `T` on the third mode, the linear map `χ ↦ T.contractThird χ`. -/
def contractThirdLinear (T : Tensor m n k R) : Vec k R →ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun χ := T.contractThird χ
  map_add' φ χ := by
    ext i j
    simp [contractThird, add_mul, Finset.sum_add_distrib]
  map_smul' c χ := by
    ext i j
    simp [contractThird, Finset.mul_sum, mul_assoc]

@[simp] theorem contractFirstLinear_apply (T : Tensor m n k R) (φ : Vec m R) :
    T.contractFirstLinear φ = T.contractFirst φ := rfl

@[simp] theorem contractSecondLinear_apply (T : Tensor m n k R) (ψ : Vec n R) :
    T.contractSecondLinear ψ = T.contractSecond ψ := rfl

@[simp] theorem contractThirdLinear_apply (T : Tensor m n k R) (χ : Vec k R) :
    T.contractThirdLinear χ = T.contractThird χ := rfl

/-- The first slice space of `T`, the span of its coordinate slices `T i` in the first mode. -/
def sliceSpaceFirst (T : Tensor m n k R) : Submodule R (Matrix (Fin n) (Fin k) R) :=
  Submodule.span R (Set.range fun i => Matrix.of (T i))

/-- The second slice space of `T`, the span of its coordinate slices in the second mode. -/
def sliceSpaceSecond (T : Tensor m n k R) : Submodule R (Matrix (Fin m) (Fin k) R) :=
  Submodule.span R (Set.range fun j => Matrix.of fun i o => T i j o)

/-- The third slice space of `T`, the span of its coordinate slices in the third mode. -/
def sliceSpaceThird (T : Tensor m n k R) : Submodule R (Matrix (Fin m) (Fin n) R) :=
  Submodule.span R (Set.range fun o => Matrix.of fun i j => T i j o)

/-- A span of vectors `v i` is the image of the linear map sending `φ` to `∑ i, φ i • v i`. -/
private theorem range_eq_span_of_sum {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module R W] (f : (ι → R) →ₗ[R] W) (v : ι → W) (hf : ∀ φ, f φ = ∑ i, φ i • v i) :
    LinearMap.range f = Submodule.span R (Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    rw [hf]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    rw [hf, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

/-- The first slice space is the image of the contraction map on the first mode. -/
theorem range_contractFirstLinear (T : Tensor m n k R) :
    LinearMap.range T.contractFirstLinear = T.sliceSpaceFirst :=
  range_eq_span_of_sum _ _ fun φ => contractFirst_eq_sum T φ

/-- The second slice space is the image of the contraction map on the second mode. -/
theorem range_contractSecondLinear (T : Tensor m n k R) :
    LinearMap.range T.contractSecondLinear = T.sliceSpaceSecond :=
  range_eq_span_of_sum _ _ fun ψ => contractSecond_eq_sum T ψ

/-- The third slice space is the image of the contraction map on the third mode. -/
theorem range_contractThirdLinear (T : Tensor m n k R) :
    LinearMap.range T.contractThirdLinear = T.sliceSpaceThird :=
  range_eq_span_of_sum _ _ fun χ => contractThird_eq_sum T χ

/-- Every contraction in the first mode lies in the first slice space. -/
theorem contractFirst_mem_sliceSpaceFirst (T : Tensor m n k R) (φ : Vec m R) :
    T.contractFirst φ ∈ T.sliceSpaceFirst := by
  rw [← range_contractFirstLinear]
  exact ⟨φ, rfl⟩

/-- Every contraction in the second mode lies in the second slice space. -/
theorem contractSecond_mem_sliceSpaceSecond (T : Tensor m n k R) (ψ : Vec n R) :
    T.contractSecond ψ ∈ T.sliceSpaceSecond := by
  rw [← range_contractSecondLinear]
  exact ⟨ψ, rfl⟩

/-- Every contraction in the third mode lies in the third slice space. -/
theorem contractThird_mem_sliceSpaceThird (T : Tensor m n k R) (χ : Vec k R) :
    T.contractThird χ ∈ T.sliceSpaceThird := by
  rw [← range_contractThirdLinear]
  exact ⟨χ, rfl⟩

end Ring

end Tensor

section Ring

variable {R : Type*} [CommRing R]

/-- A linear map on the second mode does not raise the rank. -/
theorem tensorRank_mapSecond_le (Q : Matrix (Fin n') (Fin n) R) (X : Tensor m n k R) :
    tensorRank (Tensor.mapSecond Q X) ≤ tensorRank X := by
  have h := tensorRank_transform_le X (1 : Matrix (Fin m) (Fin m) R) Q
    (1 : Matrix (Fin k) (Fin k) R)
  simpa [Tensor.transform] using h

/-- A linear map on the third mode does not raise the rank. -/
theorem tensorRank_mapThird_le (S : Matrix (Fin k') (Fin k) R) (X : Tensor m n k R) :
    tensorRank (Tensor.mapThird S X) ≤ tensorRank X := by
  have h := tensorRank_transform_le X (1 : Matrix (Fin m) (Fin m) R)
    (1 : Matrix (Fin n) (Fin n) R) S
  simpa [Tensor.transform] using h

end Ring

section Field

variable {F : Type*} [Field F]

/-! Ranks of contractions. -/

/-- A contraction in the first mode is the second flattening times a fixed matrix. -/
private theorem contractFirst_eq_flatSecond_mul (T : Tensor m n k F) (φ : Vec m F) :
    T.contractFirst φ =
      T.flatSecond * Matrix.of (fun (oi : Fin k × Fin m) (o : Fin k) =>
        if oi.1 = o then φ oi.2 else 0) := by
  ext j o
  simp only [Tensor.contractFirst, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Tensor.flatSecond,
    Tensor.flatFirst, Tensor.cycle, mul_ite, mul_zero]
  rw [Finset.sum_eq_single o]
  · simp only [ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro b _ hb
    simp [hb]
  · simp

/-- The transpose of a contraction in the first mode is the third flattening times a fixed
matrix. -/
private theorem contractFirst_transpose_eq_flatThird_mul (T : Tensor m n k F) (φ : Vec m F) :
    (T.contractFirst φ)ᵀ =
      T.flatThird * Matrix.of (fun (ij : Fin m × Fin n) (j : Fin n) =>
        if ij.2 = j then φ ij.1 else 0) := by
  ext o j
  simp only [Matrix.transpose_apply, Tensor.contractFirst, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Tensor.flatThird, Tensor.flatFirst, Tensor.cycle, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · simp

/-- The rank of a contraction of `T` in the first mode is at most the rank of the second
flattening of `T`. -/
theorem rank_contractFirst_le_rank_flatSecond (T : Tensor m n k F) (φ : Vec m F) :
    (T.contractFirst φ).rank ≤ T.flatSecond.rank := by
  rw [contractFirst_eq_flatSecond_mul]
  exact Matrix.rank_mul_le_left _ _

/-- The rank of a contraction of `T` in the first mode is at most the rank of the third
flattening of `T`. -/
theorem rank_contractFirst_le_rank_flatThird (T : Tensor m n k F) (φ : Vec m F) :
    (T.contractFirst φ).rank ≤ T.flatThird.rank := by
  rw [← Matrix.rank_transpose, contractFirst_transpose_eq_flatThird_mul]
  exact Matrix.rank_mul_le_left _ _

/-- The rank of a contraction of `T` in the second mode is at most the rank of the third
flattening of `T`. -/
theorem rank_contractSecond_le_rank_flatThird (T : Tensor m n k F) (ψ : Vec n F) :
    (T.contractSecond ψ).rank ≤ T.flatThird.rank := by
  rw [Tensor.contractSecond_eq_transpose, Matrix.rank_transpose]
  exact rank_contractFirst_le_rank_flatSecond T.cycle ψ

/-- The rank of a contraction of `T` in the second mode is at most the rank of the first
flattening of `T`. -/
theorem rank_contractSecond_le_rank_flatFirst (T : Tensor m n k F) (ψ : Vec n F) :
    (T.contractSecond ψ).rank ≤ T.flatFirst.rank := by
  rw [Tensor.contractSecond_eq_transpose, Matrix.rank_transpose]
  exact rank_contractFirst_le_rank_flatThird T.cycle ψ

/-- The rank of a contraction of `T` in the third mode is at most the rank of the first
flattening of `T`. -/
theorem rank_contractThird_le_rank_flatFirst (T : Tensor m n k F) (χ : Vec k F) :
    (T.contractThird χ).rank ≤ T.flatFirst.rank := by
  rw [Tensor.contractThird_eq_contractFirst]
  exact rank_contractFirst_le_rank_flatSecond T.cycle.cycle χ

/-- The rank of a contraction of `T` in the third mode is at most the rank of the second
flattening of `T`. -/
theorem rank_contractThird_le_rank_flatSecond (T : Tensor m n k F) (χ : Vec k F) :
    (T.contractThird χ).rank ≤ T.flatSecond.rank := by
  rw [Tensor.contractThird_eq_contractFirst]
  exact rank_contractFirst_le_rank_flatThird T.cycle.cycle χ

/-- The matrix rank of a contraction of `T` in the first mode is at most the tensor rank
of `T`. -/
theorem rank_contractFirst_le_tensorRank (T : Tensor m n k F) (φ : Vec m F) :
    (T.contractFirst φ).rank ≤ tensorRank T :=
  (rank_contractFirst_le_rank_flatSecond T φ).trans (rank_flatSecond_le T)

/-- The matrix rank of a contraction of `T` in the second mode is at most the tensor rank
of `T`. -/
theorem rank_contractSecond_le_tensorRank (T : Tensor m n k F) (ψ : Vec n F) :
    (T.contractSecond ψ).rank ≤ tensorRank T :=
  (rank_contractSecond_le_rank_flatFirst T ψ).trans (rank_flatFirst_le T)

/-- The matrix rank of a contraction of `T` in the third mode is at most the tensor rank
of `T`. -/
theorem rank_contractThird_le_tensorRank (T : Tensor m n k F) (χ : Vec k F) :
    (T.contractThird χ).rank ≤ tensorRank T :=
  (rank_contractThird_le_rank_flatFirst T χ).trans (rank_flatFirst_le T)

/-! Dimensions of slice spaces. -/

/-- Let `A` be a matrix with rows indexed by `Fin m`, let `e` be a linear equivalence from the
row space `ι → F` to a vector space `W`, and let `S i = e (A i)` for every row `i`. Then the span
of the vectors `S i` has dimension the rank of `A`. -/
private theorem finrank_span_eq_rank_of_linearEquiv {ι W : Type*} [Fintype ι] [AddCommGroup W]
    [Module F W] (A : Matrix (Fin m) ι F) (e : (ι → F) ≃ₗ[F] W) (S : Fin m → W)
    (h : ∀ i, e (A i) = S i) :
    Module.finrank F (Submodule.span F (Set.range S)) = A.rank := by
  have hS : S = fun i => e (A i) := funext fun i => (h i).symm
  subst hS
  rw [Matrix.rank_eq_finrank_span_row, ← LinearEquiv.finrank_map_eq e, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- The coordinate slices `T i` of the first mode span a space of dimension the rank of the first
flattening of `T`. -/
theorem finrank_span_slicesFirst (T : Tensor m n k F) :
    Module.finrank F (Submodule.span F (Set.range T)) = T.flatFirst.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatFirst (LinearEquiv.curry F F (Fin n) (Fin k)) _
    fun _ => rfl

/-- The coordinate slices of the second mode span a space of dimension the rank of the second
flattening of `T`. -/
theorem finrank_span_slicesSecond (T : Tensor m n k F) :
    Module.finrank F (Submodule.span F (Set.range fun j i o => T i j o)) = T.flatSecond.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatSecond
    ((LinearEquiv.funCongrLeft F F (Equiv.prodComm (Fin m) (Fin k))).trans
      (LinearEquiv.curry F F (Fin m) (Fin k))) _ fun _ => rfl

/-- The coordinate slices of the third mode span a space of dimension the rank of the third
flattening of `T`. -/
theorem finrank_span_slicesThird (T : Tensor m n k F) :
    Module.finrank F (Submodule.span F (Set.range fun o i j => T i j o)) = T.flatThird.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatThird (LinearEquiv.curry F F (Fin m) (Fin n)) _
    fun _ => rfl

/-- The first slice space of `T` has dimension the rank of the first flattening of `T`. -/
theorem finrank_sliceSpaceFirst (T : Tensor m n k F) :
    Module.finrank F T.sliceSpaceFirst = T.flatFirst.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatFirst
    ((LinearEquiv.curry F F (Fin n) (Fin k)).trans (Matrix.ofLinearEquiv F)) _ fun _ => rfl

/-- The second slice space of `T` has dimension the rank of the second flattening of `T`. -/
theorem finrank_sliceSpaceSecond (T : Tensor m n k F) :
    Module.finrank F T.sliceSpaceSecond = T.flatSecond.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatSecond
    (((LinearEquiv.funCongrLeft F F (Equiv.prodComm (Fin m) (Fin k))).trans
      (LinearEquiv.curry F F (Fin m) (Fin k))).trans (Matrix.ofLinearEquiv F)) _ fun _ => rfl

/-- The third slice space of `T` has dimension the rank of the third flattening of `T`. -/
theorem finrank_sliceSpaceThird (T : Tensor m n k F) :
    Module.finrank F T.sliceSpaceThird = T.flatThird.rank :=
  finrank_span_eq_rank_of_linearEquiv T.flatThird
    ((LinearEquiv.curry F F (Fin m) (Fin n)).trans (Matrix.ofLinearEquiv F)) _ fun _ => rfl

/-- The coordinate slices `T i` of the first mode are linearly independent exactly when the first
flattening of `T` has rank `m`. -/
theorem linearIndependent_slicesFirst_iff (T : Tensor m n k F) :
    LinearIndependent F T ↔ T.flatFirst.rank = m := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    finrank_span_slicesFirst, eq_comm]

/-- The coordinate slices `fun i o => T i j o` of the second mode are linearly independent exactly
when the second flattening of `T` has rank `n`. -/
theorem linearIndependent_slicesSecond_iff (T : Tensor m n k F) :
    LinearIndependent F (fun j i o => T i j o) ↔ T.flatSecond.rank = n := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    finrank_span_slicesSecond, eq_comm]

/-- The coordinate slices `fun i j => T i j o` of the third mode are linearly independent exactly
when the third flattening of `T` has rank `k`. -/
theorem linearIndependent_slicesThird_iff (T : Tensor m n k F) :
    LinearIndependent F (fun o i j => T i j o) ↔ T.flatThird.rank = k := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    finrank_span_slicesThird, eq_comm]

end Field

end OpenTanuki
