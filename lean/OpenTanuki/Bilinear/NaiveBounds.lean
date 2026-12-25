import OpenTanuki.Bilinear.Substitution
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Elementary bounds on the rank of a bilinear map `f : M → N → P` between free modules of
finite rank. Throughout, `m`, `n`, and `p` denote the ranks of `M`, `N`, and `P`.

The upper bounds come from formulas with few products. Expanding both arguments in bases writes
`f` with one product for each pair of basis vectors, so the rank of `f` is at most `m n`, and
cycling the roles of the three spaces gives `m p` and `n p`. Only the pairs of basis vectors
with a nonzero product are needed, so the rank is also at most the number of such pairs.

The lower bounds come from the three flattenings of `f`. A decomposition of length `r` writes
every partial map `f x : N → P` as a combination of `r` fixed maps, so the range of `x ↦ f x`
has dimension at most `r`. The same argument bounds the range of `y ↦ (x ↦ f x y)`, and the
values of `f` lie in the span of the `r` output vectors. A one-sided unit makes the span of the
values everything, so a product with a unit on a space of dimension `n`, associative or not, has
rank at least `n`. The commutator `(x, y) ↦ μ x y - μ y x` of a product `μ` has rank at least
`n` minus the dimension of the elements that commute with everything, and the anticommutator
`(x, y) ↦ μ x y + μ y x` of a unital product has rank at least `n` when `2` is invertible. -/

namespace OpenTanuki

open Finset Module
open scoped TensorProduct

section Ring

variable {R : Type*} [CommRing R] [StrongRankCondition R]
variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [Module.Free R M] [Module.Finite R M] [Module.Free R N]
  [Module.Finite R N] [Module.Free R P] [Module.Finite R P]

/-- The rank of a bilinear map `f : M → N → P` is at most `m n`, where `m` and `n` are the ranks
of the two inputs: one product for each pair of basis vectors of `M` and `N`. -/
theorem bilinearRank_le_finrank_mul_finrank (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ finrank R M * finrank R N :=
  tensorRank_le_mul_left _

/-- The rank of a bilinear map `f : M → N → P` is at most `m p`, where `m` is the rank of the
first input and `p` the rank of the output: one product for each basis vector of `M` and each
coordinate of the output. -/
theorem bilinearRank_le_finrank_mul_finrank_output (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ finrank R M * finrank R P := by
  rw [Nat.mul_comm]
  exact tensorRank_le_mul_outer _

/-- The rank of a bilinear map `f : M → N → P` is at most `n p`, where `n` is the rank of the
second input and `p` the rank of the output: one product for each basis vector of `N` and each
coordinate of the output. -/
theorem bilinearRank_le_finrank_output_mul_finrank (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ finrank R N * finrank R P :=
  tensorRank_le_mul_right _

/-- The rank of a bilinear map `f : M → N → P` is at most the least of `m n`, `m p`, and `n p`,
where `m`, `n`, and `p` are the ranks of `M`, `N`, and `P`. -/
theorem bilinearRank_le_min_finrank (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ min (finrank R M * finrank R N)
      (min (finrank R M * finrank R P) (finrank R N * finrank R P)) :=
  le_min (bilinearRank_le_finrank_mul_finrank f)
    (le_min (bilinearRank_le_finrank_mul_finrank_output f)
      (bilinearRank_le_finrank_output_mul_finrank f))

/-- A formula for `f` with one product of linear forms for each element of a finite set `s`,
`f x y = ∑ i ∈ s, (a i x * b i y) • c i`, bounds the rank of `f` by the size of `s`. The
coefficients may lie in any commutative ring with the strong rank condition. -/
theorem bilinearRank_le_card_of_eq_sum {ι : Type*} (s : Finset ι) {f : M →ₗ[R] N →ₗ[R] P}
    (a : ι → M →ₗ[R] R) (b : ι → N →ₗ[R] R) (c : ι → P)
    (h : ∀ x y, f x y = ∑ i ∈ s, (a i x * b i y) • c i) : bilinearRank f ≤ s.card := by
  let eM := Module.finBasis R M
  let eN := Module.finBasis R N
  let eP := Module.finBasis R P
  rw [bilinearRank_eq eM eN eP]
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum s (fun t i => a t (eM i)) (fun t j => b t (eN j))
    (fun t o => eP.repr (c t) o) ?_
  funext i j o
  simp only [bilinearTensor, h, Tensor.pure, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Let `bM` and `bN` be finite bases of the inputs of a bilinear map `f`, and let `S` be a set
of pairs of indices such that `f (bM i) (bN j) = 0` for every pair `(i, j)` outside `S`. Then
the rank of `f` is at most the size of `S`: one product for each pair of basis vectors whose
image is not zero. -/
theorem bilinearRank_le_card_support {ι κ : Type*} [Fintype ι] [Fintype κ] (bM : Basis ι R M)
    (bN : Basis κ R N) {f : M →ₗ[R] N →ₗ[R] P} (S : Finset (ι × κ))
    (hS : ∀ i j, (i, j) ∉ S → f (bM i) (bN j) = 0) : bilinearRank f ≤ S.card := by
  classical
  refine bilinearRank_le_card_of_eq_sum S (fun p => bM.coord p.1) (fun p => bN.coord p.2)
    (fun p => f (bM p.1) (bN p.2)) fun x y => ?_
  have hxy : f x y = ∑ p : ι × κ, (bM.coord p.1 x * bN.coord p.2 y) • f (bM p.1) (bN p.2) := by
    conv_lhs => rw [← bM.sum_repr x, ← bN.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, Basis.coord_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [hxy]
  refine (Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_).symm
  rw [hS p.1 p.2 hp, smul_zero]

end Ring

section Basis

variable {R : Type*} [CommRing R] [StrongRankCondition R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A module with a basis indexed by `Fin n` has rank `n`. This turns the dimension bounds of
this file into bounds in `n` for every catalogue object with a declared basis. -/
theorem finrank_eq_of_basis {n : ℕ} (b : Basis (Fin n) R M) : finrank R M = n := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end Basis

section Tensor

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- Let `T` be a tensor of format `m × n × k` and `S` a set of pairs `(i, j)` of indices of the
first two modes such that `T i j o = 0` for every pair outside `S` and every `o`. Then the rank
of `T` is at most the size of `S`. -/
theorem tensorRank_le_card_support_pairs (T : Tensor m n k R) (S : Finset (Fin m × Fin n))
    (hS : ∀ i j, (i, j) ∉ S → ∀ o, T i j o = 0) : tensorRank T ≤ S.card := by
  classical
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum S (fun p => Pi.single p.1 1) (fun p => Pi.single p.2 1)
    (fun p o => T p.1 p.2 o) ?_
  funext i j o
  simp only [Tensor.pure, Finset.sum_apply]
  by_cases hij : (i, j) ∈ S
  · rw [Finset.sum_eq_single_of_mem (i, j) hij]
    · simp
    · rintro ⟨i', j'⟩ _ hne
      by_cases h1 : i = i'
      · subst h1
        have h2 : j ≠ j' := fun h => hne (by rw [h])
        simp [h2]
      · simp [Pi.single_apply, h1]
  · rw [hS i j hij o]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    obtain ⟨i', j'⟩ := p
    by_cases h1 : i = i'
    · subst h1
      have h2 : j ≠ j' := fun h => hij (by rw [h]; exact hp)
      simp [h2]
    · simp [Pi.single_apply, h1]

end Tensor

section Field

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- The first flattening bound. Viewing a bilinear map `f : M → N → P` as the linear map
`x ↦ f x` from `M` to the space of linear maps `N → P`, the rank of `f` is at least the
dimension of its range. -/
theorem finrank_range_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F (LinearMap.range f) ≤ bilinearRank f := by
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hle : LinearMap.range f ≤
      Submodule.span F (Set.range fun i => (b i).smulRight (c i)) := by
    rintro _ ⟨x, rfl⟩
    have hx : f x = ∑ i, a i x • (b i).smulRight (c i) := by
      ext y
      simp only [h, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        smul_smul]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc finrank F (LinearMap.range f)
      ≤ (Set.range fun i => (b i).smulRight (c i)).finrank F := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (bilinearRank f)) := finrank_range_le_card _
    _ = bilinearRank f := Fintype.card_fin _

/-- The second flattening bound. Viewing a bilinear map `f : M → N → P` as the linear map
`y ↦ (x ↦ f x y)` from `N` to the space of linear maps `M → P`, the rank of `f` is at least the
dimension of its range. -/
theorem finrank_range_flip_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F (LinearMap.range f.flip) ≤ bilinearRank f := by
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hle : LinearMap.range f.flip ≤
      Submodule.span F (Set.range fun i => (a i).smulRight (c i)) := by
    rintro _ ⟨y, rfl⟩
    have hy : f.flip y = ∑ i, b i y • (a i).smulRight (c i) := by
      ext x
      simp only [LinearMap.flip_apply, h, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, smul_smul, mul_comm]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc finrank F (LinearMap.range f.flip)
      ≤ (Set.range fun i => (a i).smulRight (c i)).finrank F := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (bilinearRank f)) := finrank_range_le_card _
    _ = bilinearRank f := Fintype.card_fin _

/-- The third flattening bound. The rank of a bilinear map `f : M → N → P` is at least the
dimension of the span of its values `f x y`. -/
theorem finrank_span_values_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F (Submodule.span F (Set.range fun p : M × N => f p.1 p.2)) ≤ bilinearRank f := by
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hle : Submodule.span F (Set.range fun p : M × N => f p.1 p.2) ≤
      Submodule.span F (Set.range c) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change f x y ∈ Submodule.span F (Set.range c)
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc finrank F (Submodule.span F (Set.range fun p : M × N => f p.1 p.2))
      ≤ (Set.range c).finrank F := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (bilinearRank f)) := finrank_range_le_card _
    _ = bilinearRank f := Fintype.card_fin _

/-- Let `b` be a basis of `P` indexed by `κ`, and let `K` be a finite set of indices such that
each basis vector `b k` with `k ∈ K` is a value `f x y` of a bilinear map `f : M → N → P`. Then
the rank of `f` is at least the size of `K`. For the bilinear extension of a binary operation on
a basis, this is the number of values of the operation. -/
theorem card_le_bilinearRank_of_basis_values {κ : Type*} (b : Basis κ F P)
    (f : M →ₗ[F] N →ₗ[F] P) (K : Finset κ) (hK : ∀ k ∈ K, ∃ x y, f x y = b k) :
    K.card ≤ bilinearRank f := by
  have hli : LinearIndependent F fun k : K => b k :=
    b.linearIndependent.comp _ Subtype.val_injective
  have h₁ := finrank_span_eq_card hli
  have hle : Submodule.span F (Set.range fun k : K => b k) ≤
      Submodule.span F (Set.range fun p : M × N => f p.1 p.2) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, y, hxy⟩ := hK k k.2
    exact Submodule.subset_span ⟨(x, y), hxy⟩
  have h₂ : finrank F (Submodule.span F (Set.range fun k : K => b k)) ≤
      finrank F (Submodule.span F (Set.range fun p : M × N => f p.1 p.2)) :=
    Submodule.finrank_mono hle
  have h₃ := finrank_span_values_le_bilinearRank f
  rw [h₁, Fintype.card_coe] at h₂
  omega

/-- The third flattening bound in terms of the linearization `TensorProduct.lift f` of `f`, the
linear map `M ⊗ N → P` with `x ⊗ y ↦ f x y`: the rank of `f` is at least the dimension of the
range of `TensorProduct.lift f`. -/
theorem finrank_range_lift_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F (LinearMap.range (TensorProduct.lift f)) ≤ bilinearRank f := by
  refine le_trans (Submodule.finrank_mono ?_) (finrank_span_values_le_bilinearRank f)
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.lift.tmul]
    exact Submodule.subset_span ⟨(x, y), rfl⟩
  | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw

/-- A bilinear map `f : M → N → P` has rank at least `m - dim ker f`, where `m` is the dimension
of `M` and `ker f` is the subspace of the `x` with `f x y = 0` for every `y`. -/
theorem finrank_sub_finrank_ker_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F M - finrank F (LinearMap.ker f) ≤ bilinearRank f := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker f
  have h₂ := finrank_range_le_bilinearRank f
  omega

/-- A bilinear map `f : M → N → P` has rank at least `n - dim ker f.flip`, where `n` is the
dimension of `N` and `ker f.flip` is the subspace of the `y` with `f x y = 0` for every `x`. -/
theorem finrank_sub_finrank_ker_flip_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    finrank F N - finrank F (LinearMap.ker f.flip) ≤ bilinearRank f := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker f.flip
  have h₂ := finrank_range_flip_le_bilinearRank f
  omega

/-- If `x ↦ f x` is injective, that is, if no nonzero `x` has `f x y = 0` for every `y`, then
the rank of `f : M → N → P` is at least the dimension of `M`. -/
theorem finrank_le_bilinearRank_of_injective (f : M →ₗ[F] N →ₗ[F] P)
    (hf : Function.Injective f) : finrank F M ≤ bilinearRank f := by
  rw [← LinearMap.finrank_range_of_inj hf]
  exact finrank_range_le_bilinearRank f

/-- If `y ↦ (x ↦ f x y)` is injective, that is, if no nonzero `y` has `f x y = 0` for every `x`,
then the rank of `f : M → N → P` is at least the dimension of `N`. -/
theorem finrank_le_bilinearRank_of_injective_flip (f : M →ₗ[F] N →ₗ[F] P)
    (hf : Function.Injective f.flip) : finrank F N ≤ bilinearRank f := by
  rw [← LinearMap.finrank_range_of_inj hf]
  exact finrank_range_flip_le_bilinearRank f

/-- If the values of `f : M → N → P` span `P`, so that its linearization `TensorProduct.lift f`
is surjective, then the rank of `f` is at least the dimension of `P`. -/
theorem finrank_le_bilinearRank_of_surjective_lift (f : M →ₗ[F] N →ₗ[F] P)
    (hf : Function.Surjective (TensorProduct.lift f)) : finrank F P ≤ bilinearRank f := by
  have h := finrank_range_lift_le_bilinearRank f
  rwa [LinearMap.range_eq_top.mpr hf, finrank_top] at h

/-- A left unit forces conciseness. Let `f : M → N → N` be a bilinear map with an element `e`
of `M` such that `f e y = y` for every `y`. Then every element of `N` is a value of `f`, so the
rank of `f` is at least the dimension of `N`. No associativity is assumed. -/
theorem finrank_le_bilinearRank_of_left_unit (f : M →ₗ[F] N →ₗ[F] N) (e : M)
    (he : ∀ y, f e y = y) : finrank F N ≤ bilinearRank f :=
  finrank_le_bilinearRank_of_surjective_lift f fun y =>
    ⟨e ⊗ₜ y, by rw [TensorProduct.lift.tmul, he]⟩

/-- A right unit forces conciseness. Let `f : M → N → M` be a bilinear map with an element `e`
of `N` such that `f x e = x` for every `x`. Then every element of `M` is a value of `f`, so the
rank of `f` is at least the dimension of `M`. No associativity is assumed. -/
theorem finrank_le_bilinearRank_of_right_unit (f : M →ₗ[F] N →ₗ[F] M) (e : N)
    (he : ∀ x, f x e = x) : finrank F M ≤ bilinearRank f :=
  finrank_le_bilinearRank_of_surjective_lift f fun x =>
    ⟨x ⊗ₜ e, by rw [TensorProduct.lift.tmul, he]⟩

/-- A unital product has rank at least its dimension. Let `μ : M → M → M` be a bilinear product
with a two-sided unit `e`, so that `μ e y = y` and `μ x e = x` for all `x` and `y`. Then the
rank of `μ` is at least the dimension of `M`. The product need not be associative, so this
covers Cayley–Dickson algebras, loop algebras, and unital Jordan algebras. Either one of the
two unit laws suffices, and the theorem uses the left one. -/
theorem finrank_le_bilinearRank_of_unit (μ : M →ₗ[F] M →ₗ[F] M) (e : M)
    (he : (∀ y, μ e y = y) ∧ ∀ x, μ x e = x) : finrank F M ≤ bilinearRank μ :=
  finrank_le_bilinearRank_of_left_unit μ e he.1

/-! ### Derived products -/

omit [Module.Finite F M] [Module.Finite F P] in
/-- An element `x` lies in the kernel of the commutator `μ - μ.flip`, the bilinear map
`(x, y) ↦ μ x y - μ y x`, exactly when `μ x y = μ y x` for every `y`. -/
theorem mem_ker_sub_flip_iff (μ : M →ₗ[F] M →ₗ[F] P) (x : M) :
    x ∈ LinearMap.ker (μ - μ.flip) ↔ ∀ y, μ x y = μ y x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    have hy := LinearMap.congr_fun h y
    rwa [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      sub_eq_zero] at hy
  · intro h
    ext y
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      sub_eq_zero, h y]

/-- The commutator bound. Let `μ : M → M → P` be a bilinear map and `Z` a subspace of `M` that
contains every `x` with `μ x y = μ y x` for all `y`, such as the center of an algebra. Then the
commutator `μ - μ.flip`, the bilinear map `(x, y) ↦ μ x y - μ y x`, has rank at least
`dim M - dim Z`. -/
theorem finrank_sub_finrank_le_bilinearRank_sub_flip (μ : M →ₗ[F] M →ₗ[F] P) (Z : Submodule F M)
    (hZ : ∀ x, (∀ y, μ x y = μ y x) → x ∈ Z) :
    finrank F M - finrank F Z ≤ bilinearRank (μ - μ.flip) := by
  have hle : LinearMap.ker (μ - μ.flip) ≤ Z := fun x hx => hZ x ((mem_ker_sub_flip_iff μ x).mp hx)
  have h₁ := Submodule.finrank_mono hle
  have h₂ := finrank_sub_finrank_ker_le_bilinearRank (μ - μ.flip)
  omega

/-- The anticommutator bound. Let `μ : M → M → M` be a bilinear product with a two-sided unit
`e`, over a field in which `2 ≠ 0`, and let `c` be a nonzero scalar. Then the scaled
anticommutator `c • (μ + μ.flip)`, the bilinear map `(x, y) ↦ c (μ x y + μ y x)`, has rank at
least the dimension of `M`. With `c = 1/2` this is the Jordan product `x ∘ y := (xy + yx) / 2`. -/
theorem finrank_le_bilinearRank_smul_add_flip (μ : M →ₗ[F] M →ₗ[F] M) (e : M)
    (h₁ : ∀ y, μ e y = y) (h₂ : ∀ x, μ x e = x) (h2 : (2 : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    finrank F M ≤ bilinearRank (c • (μ + μ.flip)) := by
  have hval : ∀ x y, (c • (μ + μ.flip)) x y = c • (μ x y + μ y x) := fun _ _ => rfl
  have hk : c * (2 * c)⁻¹ * 2 = 1 := by
    rw [show c * (2 * c)⁻¹ * 2 = (2 * c) * (2 * c)⁻¹ by ring]
    exact mul_inv_cancel₀ (mul_ne_zero h2 hc)
  refine finrank_le_bilinearRank_of_left_unit _ ((2 * c)⁻¹ • e) fun y => ?_
  rw [hval, map_smul, map_smul, LinearMap.smul_apply, h₁, h₂, ← smul_add, ← two_smul F y,
    smul_smul, smul_smul, hk, one_smul]

/-- The anticommutator `μ + μ.flip`, the bilinear map `(x, y) ↦ μ x y + μ y x`, of a product
`μ : M → M → M` with a two-sided unit has rank at least the dimension of `M`, over a field in
which `2 ≠ 0`. -/
theorem finrank_le_bilinearRank_add_flip (μ : M →ₗ[F] M →ₗ[F] M) (e : M)
    (h₁ : ∀ y, μ e y = y) (h₂ : ∀ x, μ x e = x) (h2 : (2 : F) ≠ 0) :
    finrank F M ≤ bilinearRank (μ + μ.flip) := by
  simpa only [one_smul] using finrank_le_bilinearRank_smul_add_flip μ e h₁ h₂ h2 one_ne_zero

end Field

end OpenTanuki
