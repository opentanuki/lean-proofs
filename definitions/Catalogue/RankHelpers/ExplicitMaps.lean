import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.Basic

/-! Tensor rank bounds for bilinear maps given in coordinates, such as the maps `tensorBilin T`
of explicit tensors `T` and the products of structured matrices.

The upper bounds count products. A bilinear map between the coordinate spaces `R^m`, `R^n`, and
`R^k` has rank at most `m n`, `m k`, and `n k`, and the rank of a tensor is at most the number of
parameters `d` of any map `g` whose image contains every pair `(i, j)` with `T i j o ≠ 0` for
some `o`: one product for each such pair.

The lower bounds are triangular forms of the three flattening bounds. Let `b` be a basis of the
first input `M` of a bilinear map `f : M → N → P`. Suppose that to every index `i` there are a
vector `y i` of `N` and a linear form `φ i` on `P` with `φ i (f (b i) (y i)) ≠ 0`, and that
`φ i (f (b i') (y i)) ≠ 0` for another index `i'` only when `r i' < r i` for a fixed ranking
`r`. Then `x ↦ f x` is injective: if `f x = 0`, the coefficients of `x` vanish by induction on
the ranking. Hence the rank of `f` is at least the number of indices. The same argument applied
to the values of `f` shows that the values span `P` when each basis vector `b k` of `P` has a
value `f (x k) (y k)` whose coordinate `k` is not zero and whose other nonzero coordinates have a
smaller rank. With a constant ranking these conditions say that each index has a private
witness, which covers the tensors with entries `0` and `1` of this shard. -/

namespace OpenTanuki.Phase1

open Module Catalogue

section Ring

variable {R : Type*} [CommRing R] [StrongRankCondition R] {m n k : ℕ}

omit [StrongRankCondition R] in
/-- The value of `tensorBilin T` at two standard basis vectors is the slice `o ↦ T i j o`. -/
theorem tensorBilin_single (T : Tensor m n k R) (i : Fin m) (j : Fin n) (o : Fin k) :
    tensorBilin T (Pi.single i 1) (Pi.single j 1) o = T i j o := by
  rw [tensorBilin_apply, Tensor.eval_single]

/-- The rank of the bilinear map `tensorBilin T : R^m → R^n → R^k` of a tensor `T` is the rank
of `T`. -/
theorem bilinearRank_tensorBilin (T : Tensor m n k R) :
    bilinearRank (tensorBilin T) = tensorRank T := by
  rw [bilinearRank_eq (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin k)),
    bilinearTensor_tensorBilin]

/-- A bilinear map `R^m → R^n → R^k` has rank at most `m n`. -/
theorem bilinearRank_pi_le_mul (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) :
    bilinearRank f ≤ m * n := by
  simpa only [Module.finrank_fin_fun] using bilinearRank_le_finrank_mul_finrank f

/-- A bilinear map `R^m → R^n → R^k` has rank at most `m k`. -/
theorem bilinearRank_pi_le_mul_output (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) :
    bilinearRank f ≤ m * k := by
  simpa only [Module.finrank_fin_fun] using bilinearRank_le_finrank_mul_finrank_output f

/-- A bilinear map `R^m → R^n → R^k` has rank at most `n k`. -/
theorem bilinearRank_pi_le_output_mul (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) :
    bilinearRank f ≤ n * k := by
  simpa only [Module.finrank_fin_fun] using bilinearRank_le_finrank_output_mul_finrank f

omit [StrongRankCondition R] in
/-- The standard basis vector `i` of an algebra `StructAlg R T` given by structure constants is the
coordinate vector `e_i`. -/
theorem structAlg_basis_eq_single {d : ℕ} {T : Tensor d d d R} (i : Fin d) :
    (StructAlg.basis i : StructAlg R T) = (Pi.single i (1 : R) : Fin d → R) :=
  StructAlg.ext fun o => by
    rw [StructAlg.basis_apply]
    simp [Pi.single_apply, eq_comm]

omit [StrongRankCondition R] in
/-- A left unit of an explicit tensor. If the slice of `T` at the index `i₀` of the first mode is
the identity matrix, `T i₀ j o = 1` for `j = o` and `0` otherwise, then the standard basis vector
`e_{i₀}` is a left unit of `tensorBilin T`. -/
theorem tensorBilin_left_unit (T : Tensor m n n R) (i₀ : Fin m)
    (h : ∀ j o, T i₀ j o = if j = o then 1 else 0) (y : Fin n → R) :
    tensorBilin T (Pi.single i₀ 1) y = y := by
  funext o
  rw [tensorBilin_apply, Tensor.eval, Finset.sum_eq_single i₀]
  · simp only [Pi.single_eq_same, mul_one, h, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

omit [StrongRankCondition R] in
/-- A right unit of an explicit tensor. If the slice of `T` at the index `j₀` of the second mode
is the identity matrix, then the standard basis vector `e_{j₀}` is a right unit of
`tensorBilin T`. -/
theorem tensorBilin_right_unit (T : Tensor m n m R) (j₀ : Fin n)
    (h : ∀ i o, T i j₀ o = if i = o then 1 else 0) (x : Fin m → R) :
    tensorBilin T x (Pi.single j₀ 1) = x := by
  funext o
  rw [tensorBilin_apply, Tensor.eval]
  have hj : ∀ i, ∑ j, T i j o * x i * (Pi.single j₀ (1 : R) : Fin n → R) j = T i j₀ o * x i := by
    intro i
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp only [hj, h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

omit [StrongRankCondition R] in
/-- Let `T` be a tensor of format `m × n × k` and `g : D → Fin m × Fin n` a map from a finite
type `D` whose image contains every pair `(i, j)` with `T i j o ≠ 0` for some `o`. Then the rank
of `T` is at most the number of elements of `D`. -/
theorem tensorRank_le_card_of_support {D : Type*} [Fintype D] (T : Tensor m n k R)
    (g : D → Fin m × Fin n) (hg : ∀ i j o, T i j o ≠ 0 → ∃ d, g d = (i, j)) :
    tensorRank T ≤ Fintype.card D := by
  classical
  refine (tensorRank_le_card_support_pairs T (Finset.univ.image g) fun i j hij o => ?_).trans
    Finset.card_image_le
  by_contra h
  obtain ⟨d, hd⟩ := hg i j o h
  exact hij (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, hd⟩)

end Ring

section Field

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P]

/-- The triangular injectivity criterion. Let `b` be a basis of `M` indexed by a finite type `ι`,
and let `f : M → N → P` be bilinear. Suppose that to every index `i` there are `y i ∈ N` and a
linear form `φ i` on `P` with `φ i (f (b i) (y i)) ≠ 0`, and that `φ i (f (b i') (y i)) ≠ 0` for
`i' ≠ i` only when `r i' < r i`. Then `x ↦ f x` is injective. -/
theorem injective_of_triangular {ι : Type*} [Fintype ι] (b : Basis ι F M) (f : M →ₗ[F] N →ₗ[F] P)
    (y : ι → N) (φ : ι → P →ₗ[F] F) (r : ι → ℕ) (hdiag : ∀ i, φ i (f (b i) (y i)) ≠ 0)
    (hoff : ∀ i i', i' ≠ i → φ i (f (b i') (y i)) ≠ 0 → r i' < r i) :
    Function.Injective f := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hval : ∀ i, ∑ i', b.repr x i' * φ i (f (b i') (y i)) = 0 := by
    intro i
    have h0 : φ i (f x (y i)) = 0 := by rw [hx, LinearMap.zero_apply, map_zero]
    rw [← h0]
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hzero : ∀ t, ∀ i, r i = t → b.repr x i = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i hi
      have h := hval i
      rw [Finset.sum_eq_single i] at h
      · exact (mul_eq_zero.mp h).resolve_right (hdiag i)
      · intro i' _ hne
        by_cases hz : φ i (f (b i') (y i)) = 0
        · rw [hz, mul_zero]
        · rw [ih (r i') (hi ▸ hoff i i' hne hz) i' rfl, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ i) h'
  exact b.ext_elem fun i => by rw [hzero _ i rfl, map_zero, Finsupp.zero_apply]

variable [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- The first flattening bound in triangular form: under the hypotheses of
`injective_of_triangular`, the rank of `f` is at least the number of indices of the basis `b` of
the first input. -/
theorem card_le_bilinearRank_of_triangular {ι : Type*} [Fintype ι] (b : Basis ι F M)
    (f : M →ₗ[F] N →ₗ[F] P) (y : ι → N) (φ : ι → P →ₗ[F] F) (r : ι → ℕ)
    (hdiag : ∀ i, φ i (f (b i) (y i)) ≠ 0)
    (hoff : ∀ i i', i' ≠ i → φ i (f (b i') (y i)) ≠ 0 → r i' < r i) :
    Fintype.card ι ≤ bilinearRank f := by
  rw [← Module.finrank_eq_card_basis b]
  exact finrank_le_bilinearRank_of_injective f (injective_of_triangular b f y φ r hdiag hoff)

/-- The second flattening bound in triangular form. Let `b` be a basis of the second input `N`
of `f` indexed by `κ`, and suppose that to every index `j` there are `x j ∈ M` and a linear form
`φ j` on `P` with `φ j (f (x j) (b j)) ≠ 0`, and that `φ j (f (x j) (b j')) ≠ 0` for `j' ≠ j`
only when `r j' < r j`. Then the rank of `f` is at least the number of indices. -/
theorem card_le_bilinearRank_of_triangular_flip {κ : Type*} [Fintype κ] (b : Basis κ F N)
    (f : M →ₗ[F] N →ₗ[F] P) (x : κ → M) (φ : κ → P →ₗ[F] F) (r : κ → ℕ)
    (hdiag : ∀ j, φ j (f (x j) (b j)) ≠ 0)
    (hoff : ∀ j j', j' ≠ j → φ j (f (x j) (b j')) ≠ 0 → r j' < r j) :
    Fintype.card κ ≤ bilinearRank f := by
  rw [← Module.finrank_eq_card_basis b]
  exact finrank_le_bilinearRank_of_injective_flip f
    (injective_of_triangular b f.flip x φ r hdiag hoff)

/-- The third flattening bound in triangular form. Let `b` be a basis of the output `P` of `f`
indexed by `κ`, and suppose that to every index `k` there is a value `f (x k) (y k)` whose
coordinate `k` is not zero and whose coordinate `k' ≠ k` is not zero only when `r k' < r k`. Then
the values of `f` span `P`, so the rank of `f` is at least the number of indices. -/
theorem card_le_bilinearRank_of_triangular_values {κ : Type*} [Fintype κ] (b : Basis κ F P)
    (f : M →ₗ[F] N →ₗ[F] P) (x : κ → M) (y : κ → N) (r : κ → ℕ)
    (hdiag : ∀ k, b.repr (f (x k) (y k)) k ≠ 0)
    (hoff : ∀ k k', k' ≠ k → b.repr (f (x k) (y k)) k' ≠ 0 → r k' < r k) :
    Fintype.card κ ≤ bilinearRank f := by
  classical
  set S := Submodule.span F (Set.range fun p : M × N => f p.1 p.2) with hS
  have hmem : ∀ t, ∀ k, r k = t → b k ∈ S := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk
      set v := f (x k) (y k) with hv
      have hvS : v ∈ S := Submodule.subset_span ⟨(x k, y k), rfl⟩
      have hrest : ∑ k' ∈ Finset.univ.erase k, b.repr v k' • b k' ∈ S := by
        refine Submodule.sum_mem _ fun k' hk' => ?_
        by_cases hz : b.repr v k' = 0
        · rw [hz, zero_smul]
          exact S.zero_mem
        · exact S.smul_mem _ (ih (r k') (hk ▸ hoff k k' (Finset.ne_of_mem_erase hk') hz) k' rfl)
      have key : b.repr v k • b k = v - ∑ k' ∈ Finset.univ.erase k, b.repr v k' • b k' := by
        rw [eq_sub_iff_add_eq,
          Finset.add_sum_erase _ (fun k' => b.repr v k' • b k') (Finset.mem_univ k), b.sum_repr]
      have hk' : b.repr v k • b k ∈ S := by
        rw [key]
        exact S.sub_mem hvS hrest
      exact (S.smul_mem_iff (hdiag k)).mp hk'
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hmem _ k rfl
  have h := finrank_span_values_le_bilinearRank f
  rw [← hS, htop, finrank_top, Module.finrank_eq_card_basis b] at h
  exact h

end Field

section Tensor

variable {F : Type*} [Field F] {m n k : ℕ}

/-- The first flattening bound for an explicit tensor `T` of format `m × n × k`: if every index
`i` of the first mode has a witness `w i = (j, o)` with `T i j o ≠ 0` and `T i' j o ≠ 0` for
`i' ≠ i` only when `r i' < r i`, then the rank of `tensorBilin T` is at least `m`. -/
theorem le_bilinearRank_tensorBilin_first (T : Tensor m n k F) (w : Fin m → Fin n × Fin k)
    (r : Fin m → ℕ) (hdiag : ∀ i, T i (w i).1 (w i).2 ≠ 0)
    (hoff : ∀ i i', i' ≠ i → T i' (w i).1 (w i).2 ≠ 0 → r i' < r i) :
    m ≤ bilinearRank (tensorBilin T) := by
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin m)) (tensorBilin T)
    (fun i => Pi.single (w i).1 1) (fun i => LinearMap.proj (w i).2) r
    (fun i => by simpa [tensorBilin_single] using hdiag i)
    (fun i i' hne hz => hoff i i' hne (by simpa [tensorBilin_single] using hz))
  rwa [Fintype.card_fin] at h

/-- The second flattening bound for an explicit tensor `T`: if every index `j` of the second mode
has a witness `w j = (i, o)` with `T i j o ≠ 0` and `T i j' o ≠ 0` for `j' ≠ j` only when
`r j' < r j`, then the rank of `tensorBilin T` is at least `n`. -/
theorem le_bilinearRank_tensorBilin_second (T : Tensor m n k F) (w : Fin n → Fin m × Fin k)
    (r : Fin n → ℕ) (hdiag : ∀ j, T (w j).1 j (w j).2 ≠ 0)
    (hoff : ∀ j j', j' ≠ j → T (w j).1 j' (w j).2 ≠ 0 → r j' < r j) :
    n ≤ bilinearRank (tensorBilin T) := by
  have h := card_le_bilinearRank_of_triangular_flip (Pi.basisFun F (Fin n)) (tensorBilin T)
    (fun j => Pi.single (w j).1 1) (fun j => LinearMap.proj (w j).2) r
    (fun j => by simpa [tensorBilin_single] using hdiag j)
    (fun j j' hne hz => hoff j j' hne (by simpa [tensorBilin_single] using hz))
  rwa [Fintype.card_fin] at h

/-- The third flattening bound for an explicit tensor `T`: if every index `o` of the output has a
witness `w o = (i, j)` with `T i j o ≠ 0` and `T i j o' ≠ 0` for `o' ≠ o` only when `r o' < r o`,
then the rank of `tensorBilin T` is at least `k`. -/
theorem le_bilinearRank_tensorBilin_third (T : Tensor m n k F) (w : Fin k → Fin m × Fin n)
    (r : Fin k → ℕ) (hdiag : ∀ o, T (w o).1 (w o).2 o ≠ 0)
    (hoff : ∀ o o', o' ≠ o → T (w o).1 (w o).2 o' ≠ 0 → r o' < r o) :
    k ≤ bilinearRank (tensorBilin T) := by
  have h := card_le_bilinearRank_of_triangular_values (Pi.basisFun F (Fin k)) (tensorBilin T)
    (fun o => Pi.single (w o).1 1) (fun o => Pi.single (w o).2 1) r
    (fun o => by simpa [tensorBilin_single] using hdiag o)
    (fun o o' hne hz => hoff o o' hne (by simpa [tensorBilin_single] using hz))
  rwa [Fintype.card_fin] at h

end Tensor

end OpenTanuki.Phase1
