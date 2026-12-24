import Catalogue.BrandtSemigroupAlgebras
import Catalogue.Properties.BrandtSemigroups
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The properties of the Brandt semigroup algebras `R[B(G, n)]` that the record O000645 asserts.

* `R[B(G, n)]` is unital (`isUnital`): the element `u := ∑_i [(i, 1, i)] + (1 - n)[0]` (`one`)
  satisfies `u[x] = [x] = [x]u` for every element `x` of `B(G, n)`, since `[(i, 1, i)][(k, h, l)]`
  is `[(k, h, l)]` for `i = k` and `[0]` for the other `n - 1` indices, and `[(i, 1, i)][0] = [0]`.
* `R[B(G, n)]` is associative (`isAssociative`), since the Brandt semigroup is.
* For `n ≥ 2` it is not commutative over a nonzero ring (`not_isCommutative`), by the transfer
  theorem `MagmaAlgebra.isCommutative_iff`.
* The decomposition `R[B(G, n)] ≅ M_n(R[G]) × R` of the record's construction
  (`decomposition_bijective`): the multiplicative linear map `decomposition`, lifted from the magma
  homomorphism `(i, g, j) ↦ (E_{ij}(g), 1)`, `0 ↦ (0, 1)` (`character`), is injective, since its
  matrix part records the coefficients at the triples (`decomposition_fst_coeff`) and its second
  part is the sum of all coefficients (`decomposition_snd`), and surjective, since
  `r[(i, g, j)] - r[0] ↦ (E_{ij}(rg), 0)` and `s[0] ↦ (0, s)`. -/

namespace Catalogue.BrandtSemigroupAlgebras

open OpenTanuki Structures Properties

variable (G : Type*) [Group G] [Fintype G]

/-- The Brandt semigroup algebra `R[B(G, n)]` is associative, since the Brandt semigroup is. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (BrandtSemigroupAlgebras G n R) :=
  MagmaAlgebra.isAssociative R (BrandtSemigroups.isAssociative G n)

/-- For `n ≥ 2` and a nonzero ring `R`, the Brandt semigroup algebra `R[B(G, n)]` is not
commutative: `[(1, 1, 2)][(2, 1, 1)] = [(1, 1, 1)]` and `[(2, 1, 1)][(1, 1, 2)] = [(2, 1, 2)]` are
different basis elements. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (BrandtSemigroupAlgebras G n R) := fun h =>
  BrandtSemigroups.not_isCommutative G hn ((MagmaAlgebra.isCommutative_iff R).1 h)

open BrandtSemigroups MonoidAlgebra in
/-- The identity `u := ∑_i [(i, 1, i)] + (1 - n)[0]` of `R[B(G, n)]`, the preimage of the identity
of `M_n(R[G]) × R`. -/
noncomputable def one (n : ℕ) (R : Type*) [CommRing R] : BrandtSemigroupAlgebras G n R :=
  ∑ i : Fin n, single (elem i 1 i) 1 + single zero (1 - n : R)

omit [Fintype G] in
open BrandtSemigroups MonoidAlgebra in
/-- The `n - 1` terms `[0]` and the term `(1 - n)[0]` cancel. -/
theorem nsmul_add_single_zero {n : ℕ} (hn : 1 ≤ n) (R : Type*) [CommRing R] (r : R) :
    (n - 1) • (single zero r : MonoidAlgebra R (BrandtSemigroups G n)) +
      single zero (r * (1 - n)) = 0 := by
  rw [smul_single, ← single_add, ← single_zero (zero : BrandtSemigroups G n)]
  congr 1
  rw [nsmul_eq_mul, Nat.cast_sub hn]
  push_cast
  ring

open BrandtSemigroups MonoidAlgebra in
/-- The element `u` is a left identity on basis elements: `u (r[x]) = r[x]`. -/
theorem one_mul_single {n : ℕ} (R : Type*) [CommRing R] (a : BrandtSemigroups G n) (r : R) :
    one G n R * single a r = single a r := by
  rw [one, add_mul, Finset.sum_mul, single_mul_single, zero_mul', mul_comm (1 - (n : R)) r]
  simp only [single_mul_single, one_mul]
  rcases a with _ | ⟨k, h, l⟩
  · simp only [mul_zero', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_single,
      ← single_add, nsmul_eq_mul]
    congr 1
    ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_congr rfl (g := fun _ => single zero r) fun i hi => by
        simp [elem_mul_elem, Finset.ne_of_mem_erase hi],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, add_assoc, nsmul_add_single_zero G (Nat.one_le_iff_ne_zero.2
        (Fin.pos k).ne'), add_zero]
    simp [elem_mul_elem]

open BrandtSemigroups MonoidAlgebra in
/-- The element `u` is a right identity on basis elements: `(r[x]) u = r[x]`. -/
theorem single_mul_one {n : ℕ} (R : Type*) [CommRing R] (a : BrandtSemigroups G n) (r : R) :
    single a r * one G n R = single a r := by
  rw [one, mul_add, Finset.mul_sum, single_mul_single, mul_zero']
  simp only [single_mul_single, mul_one]
  rcases a with _ | ⟨k, h, l⟩
  · simp only [zero_mul', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_single,
      ← single_add, nsmul_eq_mul]
    congr 1
    ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      Finset.sum_congr rfl (g := fun _ => single zero r) fun i hi => by
        simp [elem_mul_elem, Ne.symm (Finset.ne_of_mem_erase hi)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin, add_assoc, nsmul_add_single_zero G (Nat.one_le_iff_ne_zero.2
        (Fin.pos l).ne'), add_zero]
    simp [elem_mul_elem]

/-- The Brandt semigroup algebra `R[B(G, n)]` is unital, with identity
`u = ∑_i [(i, 1, i)] + (1 - n)[0]`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (BrandtSemigroupAlgebras G n R) :=
  isUnital_of_one (one G n R) fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨mul_zero _, zero_mul _⟩
    | add x y hx hy => exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
    | single a r => exact ⟨one_mul_single G R a r, single_mul_one G R a r⟩

open BrandtSemigroups MonoidAlgebra

/-- The magma homomorphism from `B(G, n)` to `M_n(R[G]) × R` that sends `(i, g, j)` to the pair of
the matrix with the single entry `g` at `(i, j)` and `1`, and the zero to `(0, 1)`. -/
noncomputable def character (n : ℕ) (R : Type*) [CommRing R] :
    BrandtSemigroups G n →ₙ* Matrix (Fin n) (Fin n) (MonoidAlgebra R G) × R where
  toFun x := match x with
    | zero => (0, 1)
    | elem i g j => (Matrix.single i j (single g 1), 1)
  map_mul' x y := by
    rcases x with _ | ⟨i, g, j⟩ <;> rcases y with _ | ⟨k, h, l⟩
    · show ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), (1 : R)) = (0, 1) * (0, 1)
      simp
    · show ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), (1 : R)) = (0, 1) * (_, 1)
      simp
    · show ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), (1 : R)) = (_, 1) * (0, 1)
      simp
    · rw [elem_mul_elem]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        show (Matrix.single i l (single (g * h) (1 : R)), (1 : R)) =
          (Matrix.single i j (single g 1) * Matrix.single j l (single h 1), 1 * 1)
        rw [Matrix.single_mul_single_same, single_mul_single, one_mul]
      · simp only [hjk, ↓reduceIte]
        show ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), (1 : R)) =
          (Matrix.single i j (single g 1) * Matrix.single k l (single h 1), 1 * 1)
        rw [Matrix.single_mul_single_of_ne (h := hjk), one_mul]

/-- The decomposition map `R[B(G, n)] → M_n(R[G]) × R`, the multiplicative linear map with
`[(i, g, j)] ↦ (E_{ij}(g), 1)` and `[0] ↦ (0, 1)`, which is `x ↦ (x̄, ε(x))` with `ε` the sum of
the coefficients. -/
noncomputable def decomposition (n : ℕ) (R : Type*) [CommRing R] :
    BrandtSemigroupAlgebras G n R →ₙₐ[R] Matrix (Fin n) (Fin n) (MonoidAlgebra R G) × R :=
  MonoidAlgebra.liftMagma R (character G n R)

/-- The decomposition map on `r[x]` is `r` times the image of `x`. -/
theorem decomposition_single (n : ℕ) (R : Type*) [CommRing R] (x : BrandtSemigroups G n) (r : R) :
    decomposition G n R (single x r) = r • character G n R x := by
  simp [decomposition, MonoidAlgebra.liftMagma]

/-- The coefficient of `g` in the entry `(i, j)` of the matrix part of the decomposition of `a`
is the coefficient of `[(i, g, j)]` in `a`. -/
theorem decomposition_fst_coeff (n : ℕ) (R : Type*) [CommRing R] (a : BrandtSemigroupAlgebras G n R)
    (i j : Fin n) (g : G) : ((decomposition G n R a).1 i j).coeff g = a.coeff (elem i g j) := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Prod.fst_add, Matrix.add_apply, coeff_add, Finsupp.add_apply, ha, hb]
  | single x r =>
    rw [decomposition_single]
    rcases x with _ | ⟨i', g', j'⟩
    · simp [character, coeff_single]
    · by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : g' = g <;>
        simp [character, coeff_single, Matrix.single, h1, h2, h3]

/-- The second part of the decomposition of `a` is the sum `ε(a)` of the coefficients of `a`. -/
theorem decomposition_snd (n : ℕ) (R : Type*) [CommRing R] (a : BrandtSemigroupAlgebras G n R) :
    (decomposition G n R a).2 = ∑ x, a.coeff x := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Prod.snd_add, coeff_add, Finsupp.add_apply, ha, hb, Finset.sum_add_distrib]
  | single x r =>
    rw [decomposition_single, Finset.sum_eq_single x (fun b _ hb => by
      simp [coeff_single, Ne.symm hb]) (by simp)]
    rcases x with _ | ⟨i', g', j'⟩ <;> simp [character, coeff_single]

/-- The decomposition map is injective: its matrix part records the coefficients at the triples,
and its second part then the coefficient at `[0]`. -/
theorem decomposition_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (decomposition G n R) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h1 : ∀ i g j, a.coeff (elem i g j) = 0 := fun i g j => by
    rw [← decomposition_fst_coeff, ha]
    rfl
  have h2 := congrArg Prod.snd ha
  rw [decomposition_snd, Fintype.sum_equiv equivOption _ (fun o => a.coeff (equivOption.symm o))
    (fun x => by simp), Fintype.sum_option] at h2
  have h3 : a.coeff zero = 0 := by
    simpa [h1, equivOption] using h2
  ext x
  rcases x with _ | ⟨i, g, j⟩
  · simpa using h3
  · simpa using h1 i g j

/-- The decomposition map as a linear map. -/
noncomputable def decompositionLinear (n : ℕ) (R : Type*) [CommRing R] :
    BrandtSemigroupAlgebras G n R →ₗ[R] Matrix (Fin n) (Fin n) (MonoidAlgebra R G) × R where
  toFun := decomposition G n R
  map_add' := map_add _
  map_smul' := map_smul _

/-- The decomposition map is surjective: `(E_{ij}(r g), 0)` is the image of `r[(i, g, j)] - r[0]`,
and `(0, s)` the image of `s[0]`. -/
theorem decomposition_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (decomposition G n R) := by
  classical
  have hfst : ∀ (i j : Fin n) (c : MonoidAlgebra R G),
      (Matrix.single i j c, (0 : R)) ∈ LinearMap.range (decompositionLinear G n R) := by
    intro i j c
    induction c using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, Matrix.single_zero]; rfl⟩
    | add a b ha hb =>
      have := (LinearMap.range (decompositionLinear G n R)).add_mem ha hb
      rwa [Prod.mk_add_mk, ← Matrix.single_add, add_zero] at this
    | single g r =>
      refine ⟨single (elem i g j) r - single zero r, ?_⟩
      change decomposition G n R _ = _
      rw [map_sub, decomposition_single, decomposition_single]
      simp [character, Matrix.smul_single]
  have hsnd : ∀ s : R, ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), s) ∈
      LinearMap.range (decompositionLinear G n R) := fun s =>
    ⟨single zero s, by
      change decomposition G n R _ = _
      rw [decomposition_single]
      simp [character]⟩
  rintro ⟨M, s⟩
  have hM : (M, s) = ∑ i, ∑ j, (Matrix.single i j (M i j), (0 : R)) +
      ((0 : Matrix (Fin n) (Fin n) (MonoidAlgebra R G)), s) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, add_zero]
      exact Matrix.matrix_eq_sum_single M
    · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add]
  have : (M, s) ∈ LinearMap.range (decompositionLinear G n R) := by
    rw [hM]
    exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hfst i j _)
      (hsnd s)
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

/-- The decomposition `R[B(G, n)] ≅ M_n(R[G]) × R`: the multiplicative linear map
`x ↦ (x̄, ε(x))` with `[(i, g, j)] ↦ (E_{ij}(g), 1)` and `[0] ↦ (0, 1)` is a bijection. -/
theorem decomposition_bijective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Bijective (decomposition G n R) :=
  ⟨decomposition_injective G n R, decomposition_surjective G n R⟩

end Catalogue.BrandtSemigroupAlgebras
