import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Generic Reed-Solomon codes over an arbitrary field, and the algebra of their codewords.

Let `F` be a field and let `σ` be a finite type. The generic points are the variables `a_j`
(`j ∈ σ`) of the polynomial ring `F[a_j : j ∈ σ]`, viewed in its field of fractions
`K = F(a_j : j ∈ σ)`; distinct indices give distinct points. For a finite set `U ⊆ σ` and a
natural number `p`, the generic Reed-Solomon code of dimension `p` on `U` consists of the
codewords `(f(a_b))_{b ∈ U}` of the polynomials `f ∈ K[X]` of degree less than `p`. Its generator
matrix is the `p × σ` Vandermonde matrix with entries `a_b ^ e`: the combinations of its rows are
exactly the codewords. This is Definition 1.4 of Brakensiek, Gopi and Makam, arXiv:2206.05256v4,
which takes `F` finite. The proofs below never use finiteness or the characteristic, so they
hold over every field.

A multiplicity vector `v : σ → ℕ` has weight `|v| = ∑ j, v j` and root polynomial
`∏ j, (X - a_j) ^ v j`. For a natural number `k`, the space `M_k(v)` consists of the multiples of
the root polynomial of degree less than `k`. Its dimension is `k - |v|`, and it shrinks as `v`
grows. When `v` is the indicator vector of a set `A`, `M_k(v)` consists of the polynomials of
degree less than `k` that vanish at the points `a_b` with `b ∈ A`. For a finite family of
polynomials `P i` and numbers `n i`, the polynomials `P i * X ^ e` with `e < n i` span the sum of
the spaces `P i · K[X]_{<n i}`. Hence they are linearly independent exactly when that sum has
dimension `∑ i, n i`.

Linear independence of finitely many polynomials over a field is detected by a nonzero maximal
minor of their coefficient matrix. Two consequences follow. First, linear independence is
reflected along ring homomorphisms: if the images of polynomials over a domain under some ring
homomorphism are independent, then so are the polynomials themselves; this drives the
substitution step in Lovett's proof of the GM-MDS theorem. Second, the dimension of the span of
finitely many polynomials over a field does not change under an extension of the field. -/

open Polynomial Module

namespace OpenTanuki.Coding

section Minors

variable {L : Type*} [Field L]

theorem linearIndependent_row_of_det_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ L) (e : ι → κ) (h : (M.submatrix id e).det ≠ 0) :
    LinearIndependent L M.row := by
  have hu : IsUnit (M.submatrix id e) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h)
  have hli : LinearIndependent L (M.submatrix id e).row :=
    Matrix.linearIndependent_rows_of_isUnit hu
  let f : (κ → L) →ₗ[L] (ι → L) := LinearMap.funLeft L L e
  have : f ∘ M.row = (M.submatrix id e).row := by ext i j; rfl
  rw [← this] at hli
  exact hli.of_comp

theorem exists_det_ne_zero_of_linearIndependent_row {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (M : Matrix ι κ L) (h : LinearIndependent L M.row) :
    ∃ e : ι → κ, (M.submatrix id e).det ≠ 0 := by
  have hrank : M.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨τ, b, hb, hspan, hli⟩ := exists_linearIndependent' L M.col
  have : Finite τ := Finite.of_injective b hb
  have := Fintype.ofFinite τ
  rw [← hspan, finrank_span_eq_card hli] at hrank
  let g : ι ≃ τ := (Fintype.equivOfCardEq hrank).symm
  refine ⟨b ∘ g, ?_⟩
  have hcol : LinearIndependent L (M.submatrix id (b ∘ g)).col := by
    have : (M.submatrix id (b ∘ g)).col = M.col ∘ b ∘ g := by ext l i; rfl
    rw [this]
    exact (hli.comp g g.injective)
  have hu : IsUnit (M.submatrix id (b ∘ g)) := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    exact hcol
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem linearIndependent_row_iff_exists_det_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (M : Matrix ι κ L) :
    LinearIndependent L M.row ↔ ∃ e : ι → κ, (M.submatrix id e).det ≠ 0 :=
  ⟨exists_det_ne_zero_of_linearIndependent_row M,
    fun ⟨e, he⟩ => linearIndependent_row_of_det_ne_zero M e he⟩

end Minors

section Coefficients

variable {A : Type*} [CommRing A]

/-- The coefficient matrix of a family of polynomials: row `i` lists the coefficients of `p i`
in degrees `0, …, N - 1`. -/
noncomputable def coeffMatrix {ι : Type*} (p : ι → A[X]) (N : ℕ) : Matrix ι (Fin N) A :=
  Matrix.of fun i j => (p i).coeff j

theorem coeffMatrix_map {B : Type*} [CommRing B] (φ : A →+* B) {ι : Type*} (p : ι → A[X])
    (N : ℕ) : coeffMatrix (fun i => (p i).map φ) N = (coeffMatrix p N).map φ := by
  ext i j
  simp [coeffMatrix]

variable {L : Type*} [Field L]

theorem linearIndependent_iff_row_coeffMatrix {ι : Type*} (p : ι → L[X]) (N : ℕ)
    (hp : ∀ i, (p i).degree < N) :
    LinearIndependent L p ↔ LinearIndependent L (coeffMatrix p N).row := by
  let q : ι → degreeLT L N := fun i => ⟨p i, mem_degreeLT.mpr (hp i)⟩
  have h1 : LinearIndependent L p ↔ LinearIndependent L q := by
    have : p = (degreeLT L N).subtype ∘ q := rfl
    rw [this]
    exact LinearMap.linearIndependent_iff _ (Submodule.ker_subtype _)
  have h2 : (coeffMatrix p N).row = (degreeLTEquiv L N) ∘ q := by
    ext i j
    rfl
  rw [h1, h2]
  exact (LinearMap.linearIndependent_iff ((degreeLTEquiv L N).toLinearMap)
    (LinearEquiv.ker _)).symm

/-- The minor criterion for a family of polynomials. Let `ψ : A → L` be a ring homomorphism into a
field, let `p` be a finite family of polynomials over `A` of degree less than `N`, and let `M`
be its coefficient matrix. The images of the `p i` in `L[X]` are linearly independent over `L`
exactly when `ψ` does not kill some maximal minor of `M`. -/
theorem linearIndependent_map_iff_exists_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : A →+* L) (p : ι → A[X]) (N : ℕ) (hp : ∀ i, (p i).degree < N) :
    LinearIndependent L (fun i => (p i).map ψ) ↔
      ∃ e : ι → Fin N, ψ ((coeffMatrix p N).submatrix id e).det ≠ 0 := by
  rw [linearIndependent_iff_row_coeffMatrix _ N
    (fun i => (degree_map_le).trans_lt (hp i)), coeffMatrix_map,
    linearIndependent_row_iff_exists_det_ne_zero]
  refine exists_congr fun e => ?_
  rw [RingHom.map_det]
  rfl

theorem exists_degree_lt {ι : Type*} [Fintype ι] (p : ι → A[X]) :
    ∃ N : ℕ, ∀ i, (p i).degree < N := by
  refine ⟨Finset.univ.sup (fun i => (p i).natDegree) + 1, fun i => ?_⟩
  refine (degree_le_natDegree).trans_lt ?_
  have : (p i).natDegree ≤ Finset.univ.sup (fun i => (p i).natDegree) :=
    Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
  exact_mod_cast Nat.lt_succ_of_le this

/-- Linear independence is reflected along ring homomorphisms. Let `φ : A → B` be a ring
homomorphism, let `ψ : A → L` be an injective ring homomorphism into a field and let
`ψ' : B → L'` be a ring homomorphism into a field. If the images in `L'[X]` of a finite family of
polynomials over `A` under `ψ' ∘ φ` are linearly independent over `L'`, then their images under
`ψ` are linearly independent over `L`. -/
theorem linearIndependent_map_of_map_comp {B L' : Type*} [CommRing B] [Field L'] {ι : Type*}
    [Fintype ι] (φ : A →+* B) (ψ : A →+* L) (hψ : Function.Injective ψ) (ψ' : B →+* L')
    (p : ι → A[X]) (h : LinearIndependent L' (fun i => ((p i).map φ).map ψ')) :
    LinearIndependent L (fun i => (p i).map ψ) := by
  classical
  obtain ⟨N, hN⟩ := exists_degree_lt p
  simp_rw [Polynomial.map_map] at h
  obtain ⟨e, he⟩ := (linearIndependent_map_iff_exists_det (ψ'.comp φ) p N hN).mp h
  refine (linearIndependent_map_iff_exists_det ψ p N hN).mpr ⟨e, ?_⟩
  intro h0
  apply he
  have : ((coeffMatrix p N).submatrix id e).det = 0 := by
    apply hψ
    rw [h0, map_zero]
  rw [RingHom.comp_apply, this, map_zero, map_zero]

/-- Linear independence of a finite family of polynomials over a field does not change under an
extension of the field. -/
theorem linearIndependent_map_iff {K : Type*} [Field K] {ι : Type*} [Fintype ι] (ψ : K →+* L)
    (p : ι → K[X]) :
    LinearIndependent L (fun i => (p i).map ψ) ↔ LinearIndependent K p := by
  classical
  obtain ⟨N, hN⟩ := exists_degree_lt p
  have hK := linearIndependent_map_iff_exists_det (RingHom.id K) p N hN
  simp only [Polynomial.map_id, RingHom.id_apply] at hK
  rw [hK, linearIndependent_map_iff_exists_det ψ p N hN]
  exact exists_congr fun e => (map_ne_zero ψ)

end Coefficients

/-! ## Base change of spans of polynomial families -/

section BaseChange

variable {K L : Type*} [Field K] [Field L]

theorem finrank_span_le_of_linearIndependent {κ : Type*} [Finite κ] {τ : Type*} [Fintype τ]
    {f : κ → L[X]} {g : τ → L[X]} (hg : LinearIndependent L g)
    (hgf : ∀ t, g t ∈ Submodule.span L (Set.range f)) :
    Fintype.card τ ≤ finrank L (Submodule.span L (Set.range f)) := by
  have := Module.Finite.span_of_finite L (Set.finite_range f)
  rw [← finrank_span_eq_card hg]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hgf))

/-- The dimension of the span of a finite family of polynomials over a field does not change
under an extension of the field. -/
theorem finrank_span_map_eq (ψ : K →+* L) {κ : Type*} [Fintype κ] (f : κ → K[X]) :
    finrank L (Submodule.span L (Set.range fun c => (f c).map ψ)) =
      finrank K (Submodule.span K (Set.range f)) := by
  obtain ⟨τ, b, hb, hspan, hli⟩ := exists_linearIndependent' K f
  obtain ⟨τ', b', hb', hspan', hli'⟩ := exists_linearIndependent' L fun c => (f c).map ψ
  have : Finite τ := Finite.of_injective b hb
  have : Finite τ' := Finite.of_injective b' hb'
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite τ'
  have e1 : finrank K (Submodule.span K (Set.range f)) = Fintype.card τ := by
    rw [← hspan, finrank_span_eq_card hli]
  have e2 : finrank L (Submodule.span L (Set.range fun c => (f c).map ψ)) = Fintype.card τ' := by
    rw [← hspan', finrank_span_eq_card hli']
  rw [e1, e2]
  apply le_antisymm
  · -- the members `b' t` are independent over `K` as well
    have hli'' : LinearIndependent K (f ∘ b') :=
      (linearIndependent_map_iff ψ (f ∘ b')).mp hli'
    rw [← e1]
    exact finrank_span_le_of_linearIndependent hli'' fun t =>
      Submodule.subset_span ⟨b' t, rfl⟩
  · have hli2 : LinearIndependent L (fun t => (f (b t)).map ψ) :=
      (linearIndependent_map_iff ψ (f ∘ b)).mpr hli
    rw [← e2]
    exact finrank_span_le_of_linearIndependent hli2 fun t =>
      Submodule.subset_span ⟨b t, rfl⟩

end BaseChange

/-! ## Weights of multiplicity vectors -/

section Vectors

variable {σ ι : Type*} [Fintype σ]

/-- The weight `|v| = ∑ j, v j` of a multiplicity vector `v`. -/
def wt (v : σ → ℕ) : ℕ := ∑ j, v j

theorem wt_mono {u v : σ → ℕ} (h : u ≤ v) : wt u ≤ wt v :=
  Finset.sum_le_sum fun j _ => h j

theorem wt_add (u v : σ → ℕ) : wt (u + v) = wt u + wt v := by
  simp [wt, Finset.sum_add_distrib]

theorem wt_single [DecidableEq σ] (j : σ) (n : ℕ) : wt (Pi.single j n) = n := by
  simp [wt]

theorem wt_sub_single [DecidableEq σ] {v : σ → ℕ} {j : σ} (hj : 1 ≤ v j) :
    wt (v - Pi.single j 1) = wt v - 1 := by
  have h : v = (v - Pi.single j 1) + Pi.single j 1 := by
    ext j'
    by_cases h : j' = j
    · subst h; simp; omega
    · simp [h]
  have := wt_add (v - Pi.single j 1) (Pi.single j 1)
  rw [← h, wt_single] at this
  omega

end Vectors

/-! ## Root polynomials -/

section RootPoly

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-- The root polynomial `∏ j, (X - a j) ^ v j` of a multiplicity vector `v` at the points
`a j`. -/
noncomputable def rootPoly (a : σ → R) (v : σ → ℕ) : R[X] :=
  ∏ j, (X - C (a j)) ^ v j

theorem rootPoly_monic (a : σ → R) (v : σ → ℕ) : (rootPoly a v).Monic :=
  monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C (a j)).pow (v j)

theorem natDegree_rootPoly [Nontrivial R] (a : σ → R) (v : σ → ℕ) :
    (rootPoly a v).natDegree = wt v := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun j _ => (monic_X_sub_C (a j)).pow (v j)]
  simp [wt, (monic_X_sub_C _).natDegree_pow]

theorem rootPoly_ne_zero [Nontrivial R] (a : σ → R) (v : σ → ℕ) : rootPoly a v ≠ 0 :=
  (rootPoly_monic a v).ne_zero

theorem map_rootPoly {S : Type*} [CommRing S] (f : R →+* S) (a : σ → R) (v : σ → ℕ) :
    (rootPoly a v).map f = rootPoly (f ∘ a) v := by
  simp [rootPoly, Polynomial.map_prod]

theorem rootPoly_add (a : σ → R) (u v : σ → ℕ) :
    rootPoly a (u + v) = rootPoly a u * rootPoly a v := by
  simp [rootPoly, pow_add, Finset.prod_mul_distrib]

theorem rootPoly_single [DecidableEq σ] (a : σ → R) (j : σ) :
    rootPoly a (Pi.single j 1) = X - C (a j) := by
  rw [rootPoly, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem eval_rootPoly (a : σ → R) (v : σ → ℕ) (x : R) :
    (rootPoly a v).eval x = ∏ j, (x - a j) ^ v j := by
  simp [rootPoly, eval_prod]

end RootPoly

/-! ## Spaces of polynomials with prescribed roots -/

section Spaces

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

theorem mul_mem_degreeLT {p q : K[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q ∈ degreeLT K n) :
    p * q ∈ degreeLT K (m + n) := by
  rw [mem_degreeLT] at hq ⊢
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hpq : p * q = 0
  · simp [hpq]
  have hqn : q.natDegree < n := by
    rwa [degree_eq_natDegree hq0, Nat.cast_lt] at hq
  rw [degree_eq_natDegree hpq, Nat.cast_lt]
  exact natDegree_mul_le.trans_lt (by omega)

theorem eq_zero_of_mem_degreeLT_zero {g : K[X]} (hg : g ∈ degreeLT K 0) : g = 0 := by
  rw [mem_degreeLT] at hg
  by_contra h0
  exact absurd hg (by simp [degree_eq_natDegree h0])

theorem finrank_degreeLT (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]

scoped instance (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  Module.Finite.equiv (degreeLTEquiv K n).symm

/-- The space `M_k(v)` of the polynomials of degree less than `k` that are multiples of the root
polynomial of `v` at the points `a j`, that is, that vanish to order at least `v j` at each
`a j` when the points are distinct. -/
noncomputable def rootSpace (a : σ → K) (k : ℕ) (v : σ → ℕ) : Submodule K K[X] :=
  (degreeLT K (k - wt v)).map (LinearMap.mulLeft K (rootPoly a v))

theorem rootSpace_le_degreeLT (a : σ → K) (k : ℕ) (v : σ → ℕ) :
    rootSpace a k v ≤ degreeLT K k := by
  rintro _ ⟨g, hg, rfl⟩
  have h := mul_mem_degreeLT (le_of_eq (natDegree_rootPoly a v)) hg
  by_cases hk : wt v ≤ k
  · rwa [Nat.add_sub_cancel' hk] at h
  · have : k - wt v = 0 := by omega
    have hg' : g ∈ degreeLT K (k - wt v) := hg
    rw [this] at hg'
    simp [eq_zero_of_mem_degreeLT_zero hg']

scoped instance (a : σ → K) (k : ℕ) (v : σ → ℕ) : FiniteDimensional K (rootSpace a k v) :=
  Submodule.finiteDimensional_of_le (rootSpace_le_degreeLT a k v)

theorem finrank_rootSpace (a : σ → K) (k : ℕ) (v : σ → ℕ) :
    finrank K (rootSpace a k v) = k - wt v := by
  have hinj : Function.Injective (LinearMap.mulLeft K (rootPoly a v)) :=
    fun f g h => mul_left_cancel₀ (rootPoly_ne_zero a v) h
  rw [rootSpace, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_degreeLT]

theorem rootSpace_mono (a : σ → K) (k : ℕ) {u v : σ → ℕ} (huv : u ≤ v) :
    rootSpace a k v ≤ rootSpace a k u := by
  rintro _ ⟨g, hg, rfl⟩
  have hsplit : v = u + (v - u) := by
    ext j; simp only [Pi.add_apply, Pi.sub_apply]; have : u j ≤ v j := huv j; omega
  by_cases hk : wt v < k
  · refine ⟨rootPoly a (v - u) * g, ?_, ?_⟩
    · have h := mul_mem_degreeLT (le_of_eq (natDegree_rootPoly a (v - u))) hg
      have hw : wt v = wt u + wt (v - u) := by rw [← wt_add, ← hsplit]
      refine degreeLT_mono ?_ h
      omega
    · simp only [LinearMap.mulLeft_apply]
      conv_rhs => rw [hsplit, rootPoly_add]
      ring
  · have : k - wt v = 0 := by omega
    have hg' : g ∈ degreeLT K (k - wt v) := hg
    rw [this] at hg'
    simp [eq_zero_of_mem_degreeLT_zero hg']

theorem rootPoly_mem_rootSpace (a : σ → K) {k : ℕ} {v : σ → ℕ} (h : wt v < k) :
    rootPoly a v ∈ rootSpace a k v :=
  ⟨1, mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast (by omega : 0 < k - wt v)),
    by simp⟩

theorem eval_eq_zero_of_mem_rootSpace (a : σ → K) {k : ℕ} {v : σ → ℕ} {j : σ} (hj : 1 ≤ v j)
    {f : K[X]} (hf : f ∈ rootSpace a k v) : f.eval (a j) = 0 := by
  obtain ⟨g, -, rfl⟩ := hf
  simp only [LinearMap.mulLeft_apply, eval_mul, eval_rootPoly]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow (by omega : v j ≠ 0)]),
    zero_mul]

theorem rootSpace_eq_map [DecidableEq σ] (a : σ → K) (k : ℕ) {v : σ → ℕ} {j : σ}
    (hj : 1 ≤ v j) :
    rootSpace a k v = (rootSpace a (k - 1) (v - Pi.single j 1)).map
      (LinearMap.mulLeft K (X - C (a j))) := by
  have hv : v = Pi.single j 1 + (v - Pi.single j 1) := by
    ext j'
    by_cases h : j' = j
    · subst h; simp; omega
    · simp [h]
  have hw := wt_sub_single hj
  have hwj : 1 ≤ wt v := (show 1 ≤ v j from hj).trans
    (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [rootSpace, rootSpace, ← Submodule.map_comp]
  congr 1
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply]
    conv_lhs => rw [hv, rootPoly_add, rootPoly_single]
    ring
  · rw [hw]; congr 1; omega

end Spaces

section Generator

variable {K : Type*} [Field K] {σ : Type*}

/-- The generator matrix of the Reed-Solomon code of dimension `p` at the points `a_b`: the
`p × σ` Vandermonde matrix with entries `a_b ^ e`. -/
def rsGenerator (a : σ → K) (p : ℕ) : Matrix (Fin p) σ K :=
  Matrix.of fun e b => a b ^ (e : ℕ)

/-- The codeword of a polynomial `f` of degree less than `p` is the combination of the rows of
the generator matrix with the coefficients of `f`. -/
theorem vecMul_rsGenerator_coeff (a : σ → K) {p : ℕ} {f : K[X]} (hf : f ∈ degreeLT K p) :
    Matrix.vecMul (fun e : Fin p => f.coeff e) (rsGenerator a p) = fun b => f.eval (a b) := by
  funext b
  by_cases h0 : f = 0
  · subst h0; simp [Matrix.vecMul, dotProduct]
  rw [mem_degreeLT, degree_eq_natDegree h0, Nat.cast_lt] at hf
  simp only [Matrix.vecMul, dotProduct, rsGenerator, Matrix.of_apply]
  rw [eval_eq_sum_range' hf, Fin.sum_univ_eq_sum_range (fun e => f.coeff e * a b ^ e)]

/-- Every combination of the rows of the generator matrix is the codeword of a polynomial of
degree less than `p`. -/
theorem vecMul_rsGenerator (a : σ → K) {p : ℕ} (c : Fin p → K) :
    Matrix.vecMul c (rsGenerator a p) =
      fun b => (∑ e : Fin p, C (c e) * X ^ (e : ℕ)).eval (a b) := by
  funext b
  simp [Matrix.vecMul, dotProduct, rsGenerator, eval_finsetSum]

theorem sum_C_mul_X_pow_mem_degreeLT {p : ℕ} (c : Fin p → K) :
    ∑ e : Fin p, C (c e) * X ^ (e : ℕ) ∈ degreeLT K p :=
  Submodule.sum_mem _ fun e _ => by
    rw [mem_degreeLT]
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast e.2

end Generator

/-! ## Families of shifted multiples and the dimension of their span -/

section Families

variable {K : Type*} [Field K]

theorem span_range_mul_X_pow (p : K[X]) (n : ℕ) :
    Submodule.span K (Set.range fun e : Fin n => p * X ^ (e : ℕ)) =
      (degreeLT K n).map (LinearMap.mulLeft K p) := by
  classical
  have h1 : (Set.range fun e : Fin n => p * X ^ (e : ℕ)) =
      (LinearMap.mulLeft K p) '' (Set.range fun e : Fin n => (X : K[X]) ^ (e : ℕ)) := by
    rw [← Set.range_comp]; rfl
  have h2 : degreeLT K n = Submodule.span K (Set.range fun e : Fin n => (X : K[X]) ^ (e : ℕ)) := by
    rw [degreeLT_eq_span_X_pow]
    congr 1
    ext f
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨m, hm, hf⟩ => ⟨⟨m, hm⟩, hf⟩, fun ⟨e, hf⟩ => ⟨e, e.2, hf⟩⟩
  rw [h1, Submodule.span_image, h2]

/-- The family of the polynomials `P i * X ^ e` for `i ∈ S` and `e < n i`. -/
noncomputable def shiftFamily {ι : Type*} (S : Finset ι) (n : ι → ℕ) (P : ι → K[X]) :
    (Σ i : S, Fin (n i)) → K[X] :=
  fun c => P c.1 * X ^ (c.2 : ℕ)

theorem span_shiftFamily {ι : Type*} (S : Finset ι) (n : ι → ℕ) (P : ι → K[X]) :
    Submodule.span K (Set.range (shiftFamily S n P)) =
      ⨆ i ∈ S, (degreeLT K (n i)).map (LinearMap.mulLeft K (P i)) := by
  rw [show shiftFamily S n P = fun c => P c.1 * X ^ (c.2 : ℕ) from rfl,
    Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
  simp_rw [span_range_mul_X_pow]
  exact iSup_subtype (f := fun i : S => (degreeLT K (n i)).map (LinearMap.mulLeft K (P i)))

theorem linearIndependent_shiftFamily_iff {ι : Type*} (S : Finset ι) (n : ι → ℕ)
    (P : ι → K[X]) :
    LinearIndependent K (shiftFamily S n P) ↔
      ∑ i ∈ S, n i ≤ finrank K ↥(⨆ i ∈ S, (degreeLT K (n i)).map (LinearMap.mulLeft K (P i))) := by
  have hcard : Fintype.card (Σ i : S, Fin (n i)) = ∑ i ∈ S, n i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S n
  rw [linearIndependent_iff_card_eq_finrank_span, hcard, Set.finrank, span_shiftFamily]
  have hle := finrank_range_le_card (R := K) (shiftFamily S n P)
  rw [Set.finrank, span_shiftFamily, hcard] at hle
  omega

theorem finrank_iSup_le_sum {ι : Type*} (S : Finset ι) (n : ι → ℕ) (P : ι → K[X]) :
    finrank K ↥(⨆ i ∈ S, (degreeLT K (n i)).map (LinearMap.mulLeft K (P i))) ≤ ∑ i ∈ S, n i := by
  have hle := finrank_range_le_card (R := K) (shiftFamily S n P)
  rw [Set.finrank, span_shiftFamily, Fintype.card_sigma] at hle
  simp only [Fintype.card_fin] at hle
  rwa [Finset.sum_coe_sort S n] at hle

variable {σ : Type*} [Fintype σ]

theorem finrank_iSup_rootSpace_le {ι : Type*} (a : σ → K) (k : ℕ) (v : ι → σ → ℕ)
    (S : Finset ι) :
    finrank K ↥(⨆ i ∈ S, rootSpace a k (v i)) ≤ ∑ i ∈ S, (k - wt (v i)) :=
  finrank_iSup_le_sum S (fun i => k - wt (v i)) (fun i => rootPoly a (v i))

theorem iSup_rootSpace_le_degreeLT {ι : Type*} (a : σ → K) (k : ℕ) (v : ι → σ → ℕ)
    (S : Finset ι) : (⨆ i ∈ S, rootSpace a k (v i)) ≤ degreeLT K k :=
  iSup₂_le fun i _ => rootSpace_le_degreeLT a k (v i)

scoped instance {ι : Type*} (a : σ → K) (k : ℕ) (v : ι → σ → ℕ) (S : Finset ι) :
    FiniteDimensional K ↥(⨆ i ∈ S, rootSpace a k (v i)) :=
  Submodule.finiteDimensional_of_le (iSup_rootSpace_le_degreeLT a k v S)

end Families

/-! ## Generic points -/

section GenericPoint

variable (F : Type*) [Field F] {σ : Type*}

/-- The generic point: the variables `a_j` of the polynomial ring `F[a_j : j ∈ σ]`, viewed in its
field of fractions. -/
noncomputable def genericPoint (σ : Type*) : σ → FractionRing (MvPolynomial σ F) :=
  fun j => algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.X j)

theorem genericPoint_injective : Function.Injective (genericPoint F σ) :=
  (IsFractionRing.injective _ _).comp MvPolynomial.X_injective

end GenericPoint

/-! ## Renaming variables in fields of rational functions -/

section Rename

variable (F : Type*) [Field F] {σ τ : Type*}

/-- The embedding `F(a_j : j ∈ σ) → F(a_t : t ∈ τ)` induced by an injective map `g : σ → τ`, which
sends `a_j` to `a_{g j}`. -/
noncomputable def renameFrac (g : σ → τ) (hg : Function.Injective g) :
    FractionRing (MvPolynomial σ F) →+* FractionRing (MvPolynomial τ F) :=
  IsFractionRing.lift (A := MvPolynomial σ F)
    (g := (algebraMap (MvPolynomial τ F) (FractionRing (MvPolynomial τ F))).comp
      (MvPolynomial.rename g).toRingHom)
    ((IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective g hg))

theorem renameFrac_genericPoint (g : σ → τ) (hg : Function.Injective g) (j : σ) :
    renameFrac F g hg (genericPoint F σ j) = genericPoint F τ (g j) := by
  rw [renameFrac, genericPoint, IsFractionRing.lift_algebraMap]
  simp [genericPoint]

end Rename

/-! ## Indicator vectors -/

section Indicator

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The indicator vector of a finite set `B ⊆ σ`. -/
def setVec (B : Finset σ) : σ → ℕ := fun j => if j ∈ B then 1 else 0

theorem wt_setVec (B : Finset σ) : wt (setVec B) = B.card := by
  rw [wt, show setVec B = fun j => if j ∈ B then 1 else 0 from rfl, Finset.sum_boole]
  simp

omit [Fintype σ] in
theorem setVec_mono {B C : Finset σ} (h : B ⊆ C) : setVec B ≤ setVec C := by
  intro j
  simp only [setVec]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

omit [Fintype σ] in
theorem setVec_le_one (B : Finset σ) (j : σ) : setVec B j ≤ 1 := by
  simp only [setVec]; split_ifs <;> simp

end Indicator

end OpenTanuki.Coding
