import OpenTanuki.Standard.Blaeser
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Catalogue.SimultaneousProducts
import Mathlib.Algebra.Group.Pi.Units

/-! Bläser's lower bound for products of matrix algebras (Bläser 2003): for an algebra
`A ≅ M_{n_1}(F) × ⋯ × M_{n_t}(F)` over a field `F`,
`5 dim A ≤ 2 R(A) + 6 (n_1 + ⋯ + n_t)`, that is `R(A) ≥ (5/2) dim A - 3 (n_1 + ⋯ + n_t)`.

Over an infinite field the argument for one matrix algebra carries over to every algebra with
two properties. First, units are sparse: a linear family of elements that contains a unit
contains one whose coefficient vector has at most `N` nonzero entries. Second, some commutator
is a unit. Then `5 dim A ≤ 2 R(A) + 6 N`. In a product of matrix algebras the product of the
determinants of the blocks detects units and has degree `n_1 + ⋯ + n_t`, so units are sparse
with `N = n_1 + ⋯ + n_t`, and when no block has size one a commutator is a unit. A finite field
passes to the field of rational functions, over which the rank is no larger. A block of size one
contributes one to the rank through the Alder-Strassen bound for a simple factor, which is more
than its share `5/2 - 3` of the bound. -/

namespace OpenTanuki

open Finset Matrix Module

variable {F : Type*} [Field F]

/-! ### Sparse evaluations and three slices -/

private theorem exists_sparse_eval [Infinite F] {ι : Type*} {p : MvPolynomial ι F} (hp : p ≠ 0) :
    ∃ (s : Finset ι) (a : ι → F), s.card ≤ p.totalDegree ∧ (∀ i ∉ s, a i = 0) ∧
      MvPolynomial.eval a p ≠ 0 := by
  classical
  obtain ⟨e, he⟩ : ∃ e, p.coeff e ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.ext p 0 fun e => (h e).trans (by simp))
  let s := e.support
  let f : s → ι := Subtype.val
  have hfinj : Function.Injective f := Subtype.val_injective
  let q := p.killCompl hfinj
  have hs : (↑s : Set ι) = Set.range f := by
    ext i
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  have hq : q ≠ 0 := by
    intro h
    have hc := congrArg (fun p : MvPolynomial s F => p.coeff (e.comapDomain f hfinj.injOn)) h
    change (p.killCompl hfinj).coeff _ = _ at hc
    rw [MvPolynomial.coeff_killCompl, Finsupp.mapDomain_comapDomain f hfinj e hs.le,
      AddMonoidAlgebra.coeff_zero] at hc
    exact he hc
  obtain ⟨b, hb⟩ : ∃ b : s → F, MvPolynomial.eval b q ≠ 0 := by
    by_contra! h
    exact hq (MvPolynomial.funext fun b => by rw [h b, map_zero])
  let a (i : ι) := if h : i ∈ Set.range f then b ((Equiv.ofInjective f hfinj).symm ⟨i, h⟩) else 0
  have ha : (MvPolynomial.aeval b).comp (MvPolynomial.killCompl (R := F) hfinj) =
      MvPolynomial.aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.killCompl, AlgHom.comp_apply, MvPolynomial.aeval_X]
    by_cases hi : i ∈ Set.range f
    · simp only [a, hi, dite_true, MvPolynomial.aeval_X]
    · simp only [a, hi, dite_false, map_zero]
  refine ⟨s, a, ?_, fun i hi => ?_, ?_⟩
  · calc
      s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ e.sum fun _ e => e := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr he)
  · have hi' : i ∉ Set.range f := hs ▸ hi
    simp only [a, hi', dite_false]
  · have heq : MvPolynomial.eval b q = MvPolynomial.eval a p := by
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval, q] using AlgHom.congr_fun ha p
    rwa [← heq]

private theorem exists_unit_commutator_succ_succ [Infinite F] (n : ℕ) :
    ∃ x y : Matrix (Fin (n + 2)) (Fin (n + 2)) F, IsUnit (x * y - y * x) := by
  classical
  let e : Equiv.Perm (Fin (n + 2)) := Equiv.addRight 1
  let a : Fin (n + 2) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  let x := diagonal a
  let y := e.permMatrix F
  let z := diagonal fun i => a i - a (e i)
  have hz : IsUnit z := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (Matrix.diagonal fun i => a i - a (e i)).det
    rw [Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun he => ?_
    have he' : i = i + 1 := a.injective he
    have hz' : (0 : Fin (n + 2)) = 1 := add_left_cancel (by simpa only [add_zero] using he')
    have hv := congrArg Fin.val hz'
    simp at hv
  have hy : IsUnit y := by
    refine ⟨⟨y, (e⁻¹).permMatrix F, ?_, ?_⟩, rfl⟩
    · change e.permMatrix F * (e⁻¹).permMatrix F = 1
      rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    · change (e⁻¹).permMatrix F * e.permMatrix F = 1
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have he : x * y - y * x = z * y := by
    ext i j
    simp only [x, z, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, y, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj]
    split_ifs with h
    · subst j
      simp
    · simp
  refine ⟨x, y, ?_⟩
  rw [he]
  exact hz.mul hy


section Slices

variable {A : Type*} [Ring A] [Algebra F A] {d : ℕ}

private noncomputable def threeSlice (b : Basis (Fin d) F A) (z x y : A) : Tensor 3 d d F :=
  fun i j o => b.repr ((![z, x, y] : Fin 3 → A) i * b j) o

private theorem threeSlice_bound (b : Basis (Fin d) F A) (z : Aˣ) (x y : A)
    (hxy : IsUnit (((↑z⁻¹ : A) * x) * ((↑z⁻¹ : A) * y) -
      ((↑z⁻¹ : A) * y) * ((↑z⁻¹ : A) * x))) :
    3 * d ≤ 2 * tensorRank (threeSlice b (z : A) x y) := by
  classical
  let k : Fin 3 → A := ![(z : A), x, y]
  let T := threeSlice b (z : A) x y
  have ht (i : Fin 3) (j o : Fin d) : T i j o = b.repr (k i * b j) o := rfl
  have hker : LinearMap.ker T.koszulFirstᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change T.koszulFirstᵀ *ᵥ v = 0 at hv
    let Q (i : Fin 3) := b.equivFun.symm (fun j => v (i, j))
    have hprod (i j : Fin 3) (o : Fin d) :
        b.equivFun (k i * Q j) o = ∑ l, T i l o * v (j, l) := by
      simp only [Q, Basis.equivFun_symm_apply, mul_sum, mul_smul_comm, Basis.equivFun_apply,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have hpair (i j : Fin 3) (hij : i < j) : k j * Q i = k i * Q j := by
      apply b.equivFun.injective
      funext o
      have hsplit (a t : Fin 3) :
          (∑ p : Fin 3 × Fin d, (if p.1 = a then T t p.2 o else 0) * v p) =
            ∑ l, T t l o * v (a, l) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      have he := congrFun hv ((i, j), o)
      simp only [mulVec, dotProduct, Matrix.transpose_apply, Tensor.koszulFirst, hij, ite_true,
        Pi.zero_apply, sub_mul, sum_sub_distrib, hsplit, sub_eq_zero] at he
      rw [hprod, hprod, he]
    have h₁ : x * Q 0 = (z : A) * Q 1 := hpair 0 1 (by decide)
    have h₂ : y * Q 0 = (z : A) * Q 2 := hpair 0 2 (by decide)
    have h₃ : y * Q 1 = x * Q 2 := hpair 1 2 (by decide)
    have hsol (i : Fin 3) (u : A) (h : u * Q 0 = (z : A) * Q i) :
        Q i = ((↑z⁻¹ : A) * u) * Q 0 := by
      rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]
    have hv₁ := hsol 1 x h₁
    have hv₂ := hsol 2 y h₂
    have hc : (((↑z⁻¹ : A) * x) * ((↑z⁻¹ : A) * y) -
        ((↑z⁻¹ : A) * y) * ((↑z⁻¹ : A) * x)) * Q 0 = 0 := by
      rw [sub_mul, sub_eq_zero]
      have he := congrArg (fun a : A => (↑z⁻¹ : A) * a) h₃.symm
      rw [hv₁, hv₂] at he
      simpa only [mul_assoc] using he
    obtain ⟨u, hu⟩ := hxy
    have hv₀ : Q 0 = 0 := by
      have he := congrArg (fun a : A => (↑u⁻¹ : A) * a) hc
      change (↑u⁻¹ : A) * (_ * Q 0) = _ at he
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at he
    have hQ (i : Fin 3) : Q i = 0 := by
      fin_cases i
      · exact hv₀
      · change Q 1 = 0
        rw [hv₁, hv₀, mul_zero]
      · change Q 2 = 0
        rw [hv₂, hv₀, mul_zero]
    funext p
    have he := b.equivFun.symm.injective ((hQ p.1).trans (map_zero _).symm)
    exact congrFun he p.2
  have hd : 3 * d ≤ T.koszulFirst.rank := by
    rw [← Matrix.rank_transpose]
    let M : (Fin 3 × Fin d → F) →ₗ[F] ((Fin 3 × Fin 3) × Fin d → F) := T.koszulFirstᵀ.mulVecLin
    have hz : finrank F (LinearMap.ker M) = 0 :=
      (LinearEquiv.ofEq _ _ hker).finrank_eq.trans (finrank_bot F _)
    have he := M.finrank_range_add_finrank_ker
    simp only [hz, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at he
    exact he.ge
  exact hd.trans (rank_koszulFirst_le T)

end Slices

/-! ### Algebras with sparse units -/

/-- Bläser's bound for an algebra with sparse units: if every linear family `L` of elements that
contains a unit contains a unit `L a` with at most `N` nonzero coefficients `a i`, and some
commutator is a unit, then `5 dim A ≤ 2 R(A) + 6 N`. -/
theorem five_mul_finrank_le_of_sparse_units [Infinite F] {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] (N : ℕ)
    (hsparse : ∀ {ι : Type} [Fintype ι] (L : (ι → F) →ₗ[F] A), (∃ a, IsUnit (L a)) →
      ∃ (s : Finset ι) (a : ι → F), s.card ≤ N ∧ (∀ i ∉ s, a i = 0) ∧ IsUnit (L a))
    (hcomm : ∃ x y : A, IsUnit (x * y - y * x)) :
    5 * finrank F A ≤ 2 * algebraRank F A + 6 * N := by
  classical
  let r := algebraRank F A
  obtain ⟨f, g, c, h⟩ := exists_bilinearRank_sum (LinearMap.mul F A)
  change Fin r → A →ₗ[F] F at f g
  change Fin r → A at c
  change ∀ x y : A, x * y = ∑ i : Fin r, (f i x * g i y) • c i at h
  obtain ⟨s, _, hs, e, he⟩ := exists_eval_basis_in (univ : Finset (Fin r)) f (by
    intro a ha
    have hx := h a 1
    have hz : (∑ i : Fin r, (f i a * g i 1) • c i) = 0 :=
      sum_eq_zero fun i hi => by rw [ha i hi, zero_mul, zero_smul]
    rwa [mul_one, hz] at hx)
  obtain ⟨sz, az, hsz, haz, hunit⟩ := hsparse e.symm.toLinearMap
    ⟨e (1 : A), by change IsUnit (e.symm (e (1 : A))); rw [e.symm_apply_apply]; exact isUnit_one⟩
  obtain ⟨z, hz⟩ := hunit
  let L : (s → F) →ₗ[F] A := (LinearMap.mul F A (↑z⁻¹ : A)).comp e.symm.toLinearMap
  have hL : Function.Surjective L := by
    intro m
    refine ⟨e ((z : A) * m), ?_⟩
    change (↑z⁻¹ : A) * e.symm (e ((z : A) * m)) = m
    rw [e.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨a₀, b₀, h₀⟩ := hcomm
  let V := ((LinearMap.mul F A a₀) - (LinearMap.mul F A).flip a₀).comp L
  have hV : ∃ a, IsUnit (V a) := by
    obtain ⟨q, hq⟩ := hL b₀
    exact ⟨q, by change IsUnit (a₀ * L q - L q * a₀); rwa [hq]⟩
  obtain ⟨sy, ay, hsy, hay, hy⟩ := hsparse V hV
  let b := L ay
  let U := ((LinearMap.mul F A).flip b - LinearMap.mul F A b).comp L
  have hU : ∃ a, IsUnit (U a) := by
    obtain ⟨q, hq⟩ := hL a₀
    exact ⟨q, by change IsUnit (L q * b - b * L q); rwa [hq]⟩
  obtain ⟨sx, ax, hsx, hax, hx⟩ := hsparse U hU
  let w := (sz ∪ sx ∪ sy)ᶜ
  let killed := w.map (Function.Embedding.subtype (· ∈ s))
  let rest := killedᶜ
  have hsize : finrank F A - 3 * N ≤ killed.card := by
    have h1 := Finset.card_union_le sz sx
    have h2 := Finset.card_union_le (sz ∪ sx) sy
    simp only [killed, w, card_map, card_compl, Fintype.card_coe, hs]
    omega
  let K : Fin 3 → A := ![e.symm az, e.symm ax, e.symm ay]
  let E := Pi.basisFun F (Fin 3)
  let B := Module.finBasis F A
  let T := threeSlice B (e.symm az) (e.symm ax) (e.symm ay)
  let p : (Fin 3 → F) →ₗ[F] A := E.constr F K
  let m := (LinearMap.mul F A).comp p
  have hT : bilinearRank m = tensorRank T := by
    rw [bilinearRank_eq E B B]
    congr 1
    funext i j o
    simp only [bilinearTensor, m, LinearMap.comp_apply, p, Basis.constr_basis]
    rfl
  have hkill (i : Fin r) (hi : i ∈ killed) (x : Fin 3 → F) : f i (p x) = 0 := by
    obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
    have hnot : i' ∉ sz ∪ sx ∪ sy := mem_compl.mp hi'
    have hz' : f i' (e.symm az) = 0 := by
      rw [← he, e.apply_symm_apply]
      exact haz i' (fun hi => hnot (mem_union_left _ (mem_union_left _ hi)))
    have hx' : f i' (e.symm ax) = 0 := by
      rw [← he, e.apply_symm_apply]
      exact hax i' (fun hi => hnot (mem_union_left _ (mem_union_right _ hi)))
    have hy' : f i' (e.symm ay) = 0 := by
      rw [← he, e.apply_symm_apply]
      exact hay i' (fun hi => hnot (mem_union_right _ hi))
    have hh : (f i').comp p = 0 := by
      apply E.ext
      intro t
      simp only [LinearMap.comp_apply, p, Basis.constr_basis, LinearMap.zero_apply]
      fin_cases t
      · exact hz'
      · exact hx'
      · exact hy'
    exact LinearMap.congr_fun hh x
  have hrank : tensorRank T ≤ rest.card := by
    rw [← hT]
    apply bilinearRank_le_of_sum rest (fun i => (f i).comp p) g c
    intro x y
    change p x * y = ∑ i ∈ rest, (f i (p x) * g i y) • c i
    rw [h]
    symm
    apply sum_subset (subset_univ rest)
    intro i _ hi
    have hii : i ∈ killed := Classical.byContradiction fun hh => hi (mem_compl.mpr hh)
    rw [hkill i hii x, zero_mul, zero_smul]
  have hKoszul : 3 * finrank F A ≤ 2 * tensorRank T := by
    have hu := threeSlice_bound B z (e.symm ax) (e.symm ay) hx
    rw [hz] at hu
    exact hu
  have hcard : rest.card + killed.card = r := by
    simp only [rest, card_compl_add_card, Fintype.card_fin]
  change 5 * finrank F A ≤ 2 * r + 6 * N
  omega

/-! ### Products of matrix algebras -/

section Products

variable {t : ℕ} (n : Fin t → ℕ)

/-- In a product of matrix algebras the product of the block determinants detects units and has
degree `∑ n l`, so a linear family that contains a unit contains one with at most `∑ n l`
nonzero coefficients. -/
private theorem exists_sparse_unit_pi [Infinite F] {ι : Type*} [Fintype ι]
    (L : (ι → F) →ₗ[F] ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F)) (h : ∃ a, IsUnit (L a)) :
    ∃ (s : Finset ι) (a : ι → F), s.card ≤ ∑ l, n l ∧ (∀ i ∉ s, a i = 0) ∧ IsUnit (L a) := by
  classical
  let E := Pi.basisFun F ι
  let P (l : Fin t) : Matrix (Fin (n l)) (Fin (n l)) (MvPolynomial ι F) := fun i j =>
    ∑ u, MvPolynomial.C (L (E u) l i j) * MvPolynomial.X u
  have hdeg (l : Fin t) (i j : Fin (n l)) : (P l i j).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u _
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (L (E u) l i j)) (MvPolynomial.X u)
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using h
  have hdet (l : Fin t) : (P l).det.totalDegree ≤ n l := by
    rw [Matrix.det_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    calc
      _ ≤ ∑ _i : Fin (n l), 1 := sum_le_sum fun i _ => hdeg l (σ i) i
      _ = n l := by simp
  let q : MvPolynomial ι F := ∏ l, (P l).det
  have hq : q.totalDegree ≤ ∑ l, n l :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun l _ => hdet l)
  have heval (a : ι → F) : MvPolynomial.eval a q = ∏ l, (L a l).det := by
    simp only [q, map_prod]
    refine prod_congr rfl fun l _ => ?_
    have hm : (MvPolynomial.eval a).mapMatrix (P l) = L a l := by
      ext i j
      change MvPolynomial.eval a (P l i j) = L a l i j
      conv_rhs => rw [← E.sum_repr a]
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
        Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E,
        Pi.basisFun_repr]
      exact sum_congr rfl fun u _ => mul_comm _ _
    rw [RingHom.map_det, hm]
  have hunit (a : ι → F) : IsUnit (L a) ↔ MvPolynomial.eval a q ≠ 0 := by
    rw [heval, Pi.isUnit_iff, prod_ne_zero_iff]
    simp only [mem_univ, true_implies, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  obtain ⟨a, ha⟩ := h
  have hne : q ≠ 0 := by
    intro hz
    have h0 := (hunit a).mp ha
    rw [hz, map_zero] at h0
    exact h0 rfl
  obtain ⟨s, c, hs, hc, hc'⟩ := exists_sparse_eval hne
  exact ⟨s, c, hs.trans hq, hc, (hunit c).mpr hc'⟩

/-- A matrix algebra of size other than one has a unit commutator. -/
private theorem exists_unit_commutator_matrix [Infinite F] :
    ∀ (m : ℕ), m ≠ 1 → ∃ x y : Matrix (Fin m) (Fin m) F, IsUnit (x * y - y * x)
  | 0, _ => ⟨0, 0, isUnit_of_subsingleton _⟩
  | 1, h => absurd rfl h
  | k + 2, _ => exists_unit_commutator_succ_succ k

/-- A product of matrix algebras without blocks of size one has a unit commutator. -/
private theorem exists_unit_commutator_pi [Infinite F] (hn : ∀ l, n l ≠ 1) :
    ∃ x y : (l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F, IsUnit (x * y - y * x) := by
  choose x y hxy using fun l => exists_unit_commutator_matrix (F := F) (n l) (hn l)
  exact ⟨x, y, Pi.isUnit_iff.mpr hxy⟩

/-- The dimension of a product of matrix algebras is the sum of the squares of the sizes. -/
theorem finrank_pi_matrix (F : Type*) [Field F] :
    finrank F ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F) = ∑ l, n l ^ 2 := by
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]

private theorem blaeser_pi_of_infinite [Infinite F] (hn : ∀ l, n l ≠ 1) :
    5 * ∑ l, n l ^ 2 ≤
      2 * algebraRank F ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F) + 6 * ∑ l, n l := by
  rw [← finrank_pi_matrix n F]
  exact five_mul_finrank_le_of_sparse_units (∑ l, n l) (fun L h => exists_sparse_unit_pi n L h)
    (exists_unit_commutator_pi n hn)

/-- The basis of matrix units of the blocks, ordered by block and then by rows and columns. -/
noncomputable def piMatrixBasis (R : Type*) [CommRing R] :
    Basis (Fin (∑ l, n l * n l)) R ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) R) :=
  (Pi.basis fun l => (Matrix.stdBasis R (Fin (n l)) (Fin (n l))).reindex finProdFinEquiv).reindex
    finSigmaFinEquiv

/-- A ring homomorphism between algebras with bases that is semilinear over a ring homomorphism
of the scalars and maps basis to basis maps the structure tensor entrywise. -/
theorem structureTensor_eq_map_of_ringHom {R S A B : Type*} [CommRing R] [CommRing S] [Ring A]
    [Algebra R A] [Ring B] [Algebra S B] {d : ℕ} (bA : Basis (Fin d) R A) (bB : Basis (Fin d) S B)
    (f : R →+* S) (φ : A →+* B) (hφ : ∀ (c : R) (x : A), φ (c • x) = f c • φ x)
    (hb : ∀ i, φ (bA i) = bB i) :
    structureTensor bB = fun i j o => f (structureTensor bA i j o) := by
  have hrepr (x : A) (o : Fin d) : bB.repr (φ x) o = f (bA.repr x o) := by
    have hx : φ x = ∑ i, f (bA.repr x i) • bB i := by
      conv_lhs => rw [← bA.sum_repr x]
      rw [map_sum]
      simp only [hφ, hb]
    rw [hx, bB.repr_sum_self]
  funext i j o
  rw [structureTensor_apply, structureTensor_apply, ← hb i, ← hb j, ← map_mul, hrepr]

private theorem structureTensor_piMatrixBasis_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    structureTensor (piMatrixBasis n S) =
      fun i j o => f (structureTensor (piMatrixBasis n R) i j o) := by
  classical
  let φ : ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) R) →+*
      ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) S) :=
    RingHom.pi fun l => f.mapMatrix.comp
      (Pi.evalRingHom (fun l => Matrix (Fin (n l)) (Fin (n l)) R) l)
  have hφ (x : (l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) R) (l : Fin t) :
      φ x l = (x l).map f := rfl
  refine structureTensor_eq_map_of_ringHom _ _ f φ (fun c x => ?_) (fun o => ?_)
  · funext l
    rw [hφ, Pi.smul_apply, Pi.smul_apply, hφ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  · obtain ⟨⟨l, u⟩, rfl⟩ := finSigmaFinEquiv.surjective o
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective u
    simp only [piMatrixBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Pi.basis_apply,
      Matrix.stdBasis_eq_single]
    funext l'
    rw [hφ]
    by_cases hl : l' = l
    · subst hl
      simp only [Pi.single_eq_same]
      ext a b
      simp only [Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    · simp only [Pi.single_eq_of_ne hl]
      ext a b
      simp

/-- A homomorphism of fields never raises the rank of a product of matrix algebras. -/
theorem algebraRank_pi_matrix_map_le {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    algebraRank L ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) L) ≤
      algebraRank K ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) K) := by
  rw [algebraRank_eq (piMatrixBasis n L), algebraRank_eq (piMatrixBasis n K),
    structureTensor_piMatrixBasis_map n f]
  exact tensorRank_map_le f _

/-- Bläser's bound for a product of matrix algebras without blocks of size one, over any
field. -/
theorem blaeser_pi_matrix_of_ne_one (F : Type*) [Field F] (hn : ∀ l, n l ≠ 1) :
    5 * ∑ l, n l ^ 2 ≤
      2 * algebraRank F ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F) + 6 * ∑ l, n l := by
  let K := FractionRing (Polynomial F)
  have : Infinite K := Infinite.of_injective (algebraMap (Polynomial F) K)
    (IsFractionRing.injective (Polynomial F) K)
  let f : F →+* K := (algebraMap (Polynomial F) K).comp Polynomial.C
  have h := blaeser_pi_of_infinite (F := K) n hn
  have hle := algebraRank_pi_matrix_map_le n f
  omega

end Products

/-- The product over `Fin (t + 1)` splits into the factor `l` and the product of the others. -/
private def algEquivPiSplit {t : ℕ} (A : Fin (t + 1) → Type*) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] (l : Fin (t + 1)) :
    (∀ i, A i) ≃ₐ[F] A l × (∀ j : Fin t, A (l.succAbove j)) where
  toFun x := (x l, fun j => x (l.succAbove j))
  invFun x := Fin.insertNth l x.1 x.2
  left_inv x := Fin.insertNth_self_removeNth l x
  right_inv x := Prod.ext (Fin.insertNth_apply_same l x.1 x.2)
    (funext fun j => Fin.insertNth_apply_succAbove l x.1 x.2 j)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Bläser's bound for products of matrix algebras: for every field `F` and sizes `n l`,
`5 dim A ≤ 2 R(A) + 6 ∑ n l` for `A = ∏ l, M_{n l}(F)`. -/
theorem blaeser_pi_matrix (F : Type*) [Field F] {t : ℕ} (n : Fin t → ℕ) :
    5 * ∑ l, n l ^ 2 ≤
      2 * algebraRank F ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F) + 6 * ∑ l, n l := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h1 : ∃ l, n l = 1
    · obtain ⟨l, hl⟩ := h1
      have : NeZero (n l) := ⟨by omega⟩
      let e := algEquivPiSplit (F := F) (fun i => Matrix (Fin (n i)) (Fin (n i)) F) l
      rw [← algebraRank_congr e.toLinearEquiv (map_mul e), Fin.sum_univ_succAbove _ l,
        Fin.sum_univ_succAbove _ l]
      have ha := algebraRank_prod_simple_add_le F
        ((j : Fin t) → Matrix (Fin (n (l.succAbove j))) (Fin (n (l.succAbove j))) F)
        (A := Matrix (Fin (n l)) (Fin (n l)) F)
      have hb := ih (fun j => n (l.succAbove j))
      have hd : finrank F (Matrix (Fin (n l)) (Fin (n l)) F) = 1 := by
        simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, hl]
      have h2 : n l ^ 2 = 1 := by rw [hl]; rfl
      rw [hd] at ha
      omega
    · exact blaeser_pi_matrix_of_ne_one n F (not_exists.mp h1)

/-- Bläser's bound for an algebra isomorphic to a product of matrix algebras:
`5 dim A ≤ 2 R(A) + 6 ∑ n l`, that is `R(A) ≥ (5/2) dim A - 3 ∑ n l`. -/
theorem blaeser_of_algEquiv (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] {t : ℕ} (n : Fin t → ℕ)
    (e : A ≃ₐ[F] ((l : Fin t) → Matrix (Fin (n l)) (Fin (n l)) F)) :
    5 * finrank F A ≤ 2 * algebraRank F A + 6 * ∑ l, n l := by
  rw [e.toLinearEquiv.finrank_eq, finrank_pi_matrix, ← algebraRank_congr e.toLinearEquiv (map_mul e)]
  exact blaeser_pi_matrix F n

/-- Bläser's bound for `p` independent products of `q × q` matrices:
`5 p q² ≤ 2 R + 6 p q`. -/
theorem blaeser_tensorRank_simMatMul (F : Type*) [Field F] (p q : ℕ) :
    5 * (p * q ^ 2) ≤ 2 * tensorRank (Tensor.simMatMul F p q) + 6 * (p * q) := by
  have h := blaeser_pi_matrix F (fun _ : Fin p => q)
  rw [← algebraRank_pi_matrix_eq]
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h

end OpenTanuki
