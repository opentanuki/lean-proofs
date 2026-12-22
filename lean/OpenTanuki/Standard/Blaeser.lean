import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Standard.Strassen
import OpenTanuki.Tensor.Koszul
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Localization.FractionRing

/-! Bläser's lower bound for square matrix multiplication. The degree of the determinant
selects a small restriction with an invertible commutator, whose Koszul flattening has full rank. -/

namespace OpenTanuki

open Finset Matrix Module

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem exists_sparse_evaluation [Infinite F] {p : MvPolynomial ι F} (hp : p ≠ 0) :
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

private theorem exists_sparse_matrix_unit [Infinite F] {n : ℕ}
    (L : (ι → F) →ₗ[F] Matrix (Fin n) (Fin n) F) (h : ∃ a, IsUnit (L a)) :
    ∃ (s : Finset ι) (a : ι → F), s.card ≤ n ∧ (∀ i ∉ s, a i = 0) ∧ IsUnit (L a) := by
  classical
  let E := Pi.basisFun F ι
  let P : Matrix (Fin n) (Fin n) (MvPolynomial ι F) := fun i j =>
    ∑ t, MvPolynomial.C (L (E t) i j) * MvPolynomial.X t
  have hdeg (i j : Fin n) : (P i j).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro t _
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (L (E t) i j)) (MvPolynomial.X t)
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using h
  have hdet : P.det.totalDegree ≤ n := by
    rw [Matrix.det_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    calc
      _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => hdeg (σ i) i
      _ = n := by simp
  have heval (a : ι → F) : MvPolynomial.eval a P.det = (L a).det := by
    have hm : (MvPolynomial.eval a).mapMatrix P = L a := by
      ext i j
      change MvPolynomial.eval a (P i j) = L a i j
      conv_rhs => rw [← E.sum_repr a]
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Pi.basisFun_repr]
      exact sum_congr rfl fun t _ => mul_comm _ _
    rw [RingHom.map_det, hm]
  obtain ⟨a, ha⟩ := h
  have hne : P.det ≠ 0 := by
    intro hz
    have hn := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ha))
    rw [← heval, hz, map_zero] at hn
    exact hn rfl
  obtain ⟨s, b, hs, hb, hb'⟩ := exists_sparse_evaluation hne
  rw [heval] at hb'
  exact ⟨s, b, hs.trans hdet, hb, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb')⟩

private theorem exists_unit_commutator [Infinite F] (n : ℕ) :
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

private noncomputable def threeSliceTensor (b : Basis (Fin d) F A) (z x y : A) : Tensor 3 d d F :=
  fun i j o => b.repr ((![z, x, y] : Fin 3 → A) i * b j) o

private theorem threeSliceTensor_bound (b : Basis (Fin d) F A) (z : Aˣ) (x y : A)
    (hxy : IsUnit (((↑z⁻¹ : A) * x) * ((↑z⁻¹ : A) * y) -
      ((↑z⁻¹ : A) * y) * ((↑z⁻¹ : A) * x))) :
    3 * d ≤ 2 * tensorRank (threeSliceTensor b (z : A) x y) := by
  classical
  let k : Fin 3 → A := ![(z : A), x, y]
  let T := threeSliceTensor b (z : A) x y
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

private theorem blaeser_square_of_infinite [Infinite F] (n : ℕ) :
    5 * (n + 2) ^ 2 ≤ 2 * tensorRank (Tensor.matMul (n + 2) (n + 2) (n + 2) : Tensor _ _ _ F) +
      6 * (n + 2) := by
  classical
  let N := n + 2
  let A := Matrix (Fin N) (Fin N) F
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
  obtain ⟨sz, az, hsz, haz, hunit⟩ := exists_sparse_matrix_unit e.symm.toLinearMap
    ⟨e (1 : A), by change IsUnit (e.symm (e (1 : A))); rw [e.symm_apply_apply]; exact isUnit_one⟩
  obtain ⟨z, hz⟩ := hunit
  let L : (s → F) →ₗ[F] A := (LinearMap.mul F A (↑z⁻¹ : A)).comp e.symm.toLinearMap
  have hL : Function.Surjective L := by
    intro m
    refine ⟨e ((z : A) * m), ?_⟩
    change (↑z⁻¹ : A) * e.symm (e ((z : A) * m)) = m
    rw [e.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨a₀, b₀, h₀⟩ := exists_unit_commutator (F := F) n
  let V := ((LinearMap.mul F A a₀) - (LinearMap.mul F A).flip a₀).comp L
  have hV : ∃ a, IsUnit (V a) := by
    obtain ⟨q, hq⟩ := hL b₀
    exact ⟨q, by change IsUnit (a₀ * L q - L q * a₀); rwa [hq]⟩
  obtain ⟨sy, ay, hsy, hay, hy⟩ := exists_sparse_matrix_unit V hV
  let b := L ay
  let U := ((LinearMap.mul F A).flip b - LinearMap.mul F A b).comp L
  have hU : ∃ a, IsUnit (U a) := by
    obtain ⟨q, hq⟩ := hL a₀
    exact ⟨q, by change IsUnit (L q * b - b * L q); rwa [hq]⟩
  obtain ⟨sx, ax, hsx, hax, hx⟩ := exists_sparse_matrix_unit U hU
  let w := (sz ∪ sx ∪ sy)ᶜ
  let killed := w.map (Function.Embedding.subtype (· ∈ s))
  let rest := killedᶜ
  have hsize : finrank F A - 3 * N ≤ killed.card := by
    have h1 := Finset.card_union_le sz sx
    have h2 := Finset.card_union_le (sz ∪ sx) sy
    change sz.card ≤ N at hsz
    change sx.card ≤ N at hsx
    change sy.card ≤ N at hsy
    simp only [killed, w, card_map, card_compl, Fintype.card_coe, hs]
    omega
  let K : Fin 3 → A := ![e.symm az, e.symm ax, e.symm ay]
  let E := Pi.basisFun F (Fin 3)
  let B := Module.finBasis F A
  let T := threeSliceTensor B (e.symm az) (e.symm ax) (e.symm ay)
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
    have hu := threeSliceTensor_bound B z (e.symm ax) (e.symm ay) hx
    rw [hz] at hu
    exact hu
  have hcard : rest.card + killed.card = r := by
    simp only [rest, card_compl_add_card, Fintype.card_fin]
  have hdim : finrank F A = N ^ 2 := by
    simp only [A, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, pow_two]
  rw [← algebraRank_matrix_eq F (n + 2)]
  change 5 * N ^ 2 ≤ 2 * r + 6 * N
  omega

/-- Bläser's square matrix-multiplication bound over any field, with the half-integer
bound stated after multiplication by two. -/
theorem tensorRank_matMul_blaeser_square (F : Type*) [Field F] (n : ℕ) :
    5 * n ^ 2 ≤ 2 * tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) + 6 * n := by
  by_cases h : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let K := FractionRing (Polynomial F)
    have : Infinite K := Infinite.of_injective (algebraMap (Polynomial F) K)
      (IsFractionRing.injective (Polynomial F) K)
    let f : F →+* K := (algebraMap (Polynomial F) K).comp Polynomial.C
    obtain ⟨d⟩ := hasDecomposition_tensorRank (Tensor.matMul (k + 2) (k + 2) (k + 2) : Tensor _ _ _ F)
    have hrank : tensorRank (Tensor.matMul (k + 2) (k + 2) (k + 2) : Tensor _ _ _ K) ≤
        tensorRank (Tensor.matMul (k + 2) (k + 2) (k + 2) : Tensor _ _ _ F) := by
      simpa only [Tensor.matMul_map] using tensorRank_le (d.map f)
    exact (blaeser_square_of_infinite (F := K) k).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrank) _)
  · interval_cases n <;> omega

end OpenTanuki
