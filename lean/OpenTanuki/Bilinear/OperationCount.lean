import OpenTanuki.Bilinear.Coordinates

/-! A lower bound on the total number of operations of a straight-line program by counting
variables. The support of a wire is the set of inputs from which it is computed: an input
supports itself, a constant has empty support, and every other instruction joins the supports of
the wires it reads. The polynomial on a wire involves only variables of its support. Replacing a
computed wire of a set `W` by the wires it reads keeps the union of the supports, adds at most
one wire, and removes one instruction that costs one, unless the instruction is a constant, which
reads nothing. Repeating until only inputs remain shows that the supports of `W` together contain
at most `|W|` plus the cost of the program inputs.

Consequently, if the `d` outputs of a family together involve `v` variables, every program for
them performs at least `v - d` operations. For the coordinate polynomials of a tensor `T`, the
first-block variable `i` occurs when some `T i j o` is nonzero, and likewise for the second
block. For matrix multiplication `⟨m, n, p⟩` with `m, p ≥ 1` every entry of both factors occurs,
which gives at least `mn + np - mp` operations. -/

namespace OpenTanuki

open Finset MvPolynomial

namespace StraightLine

variable {F : Type*} [CommRing F] {n m d : ℕ}

/-- The wires that an instruction reads. -/
def Instr.args : Instr F m → Finset (Fin m)
  | .const _ => ∅
  | .add i j => {i, j}
  | .sub i j => {i, j}
  | .smul _ i => {i}
  | .mul i j => {i, j}

omit [CommRing F] in
/-- An instruction that reads two wires costs one operation, and a constant reads none. -/
theorem Instr.card_args_le (ins : Instr F m) : ins.args.card ≤ 1 + ins.cost Costs.total := by
  cases ins <;> simp only [Instr.args, Instr.cost, Costs.total, card_empty, card_singleton] <;>
    first | omega | exact (card_insert_le _ _).trans (by simp)

/-- The inputs from which each wire is computed. -/
def Program.support : {m : ℕ} → Program F n m → Fin m → Finset (Fin n)
  | _, .input => fun i => {i}
  | _, .step prev ins =>
    Fin.snoc (α := fun _ => Finset (Fin n)) prev.support (ins.args.biUnion prev.support)

private theorem vars_X_subset (i : Fin n) : (X i : MvPolynomial (Fin n) F).vars ⊆ {i} := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have h0 : (X i : MvPolynomial (Fin n) F) = 0 := Subsingleton.elim _ _
    rw [h0, vars_0]
    exact empty_subset _
  · rw [vars_X]

/-- The polynomial on a wire involves only variables of its support. -/
theorem Program.vars_run_subset : ∀ {m : ℕ} (P : Program F n m) (w : Fin m),
    (P.run (X : Fin n → MvPolynomial (Fin n) F) w).vars ⊆ P.support w
  | _, .input, w => vars_X_subset w
  | _, .step prev ins, w => by
    have ih (v : _) : (prev.run (X : Fin n → MvPolynomial (Fin n) F) v).vars ⊆ prev.support v :=
      Program.vars_run_subset prev v
    induction w using Fin.lastCases with
    | last =>
      simp only [Program.run, Program.support, Fin.snoc_last]
      cases ins with
      | const c =>
        simp only [Instr.eval, MvPolynomial.algebraMap_eq, vars_C]
        exact empty_subset _
      | add i j =>
        refine (vars_add_subset _ _).trans ?_
        simp only [Instr.args, biUnion_insert, singleton_biUnion]
        exact union_subset_union (ih i) (ih j)
      | sub i j =>
        refine (vars_sub_subset _).trans ?_
        simp only [Instr.args, biUnion_insert, singleton_biUnion]
        exact union_subset_union (ih i) (ih j)
      | smul c i =>
        simp only [Instr.eval, Instr.args, singleton_biUnion, smul_eq_C_mul]
        refine (vars_mul _ _).trans ?_
        rw [vars_C, empty_union]
        exact ih i
      | mul i j =>
        refine (vars_mul _ _).trans ?_
        simp only [Instr.args, biUnion_insert, singleton_biUnion]
        exact union_subset_union (ih i) (ih j)
    | cast v =>
      simp only [Program.run, Program.support, Fin.snoc_castSucc]
      exact ih v

omit [CommRing F] in
/-- The supports of a set `W` of wires together contain at most `|W|` plus the cost of the
program inputs. -/
theorem Program.card_biUnion_support_le : ∀ {m : ℕ} (P : Program F n m) (W : Finset (Fin m)),
    (W.biUnion P.support).card ≤ W.card + P.cost Costs.total
  | _, .input, W => by
    simp only [Program.support, Program.cost, Nat.add_zero]
    exact (card_biUnion_le).trans (by simp)
  | _, .step (m := m) prev ins, W => by
    classical
    let W₀ : Finset (Fin m) := univ.filter fun v => v.castSucc ∈ W
    let A : Finset (Fin m) := if Fin.last m ∈ W then ins.args else ∅
    have hsub : W.biUnion (prev.step ins).support ⊆ (W₀ ∪ A).biUnion prev.support := by
      intro x hx
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx
      induction w using Fin.lastCases with
      | last =>
        simp only [Program.support, Fin.snoc_last] at hxw
        obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hxw
        exact mem_biUnion.mpr ⟨v, mem_union_right _ (by simp only [A, hw, ↓reduceIte]; exact hv), hxv⟩
      | cast v =>
        simp only [Program.support, Fin.snoc_castSucc] at hxw
        exact mem_biUnion.mpr ⟨v, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hw⟩), hxw⟩
    have hW : W₀.card + (if Fin.last m ∈ W then 1 else 0) ≤ W.card := by
      have hmap : W₀.map Fin.castSuccEmb ⊆ W := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
        exact (mem_filter.mp hv).2
      have hlast : Fin.last m ∉ W₀.map Fin.castSuccEmb := by
        intro h
        obtain ⟨v, -, hv⟩ := mem_map.mp h
        exact Fin.castSucc_ne_last v hv
      split_ifs with h
      · have := card_le_card (insert_subset h hmap)
        rwa [card_insert_of_notMem hlast, card_map] at this
      · simpa only [card_map, Nat.add_zero] using card_le_card hmap
    have hA : A.card ≤ (if Fin.last m ∈ W then 1 else 0) + ins.cost Costs.total := by
      simp only [A]
      split_ifs
      · exact ins.card_args_le
      · simp
    have ih := Program.card_biUnion_support_le prev (W₀ ∪ A)
    have hu := card_union_le W₀ A
    have hc := card_le_card hsub
    simp only [Program.cost]
    omega

/-- Counting variables with a set `S` of outputs whose variables cover those of all outputs, for
example the nonzero outputs or one output of each value: the outputs together involve at most
`|S|` plus the total number of operations variables. -/
theorem card_vars_le_card_add_totalComplexity (f : Fin d → MvPolynomial (Fin n) F)
    (hne : ∃ c, ComputableWithin Costs.total f c) (S : Finset (Fin d))
    (hS : (univ.biUnion fun o => (f o).vars) ⊆ S.biUnion fun o => (f o).vars) :
    (univ.biUnion fun o => (f o).vars).card ≤ S.card + totalComplexity f := by
  classical
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne : ComputableWithin Costs.total f
    (totalComplexity f))
  have hsub : (S.biUnion fun o => (f o).vars) ⊆ (S.image outs).biUnion P.support := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := mem_biUnion.mp hx
    rw [← hP o] at hxo
    exact mem_biUnion.mpr ⟨outs o, mem_image_of_mem _ ho, P.vars_run_subset _ hxo⟩
  have h := P.card_biUnion_support_le (S.image outs)
  have hi : (S.image outs).card ≤ S.card := card_image_le
  have hc := card_le_card (hS.trans hsub)
  change P.cost Costs.total ≤ totalComplexity f at hcost
  omega

/-- Counting variables: the outputs of a family together involve at most `d` plus the total
number of operations variables. -/
theorem card_vars_le_add_totalComplexity (f : Fin d → MvPolynomial (Fin n) F)
    (hne : ∃ c, ComputableWithin Costs.total f c) :
    (univ.biUnion fun o => (f o).vars).card ≤ d + totalComplexity f := by
  simpa only [card_univ, Fintype.card_fin] using
    card_vars_le_card_add_totalComplexity f hne univ subset_rfl

/-- Counting variables over the nonzero outputs: the outputs together involve at most the number
of nonzero outputs plus the total number of operations variables. -/
theorem card_vars_le_card_ne_zero_add_totalComplexity [DecidableEq (MvPolynomial (Fin n) F)]
    (f : Fin d → MvPolynomial (Fin n) F) (hne : ∃ c, ComputableWithin Costs.total f c) :
    (univ.biUnion fun o => (f o).vars).card ≤
      (univ.filter fun o => f o ≠ 0).card + totalComplexity f := by
  refine card_vars_le_card_add_totalComplexity f hne _ fun x hx => ?_
  obtain ⟨o, -, hxo⟩ := mem_biUnion.mp hx
  have ho : f o ≠ 0 := by
    rintro h
    rw [h, vars_0] at hxo
    exact absurd hxo (notMem_empty x)
  exact mem_biUnion.mpr ⟨o, mem_filter.mpr ⟨mem_univ _, ho⟩, hxo⟩

end StraightLine

open StraightLine

/-! ### Coordinate polynomials of tensors -/

namespace Tensor

variable {R : Type*} [CommRing R] {m n k : ℕ}

private theorem castAdd_ne_natAdd' (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

private theorem smul_X_mul_X {σ : Type*} (c : R) (a b : σ) :
    (c • X a) * X b = (monomial (Finsupp.single a 1 + Finsupp.single b 1) c : MvPolynomial σ R) := by
  rw [smul_eq_C_mul, X, X, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

private theorem pair_eq {i i' : Fin m} {j j' : Fin n}
    (h : Finsupp.single (Fin.castAdd n i') 1 + Finsupp.single (Fin.natAdd m j') 1 =
      Finsupp.single (Fin.castAdd n i) (1 : ℕ) + Finsupp.single (Fin.natAdd m j) 1) :
    i' = i ∧ j' = j := by
  classical
  have h1 := congrArg (fun e : Fin (m + n) →₀ ℕ => e (Fin.castAdd n i')) h
  have h2 := congrArg (fun e : Fin (m + n) →₀ ℕ => e (Fin.natAdd m j')) h
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.castAdd_inj, Fin.natAdd_inj] at h1 h2
  simp only [castAdd_ne_natAdd', (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, add_zero, zero_add]
    at h1 h2
  constructor
  · by_contra hne
    simp [Ne.symm hne] at h1
  · by_contra hne
    simp [Ne.symm hne] at h2

/-- The coefficient of `x_i y_j` in the output `o` of a tensor is `T i j o`. -/
theorem coeff_bilinearPolynomial (T : Tensor m n k R) (i : Fin m) (j : Fin n) (o : Fin k) :
    (T.bilinearPolynomial o).coeff
      (Finsupp.single (Fin.castAdd n i) 1 + Finsupp.single (Fin.natAdd m j) 1) = T i j o := by
  classical
  rw [bilinearPolynomial_eq_sum]
  simp only [coeff_sum, smul_X_mul_X, coeff_monomial]
  rw [sum_eq_single i, sum_eq_single j]
  · simp only [↓reduceIte]
  · intro j' _ hj'
    exact ite_eq_right_iff.mpr fun he => absurd (pair_eq he).2 hj'
  · intro h; exact absurd (mem_univ _) h
  · intro i' _ hi'
    exact sum_eq_zero fun j' _ => ite_eq_right_iff.mpr fun he => absurd (pair_eq he).1 hi'
  · intro h; exact absurd (mem_univ _) h

/-- A first-block variable occurs in an output when one of its coefficients there is nonzero. -/
theorem castAdd_mem_vars_bilinearPolynomial (T : Tensor m n k R) {i : Fin m} {j : Fin n}
    {o : Fin k} (h : T i j o ≠ 0) : Fin.castAdd n i ∈ (T.bilinearPolynomial o).vars := by
  classical
  rw [mem_vars_iff_mem_support]
  refine ⟨_, mem_support_iff.mpr (by rwa [coeff_bilinearPolynomial]), ?_⟩
  simp [Finsupp.mem_support_iff, (castAdd_ne_natAdd' _ _).symm]

/-- A second-block variable occurs in an output when one of its coefficients there is nonzero. -/
theorem natAdd_mem_vars_bilinearPolynomial (T : Tensor m n k R) {i : Fin m} {j : Fin n}
    {o : Fin k} (h : T i j o ≠ 0) : Fin.natAdd m j ∈ (T.bilinearPolynomial o).vars := by
  classical
  rw [mem_vars_iff_mem_support]
  refine ⟨_, mem_support_iff.mpr (by rwa [coeff_bilinearPolynomial]), ?_⟩
  simp [Finsupp.mem_support_iff, castAdd_ne_natAdd']

/-- Counting variables for a tensor: if `a` first-block and `b` second-block variables each have a
nonzero coefficient in some output, and `c` outputs have a nonzero coefficient, every program for
the outputs performs at least `a + b - c` operations. -/
theorem card_add_card_le_card_add_totalComplexity (T : Tensor m n k R) [DecidableEq R] :
    (univ.filter fun i => ∃ j o, T i j o ≠ 0).card +
        (univ.filter fun j => ∃ i o, T i j o ≠ 0).card ≤
      (univ.filter fun o => ∃ i j, T i j o ≠ 0).card + totalComplexity T.bilinearPolynomial := by
  classical
  have hS : (univ.biUnion fun o => (T.bilinearPolynomial o).vars) ⊆
      (univ.filter fun o => ∃ i j, T i j o ≠ 0).biUnion fun o => (T.bilinearPolynomial o).vars := by
    intro x hx
    obtain ⟨o, -, hxo⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨o, mem_filter.mpr ⟨mem_univ _, ?_⟩, hxo⟩
    by_contra! hz
    have h0 : T.bilinearPolynomial o = 0 := by
      rw [bilinearPolynomial_eq_sum]
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [hz i j, zero_smul, zero_mul]
    rw [h0, vars_0] at hxo
    exact notMem_empty x hxo
  refine le_trans ?_ (card_vars_le_card_add_totalComplexity _
    (T.exists_computableWithin_bilinearPolynomial _) _ hS)
  have hdisj : Disjoint ((univ.filter fun i => ∃ j o, T i j o ≠ 0).map (Fin.castAddEmb n))
      ((univ.filter fun j => ∃ i o, T i j o ≠ 0).map (Fin.natAddEmb m)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    obtain ⟨j, -, hj⟩ := mem_map.mp hx'
    exact castAdd_ne_natAdd' i j hj.symm
  have hcard := card_union_of_disjoint hdisj
  rw [card_map, card_map] at hcard
  rw [← hcard]
  refine card_le_card fun x hx => ?_
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, o, h⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨o, mem_univ _, T.castAdd_mem_vars_bilinearPolynomial h⟩
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    obtain ⟨i, o, h⟩ := (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨o, mem_univ _, T.natAdd_mem_vars_bilinearPolynomial h⟩

/-- Counting variables for a tensor: if `a` first-block and `b` second-block variables each have a
nonzero coefficient in some output, every program for the `k` outputs performs at least
`a + b - k` operations. -/
theorem card_add_card_le_add_totalComplexity (T : Tensor m n k R) [DecidableEq R] :
    (univ.filter fun i => ∃ j o, T i j o ≠ 0).card +
        (univ.filter fun j => ∃ i o, T i j o ≠ 0).card ≤
      k + totalComplexity T.bilinearPolynomial := by
  have h := T.card_add_card_le_card_add_totalComplexity
  have hk : (univ.filter fun o => ∃ i j, T i j o ≠ 0).card ≤ k :=
    (card_filter_le _ _).trans (by simp)
  omega

/-- Counting variables when every variable occurs: if each first-block and each second-block
index has a nonzero coefficient in some output, every program performs at least `m + n - k`
operations. -/
theorem add_le_totalComplexity_of_forall (T : Tensor m n k R) (h₁ : ∀ i, ∃ j o, T i j o ≠ 0)
    (h₂ : ∀ j, ∃ i o, T i j o ≠ 0) : m + n ≤ k + totalComplexity T.bilinearPolynomial := by
  classical
  have h := card_add_card_le_add_totalComplexity T
  rw [filter_true_of_mem fun i _ => h₁ i, filter_true_of_mem fun j _ => h₂ j, card_univ,
    card_univ, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Every program for `⟨m, n, p⟩` with `m, p ≥ 1` over a nontrivial ring performs at least
`mn + np - mp` operations: it reads every entry of both factors. -/
theorem add_le_totalComplexity_matMul [Nontrivial R] (m n p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    m * n + n * p ≤ m * p + totalComplexity (matMul m n p : Tensor _ _ _ R).bilinearPolynomial := by
  refine add_le_totalComplexity_of_forall _ (fun x => ?_) (fun y => ?_)
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
    refine ⟨finProdFinEquiv (b, ⟨0, hp⟩), finProdFinEquiv (a, ⟨0, hp⟩), ?_⟩
    simp [matMul_apply]
  · obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
    refine ⟨finProdFinEquiv (⟨0, hm⟩, b), finProdFinEquiv (⟨0, hm⟩, c), ?_⟩
    simp [matMul_apply]

end Tensor

/-! ### Coordinate polynomials of bilinear maps -/

/-- Counting variables in the standard bases: if `a` coordinates of the first argument and `b`
of the second each have a nonzero coefficient `f (eᵢ) (eⱼ) o`, every program for the `c` output
coordinates performs at least `a + b - c` operations. -/
theorem card_add_card_le_add_totalComplexity_coordinatePolynomials {R : Type*} [CommRing R]
    [DecidableEq R] {a b c : ℕ} (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R)) :
    (univ.filter fun i => ∃ j o, f (Pi.single i 1) (Pi.single j 1) o ≠ 0).card +
        (univ.filter fun j => ∃ i o, f (Pi.single i 1) (Pi.single j 1) o ≠ 0).card ≤
      c + totalComplexity (coordinatePolynomials f) := by
  have h := Tensor.card_add_card_le_add_totalComplexity
    (bilinearTensor (Pi.basisFun R (Fin a)) (Pi.basisFun R (Fin b)) (Pi.basisFun R (Fin c)) f)
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr] at h
  exact h

/-- Counting variables in the standard bases when every coordinate of both arguments occurs:
every program performs at least `a + b - c` operations. -/
theorem add_le_totalComplexity_coordinatePolynomials {R : Type*} [CommRing R] {a b c : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] (Fin c → R))
    (h₁ : ∀ i, ∃ j o, f (Pi.single i 1) (Pi.single j 1) o ≠ 0)
    (h₂ : ∀ j, ∃ i o, f (Pi.single i 1) (Pi.single j 1) o ≠ 0) :
    a + b ≤ c + totalComplexity (coordinatePolynomials f) := by
  refine Tensor.add_le_totalComplexity_of_forall _ (fun i => ?_) (fun j => ?_)
  · obtain ⟨j, o, h⟩ := h₁ i
    exact ⟨j, o, by simpa only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr] using h⟩
  · obtain ⟨i, o, h⟩ := h₂ j
    exact ⟨i, o, by simpa only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr] using h⟩

end OpenTanuki
