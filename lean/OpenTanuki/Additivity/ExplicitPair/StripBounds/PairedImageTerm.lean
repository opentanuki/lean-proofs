import OpenTanuki.Additivity.ExplicitPair.StripBounds.PairedDifference
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageRecurrence

/-!
# Strip bounds: the two-block bound of the recurrence of restored images

Fix a side `s` and maps `L_i` over the algebraic closure `F` of `ℚ(z)`, of ranks `p_i` and coranks
`f_i = n_i - p_i`, where `n = (12, 12, 13)`. Write `x_{ih}` for the generic core factors of side
`s` and `y_{ih}` for those of the opposite side. In the recurrence of restored images of
`StripBounds/ImageRecurrence.lean`, the step for two modes `j ≠ k` at `a` and `b` restored image
directions gains the dimension of a space of `(f_j + a) × (f_k + b)` matrices. Its corner of size
`f_j × f_k` sees the pair span of the quotiented factors `Φ_j x_{jh}` and `Φ_k x_{kh}`, and the
kernel of the corner contains the shifted sums. The two off-diagonal blocks of the shifted sums form
the pairs `((P_j y_{jh}) (Φ_k x_{kh})ᵀ, (P_k y_{kh}) (Φ_j x_{jh})ᵀ)`, where `P_i` are the first
rows of `G_i L_i`. Their four factors are projections of distinct generic core factors.

So the ordinary test of the corner plus the two-block test `pairedDifference` is at most the gain
(`pairedDifferenceTerm_le_finrank`, by `pairedDifference_le_blockPairRank`). This sum is the second
pair bound of `imagePair` (`pairedImageTerm`, `pairedImageTerm_le_imagePair`). In the form of the
pair bounds of the recurrence it is `pairedImageTerm_le_finrank`, so it can serve next to the split
bounds of `StripBounds/SplitImageCheck.lean` as a pair bound of the recurrence.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## The two-block bound of the recurrence of restored images -/

/-- The two-block bound of the recurrence of restored images of profile `p` for the modes `i, j`
with `a` and `b` restored image directions: the ordinary test with output widths `f_i` and `f_j`
and budget `f_i (n_i - f_i) + f_j (n_j - f_j)`, plus the two-block test `pairedDifference` with
raw widths `(n_i, n_j)` and `(n_j, n_i)` and output widths `(a, f_j)` and `(b, f_i)`. -/
def pairedImageTerm (p : Profile) (i j a b : ℕ) : ℕ :=
  ordinary q (width i) (width j) (corank p i) (corank p j)
      (corank p i * (width i - corank p i) + corank p j * (width j - corank p j)) +
    pairedDifference (width i) (width j) (width j) (width i) a (corank p j) b (corank p i)

/-- The two-block bound is one of the pair bounds of the recurrence of restored images. -/
theorem pairedImageTerm_le_imagePair (p : Profile) (i j a b : ℕ) :
    pairedImageTerm p i j a b ≤ imagePair p i j a b := by
  unfold imagePair pairedImageTerm
  refine le_maxList_of_mem ?_
  split_ifs <;> simp

/-- The coordinates of four distinct generic core factors, stacked in pairs. For distinct modes
`j ≠ k`, the vectors `(y_{jh}, y_{kh})` and `(x_{kh}, x_{jh})`, where `x` are the core factors of
side `s` and `y` those of the opposite side, have coordinates that are algebraically independent
over `ℚ`. -/
theorem algebraicIndependent_stackedFactors (s : Fin 2) {j k : Fin 3} (hjk : j ≠ k) :
    AlgebraicIndependent ℚ fun e : Fin ProfileCheck.q ×
        (Fin (explicitShape.n j + explicitShape.n k) ⊕
          Fin (explicitShape.n k + explicitShape.n j)) =>
      Sum.elim (Fin.append (Explicit.genericParams.x (opp s) j e.1)
          (Explicit.genericParams.x (opp s) k e.1))
        (Fin.append (Explicit.genericParams.x s k e.1) (Explicit.genericParams.x s j e.1)) e.2 := by
  have hs : opp s ≠ s := by fin_cases s <;> decide
  let g : Fin ProfileCheck.q × ((Fin (explicitShape.n j) ⊕ Fin (explicitShape.n k)) ⊕
      (Fin (explicitShape.n k) ⊕ Fin (explicitShape.n j))) → explicitShape.CoreVar
    | (h, Sum.inl (Sum.inl d)) => ⟨opp s, j, h, d⟩
    | (h, Sum.inl (Sum.inr d)) => ⟨opp s, k, h, d⟩
    | (h, Sum.inr (Sum.inl d)) => ⟨s, k, h, d⟩
    | (h, Sum.inr (Sum.inr d)) => ⟨s, j, h, d⟩
  have hg : Function.Injective g := by
    rintro ⟨h, (d | d) | (d | d)⟩ ⟨h', (d' | d') | (d' | d')⟩ e <;>
      simp only [g, Sigma.mk.inj_iff, heq_eq_eq, true_and, hs, hs.symm, hjk, hjk.symm,
        false_and, and_false] at e <;>
      (have h1 : h = h' := congrArg Prod.fst e
       have h2 : d = d' := congrArg Prod.snd e
       subst h1 h2
       rfl)
  let F₄ : Fin ProfileCheck.q × ((Fin (explicitShape.n j) ⊕ Fin (explicitShape.n k)) ⊕
      (Fin (explicitShape.n k) ⊕ Fin (explicitShape.n j))) → Explicit.GenericField := fun e =>
    Sum.elim (Sum.elim (Explicit.genericParams.x (opp s) j e.1)
        (Explicit.genericParams.x (opp s) k e.1))
      (Sum.elim (Explicit.genericParams.x s k e.1) (Explicit.genericParams.x s j e.1)) e.2
  have h₄ : AlgebraicIndependent ℚ F₄ := by
    have := Explicit.algebraicIndependent_genericParams.comp g hg
    convert this using 1
    funext e
    rcases e with ⟨h, (d | d) | (d | d)⟩ <;> rfl
  let f : Fin ProfileCheck.q × (Fin (explicitShape.n j + explicitShape.n k) ⊕
      Fin (explicitShape.n k + explicitShape.n j)) → Fin ProfileCheck.q ×
        ((Fin (explicitShape.n j) ⊕ Fin (explicitShape.n k)) ⊕
          (Fin (explicitShape.n k) ⊕ Fin (explicitShape.n j))) :=
    fun e => (e.1, Sum.map finSumFinEquiv.symm finSumFinEquiv.symm e.2)
  have hf : Function.Injective f := by
    rintro ⟨h, i | i⟩ ⟨h', i' | i'⟩ e <;> simp [f] at e ⊢ <;> tauto
  have := h₄.comp f hf
  convert this using 1
  funext e
  rcases e with ⟨h, i | i⟩ <;> refine Fin.addCases (fun d => ?_) (fun d => ?_) i <;>
    simp [f, F₄]

/-- The first part of a stacked vector. -/
private theorem append_comp_castAdd {α : Type*} {k l : ℕ} (u : Fin k → α) (v : Fin l → α) :
    Fin.append u v ∘ Fin.castAdd l = u :=
  funext fun i => Fin.append_left u v i

/-- The second part of a stacked vector. -/
private theorem append_comp_natAdd {α : Type*} {k l : ℕ} (u : Fin k → α) (v : Fin l → α) :
    Fin.append u v ∘ Fin.natAdd k = v :=
  funext fun i => Fin.append_right u v i

/-- The two-block bound is at most the gain of a step of the recurrence of restored images. Let
`L_i` be maps over the algebraic closure `F` of `ℚ(z)` of ranks `p_i`, let `Φ_i` be `f_i × n_i`
matrices of full row rank with `Φ_i L_i = 0`, and let `G_i` be `n_i × n_i` matrices whose first
`p_i` rows times `L_i` have rank `p_i`. Let `j ≠ k` be two modes, `a ≤ p_j` and `b ≤ p_k`. Then the
ordinary test with output widths `f_j` and `f_k`, plus the two-block test `pairedDifference` with
raw widths `(n_j, n_k)` and `(n_k, n_j)` and output widths `(a, f_k)` and `(b, f_j)`, is at most the
dimension of the projection of the span of `Z_j A Z_kᵀ`, for the matrices `A` of `imageFamily` and
`Z_i` the rows of `Φ_i` followed by those of `G_i`, to the first `f_j + a` rows and the first
`f_k + b` columns.

The projection to the first `f_j` rows and `f_k` columns maps the span onto the pair span of the
`Φ_j x_{jh}` and `Φ_k x_{kh}`, where `x` are the core factors of side `s`, and its kernel contains
the shifted sums. The blocks of rows `f_j, …, f_j + a - 1` and of columns `f_k, …, f_k + b - 1` of
a shifted sum are the products `(P_j y_{jh}) (Φ_k x_{kh})ᵀ` and `(Φ_j x_{jh}) (P_k y_{kh})ᵀ`, where
`y` are the core factors of the opposite side and `P_i` are the first rows of `G_i L_i`. So the
kernel has dimension at least the block pair rank of the first block and the transpose of the
second, which is at least `pairedDifference` by `pairedDifference_le_blockPairRank`, since the
four raw factors are distinct generic core factors. -/
theorem pairedDifferenceTerm_le_finrank (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    {f : Fin 3 → ℕ} (Φ : (i : Fin 3) → Matrix (Fin (f i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (hΦ : ∀ i, f i ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0)
    (hG : ∀ i, (L i).rank ≤ (((G i).submatrix (Fin.castLE (L i).rank_le_height) id :
      Matrix (Fin (L i).rank) (Fin (explicitShape.n i)) Explicit.GenericField) * L i).rank)
    {j k : Fin 3} (hjk : j ≠ k) {a b : ℕ} (ha : a ≤ (L j).rank) (hb : b ≤ (L k).rank) :
    ordinary 53 (explicitShape.n j) (explicitShape.n k) (f j) (f k)
        (f j * (explicitShape.n j - f j) + f k * (explicitShape.n k - f k)) +
      pairedDifference (explicitShape.n j) (explicitShape.n k) (explicitShape.n k)
        (explicitShape.n j) a (f k) b (f j) ≤
      finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
        stackRows (Φ j) (G j) * imageFamily (Explicit.genericParams.x s)
          (Explicit.genericParams.x (opp s)) L j k t * (stackRows (Φ k) (G k))ᵀ)).map
        (boxProj (initial (f j + explicitShape.n j) (f j + a))
          (initial (f k + explicitShape.n k) (f k + b)))) := by
  classical
  set x := Explicit.genericParams.x s with hx
  set y := Explicit.genericParams.x (opp s) with hy
  set I := initial (f j + explicitShape.n j) (f j + a)
  set J := initial (f k + explicitShape.n k) (f k + b)
  set gen : Fin explicitShape.q ⊕ Fin explicitShape.q →
      Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
        Explicit.GenericField := fun t =>
    stackRows (Φ j) (G j) * imageFamily x y L j k t * (stackRows (Φ k) (G k))ᵀ
  set Sb := (Submodule.span Explicit.GenericField (Set.range gen)).map (boxProj I J)
  have ha' : a ≤ explicitShape.n j := ha.trans (L j).rank_le_height
  have hb' : b ≤ explicitShape.n k := hb.trans (L k).rank_le_height
  have hgen : ∀ t, boxProj I J (gen t) ∈ Sb := fun t =>
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
  have hkill : ∀ i (w : Fin (explicitShape.n i) → Explicit.GenericField),
      Φ i *ᵥ (L i *ᵥ w) = 0 := fun i w => by
    rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]
  -- Entries of the projected generators.
  have hcast : ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) Explicit.GenericField)
      (B : Matrix (Fin N) (Fin N) Explicit.GenericField) (w : Fin N → Explicit.GenericField)
      (r : Fin m), (stackRows A B *ᵥ w) (Fin.castAdd N r) = (A *ᵥ w) r := by
    intro m N A B w r
    rw [stackRows_mulVec, Fin.append_left]
  have hnat : ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) Explicit.GenericField)
      (B : Matrix (Fin N) (Fin N) Explicit.GenericField) (w : Fin N → Explicit.GenericField)
      (t : Fin N), (stackRows A B *ᵥ w) (Fin.natAdd m t) = (B *ᵥ w) t := by
    intro m N A B w t
    rw [stackRows_mulVec, Fin.append_right]
  have hI : ∀ r : Fin (f j), Fin.castAdd (explicitShape.n j) r ∈ I := fun r => by
    simp [I, initial]
    omega
  have hJ : ∀ c : Fin (f k), Fin.castAdd (explicitShape.n k) c ∈ J := fun c => by
    simp [J, initial]
    omega
  have hIa : ∀ t : Fin a, Fin.natAdd (f j) (Fin.castLE ha' t) ∈ I := fun t => by
    simp [I, initial]
  have hJb : ∀ t : Fin b, Fin.natAdd (f k) (Fin.castLE hb' t) ∈ J := fun t => by
    simp [J, initial]
  -- The three projections.
  let corner : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin (f j)) (Fin (f k)) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (Fin.castAdd _) (Fin.castAdd _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let blockA : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin a) (Fin (f k)) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (fun t => Fin.natAdd (f j) (Fin.castLE ha' t))
        (Fin.castAdd _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let blockB : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin (f j)) (Fin b) Explicit.GenericField :=
    { toFun := fun M => M.submatrix (Fin.castAdd _)
        (fun t => Fin.natAdd (f k) (Fin.castLE hb' t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set Pξ : Matrix (Fin a) (Fin (explicitShape.n j)) Explicit.GenericField :=
    (G j).submatrix (Fin.castLE ha') id * L j
  set Pη : Matrix (Fin b) (Fin (explicitShape.n k)) Explicit.GenericField :=
    (G k).submatrix (Fin.castLE hb') id * L k
  have hPξ : ∀ w t, (Pξ *ᵥ w) t = (G j *ᵥ (L j *ᵥ w)) (Fin.castLE ha' t) := by
    intro w t
    simp only [Pξ, ← Matrix.mulVec_mulVec]
    rfl
  have hPη : ∀ w t, (Pη *ᵥ w) t = (G k *ᵥ (L k *ᵥ w)) (Fin.castLE hb' t) := by
    intro w t
    simp only [Pη, ← Matrix.mulVec_mulVec]
    rfl
  have hc1 : ∀ h, corner (boxProj I J (gen (Sum.inl h))) =
      vecMulVec (Φ j *ᵥ x j h) (Φ k *ᵥ x k h) := by
    intro h
    show (boxProj I J (gen (Sum.inl h))).submatrix (Fin.castAdd _) (Fin.castAdd _) = _
    ext r c
    simp only [Matrix.submatrix_apply, boxProj_apply, hI r, hJ c, ite_true, gen, imageFamily,
      mul_vecMulVec_mul_transpose, vecMulVec_apply, hcast]
  have hc2 : ∀ h, corner (boxProj I J (gen (Sum.inr h))) = 0 := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (Fin.castAdd _) (Fin.castAdd _) = _
    ext r c
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hI r, hJ c, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hkill,
      Pi.zero_apply, zero_mul, mul_zero, add_zero, Matrix.zero_apply]
  have hA : ∀ h, blockA (boxProj I J (gen (Sum.inr h))) =
      vecMulVec (Pξ *ᵥ y j h) (Φ k *ᵥ x k h) := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (fun t => Fin.natAdd (f j) (Fin.castLE ha' t))
      (Fin.castAdd _) = _
    ext t c
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hIa t, hJ c, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hnat, hkill,
      Pi.zero_apply, mul_zero, add_zero, hPξ]
  have hB : ∀ h, blockB (boxProj I J (gen (Sum.inr h))) =
      vecMulVec (Φ j *ᵥ x j h) (Pη *ᵥ y k h) := by
    intro h
    show (boxProj I J (gen (Sum.inr h))).submatrix (Fin.castAdd _)
      (fun t => Fin.natAdd (f k) (Fin.castLE hb' t)) = _
    ext r t
    simp only [Matrix.submatrix_apply, boxProj_apply,
      hI r, hJb t, ite_true, gen, imageFamily, Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose, Matrix.add_apply, vecMulVec_apply, hcast, hnat, hkill,
      Pi.zero_apply, zero_mul, zero_add, hPη]
  -- The dimension count.
  set N := Submodule.span Explicit.GenericField
    (Set.range fun h : Fin explicitShape.q => boxProj I J (gen (Sum.inr h)))
  have hN : N ≤ Sb ⊓ LinearMap.ker corner := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨hgen _, hc2 h⟩
  have hsplit := finrank_map_add_finrank_inf_ker corner Sb
  have h1 : pairRank (fun h => Φ j *ᵥ x j h) (fun h => Φ k *ᵥ x k h) ≤
      finrank Explicit.GenericField (Sb.map corner) := by
    refine Submodule.finrank_mono ?_
    rw [pairSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨_, hgen (Sum.inl h), hc1 h⟩
  have h2 := Submodule.finrank_mono hN
  -- The two off-diagonal blocks as a pair of matrices.
  let T : Matrix (Fin (f j + explicitShape.n j)) (Fin (f k + explicitShape.n k))
      Explicit.GenericField →ₗ[Explicit.GenericField]
        Matrix (Fin a) (Fin (f k)) Explicit.GenericField ×
          Matrix (Fin b) (Fin (f j)) Explicit.GenericField :=
    blockA.prod ((Matrix.transposeLinearEquiv (Fin (f j)) (Fin b) Explicit.GenericField
      Explicit.GenericField).toLinearMap ∘ₗ blockB)
  have hT : ∀ h, T (boxProj I J (gen (Sum.inr h))) =
      (vecMulVec (Pξ *ᵥ y j h) (Φ k *ᵥ x k h), vecMulVec (Pη *ᵥ y k h) (Φ j *ᵥ x j h)) := by
    intro h
    refine Prod.ext (hA h) ?_
    change (blockB (boxProj I J (gen (Sum.inr h))))ᵀ = _
    rw [hB h]
    ext r t
    simp [vecMulVec_apply, mul_comm]
  have h34 : blockPairRank (fun h => Pξ *ᵥ y j h) (fun h => Φ k *ᵥ x k h)
      (fun h => Pη *ᵥ y k h) (fun h => Φ j *ᵥ x j h) ≤ finrank Explicit.GenericField N := by
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le T N)
    rw [blockPairSpan, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨h, rfl⟩, hT h⟩
  -- The ordinary bound and the two-block bound.
  have o1 := ordinary_le_pairRank_factors (s := s) (s' := s) (i := j) (j := k)
    (fun e => hjk (congrArg Prod.snd e)) (Φ j) (Φ k) (hΦ j) (hΦ k)
  rw [← hx] at o1
  have := finTrdeg_genericField
  have hpd := pairedDifference_le_blockPairRank (K := ℚ)
    (fun h => Fin.append (y j h) (y k h)) (fun h => Fin.append (x k h) (x j h))
    (by rw [hx, hy]; exact algebraicIndependent_stackedFactors s hjk) Pξ (Φ k) Pη (Φ j)
    (le_rank_submatrix_mul (G j) (L j) (L j).rank_le_height ha (hG j)) (hΦ k)
    (le_rank_submatrix_mul (G k) (L k) (L k).rank_le_height hb (hG k)) (hΦ j)
  simp only [append_comp_castAdd, append_comp_natAdd] at hpd
  calc _ ≤ pairRank (fun h => Φ j *ᵥ x j h) (fun h => Φ k *ᵥ x k h) +
        finrank Explicit.GenericField N := add_le_add o1 (hpd.trans h34)
    _ ≤ finrank Explicit.GenericField (Sb.map corner) +
        finrank Explicit.GenericField ↥(Sb ⊓ LinearMap.ker corner) := add_le_add h1 h2
    _ = _ := hsplit

/-- The two-block bound of the recurrence of restored images is at most the gain of a step. This
is `pairedDifferenceTerm_le_finrank` for the profile `p = (rank L_0, rank L_1, rank L_2)`, with
`f_i = n_i - p_i` rows of `Φ_i`, in the form of the pair bounds of `imagePair`. -/
theorem pairedImageTerm_le_finrank (s : Fin 2)
    (L : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (Φ : (i : Fin 3) → Matrix (Fin (explicitShape.n i - (L i).rank)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (G : (i : Fin 3) → Matrix (Fin (explicitShape.n i)) (Fin (explicitShape.n i))
      Explicit.GenericField)
    (hΦ : ∀ i, explicitShape.n i - (L i).rank ≤ (Φ i).rank) (hΦL : ∀ i, Φ i * L i = 0)
    (hG : ∀ i, (L i).rank ≤ (((G i).submatrix (Fin.castLE (L i).rank_le_height) id :
      Matrix (Fin (L i).rank) (Fin (explicitShape.n i)) Explicit.GenericField) * L i).rank)
    {j k : Fin 3} (hjk : j ≠ k) {a b : ℕ} (ha : a ≤ (L j).rank) (hb : b ≤ (L k).rank) :
    pairedImageTerm ((L 0).rank, (L 1).rank, (L 2).rank) j.val k.val a b ≤
      finrank Explicit.GenericField ((Submodule.span Explicit.GenericField (Set.range fun t =>
        stackRows (Φ j) (G j) * imageFamily (Explicit.genericParams.x s)
          (Explicit.genericParams.x (opp s)) L j k t * (stackRows (Φ k) (G k))ᵀ)).map
        (boxProj (initial (explicitShape.n j - (L j).rank + explicitShape.n j)
            (explicitShape.n j - (L j).rank + a))
          (initial (explicitShape.n k - (L k).rank + explicitShape.n k)
            (explicitShape.n k - (L k).rank + b)))) := by
  have hwidth : ∀ i : Fin 3, width i.val = explicitShape.n i := by
    intro i
    fin_cases i <;> rfl
  have hcorank : ∀ i : Fin 3, corank ((L 0).rank, (L 1).rank, (L 2).rank) i.val =
      explicitShape.n i - (L i).rank := by
    intro i
    fin_cases i <;> rfl
  have e1 : pairedImageTerm ((L 0).rank, (L 1).rank, (L 2).rank) j.val k.val a b =
      ordinary 53 (explicitShape.n j) (explicitShape.n k) (explicitShape.n j - (L j).rank)
          (explicitShape.n k - (L k).rank)
          ((explicitShape.n j - (L j).rank) *
              (explicitShape.n j - (explicitShape.n j - (L j).rank)) +
            (explicitShape.n k - (L k).rank) *
              (explicitShape.n k - (explicitShape.n k - (L k).rank))) +
        pairedDifference (explicitShape.n j) (explicitShape.n k) (explicitShape.n k)
          (explicitShape.n j) a (explicitShape.n k - (L k).rank) b
          (explicitShape.n j - (L j).rank) := by
    unfold pairedImageTerm
    rw [hwidth, hwidth, hcorank, hcorank]
    rfl
  rw [e1]
  exact pairedDifferenceTerm_le_finrank s L (f := fun i => explicitShape.n i - (L i).rank) Φ G hΦ
    hΦL hG hjk ha hb

end OpenTanuki.Additivity.ExplicitPair.StripBound
