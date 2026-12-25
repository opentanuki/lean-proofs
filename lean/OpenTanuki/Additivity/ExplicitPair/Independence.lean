import OpenTanuki.Additivity.ExplicitPair.SubstitutionForm

/-!
# The explicit pair: independence of the extra slices

Substitution in all three modes needs the extra slices of each mode to be linearly independent.
For attachment `i` these are the matrices `B_b = f_b ⊗ (-M_b)` and
`D_gc = (W_g Qᵀ e_c + ∑ b, V b g M b c f_b) ⊗ e_c`, placed by the coordinate change `Φ`.

The leakage argument proves their independence. Write `l_b` for the coefficient of `B_b` and
`(r_c)_g` for that of `D_gc` in a vanishing combination. Since `Φ` is injective it can be undone.
In the row of `f_b` and the column `c` the combination has the entry `M b c (V_b r_c - l_b)`. If
every entry of `M` is nonzero, then `V_b r_c = l_b` for all `b` and `c`. If moreover the columns
of `V` are independent, then all `r_c` are equal to one vector `r`. In the base rows the
combination is then `(∑ g, r_g W_g) Qᵀ`. When the rows of `Q` span and the `W_g` are independent,
this forces `r = 0`, and then every `l_b = 0`.

The mixed slices `W_g = ∑ h, (y h)_g xj h ⊗ xk h` are independent when the pure matrices
`xj h ⊗ xk h` are independent and the vectors `y h` span.

The hypotheses on `Φ` and `Q` hold over every field of characteristic zero for the integral
placement, because the Vandermonde determinants `∏_{j < n} j!` are then nonzero.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

section Leakage

variable {K : Type*} [Field K]

/-- A family of three-way arrays is linearly independent when the family with the last two
indices exchanged is. -/
theorem linearIndependent_swap_cycle {a b c : ℕ} {T : Tensor a b c K} (h : LinearIndependent K T) :
    LinearIndependent K T.swap.cycle := by
  let τ : (Fin c → Fin b → K) →ₗ[K] (Fin b → Fin c → K) :=
    { toFun := fun Z β γ => Z γ β
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp τ h

/-- The slice labelled `b` of the terms of an attachment is the matrix `B_b`. -/
theorem localTerms_castAdd {t p u dJ dK : ℕ} (F : Fin t → Vec dJ K) (lD : Fin p → Fin u → Vec dJ K)
    (rB : Fin t → Vec dK K) (rD : Fin u → Vec dK K) (b : Fin t) :
    localTerms (fun b => (labelB b : Vec (t + p * u) K)) (fun g c => labelD g c) F lD rB rD
      (Fin.castAdd (p * u) b) = fun β γ => F b β * rB b γ := by
  funext β γ
  simp [localTerms, Tensor.pure, labelB, labelD, Pi.single_apply]

/-- The slice labelled `(g, c)` of the terms of an attachment is the matrix `D_gc`. -/
theorem localTerms_natAdd {t p u dJ dK : ℕ} (F : Fin t → Vec dJ K) (lD : Fin p → Fin u → Vec dJ K)
    (rB : Fin t → Vec dK K) (rD : Fin u → Vec dK K) (g : Fin p) (c : Fin u) :
    localTerms (fun b => (labelB b : Vec (t + p * u) K)) (fun g c => labelD g c) F lD rB rD
      (Fin.natAdd t (finProdFinEquiv (g, c))) = fun β γ => lD g c β * rD c γ := by
  funext β γ
  simp [localTerms, Tensor.pure, labelB, labelD, Pi.single_apply, ite_and]


/-- A combination of the slices of the terms of an attachment, split into the matrices `B_b` and
`D_gc`. -/
theorem sum_localTerms {t p u dJ dK : ℕ} (F : Fin t → Vec dJ K) (lD : Fin p → Fin u → Vec dJ K)
    (rB : Fin t → Vec dK K) (rD : Fin u → Vec dK K) (coef : Fin (t + p * u) → K) :
    ∑ ν, coef ν • localTerms (fun b => (labelB b : Vec (t + p * u) K)) (fun g c => labelD g c) F lD
        rB rD ν =
      ∑ b, coef (Fin.castAdd (p * u) b) • (fun β γ => F b β * rB b γ) +
        ∑ g, ∑ c, coef (Fin.natAdd t (finProdFinEquiv (g, c))) • (fun β γ => lD g c β * rD c γ) := by
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => by rw [localTerms_castAdd]
  · rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    exact Finset.sum_congr rfl fun x _ => by rw [localTerms_natAdd]

/-- The leakage lemma. Let `base` place the base `K^{nj}` of the first matrix mode and let `F b`
be vectors of the first matrix mode such that `base w + ∑ b, a b F b = 0` only for `w = 0` and
`a = 0`. Let `φ` be an injective linear map from the local right space `K^u`, with `u > 0`. Let the
mixed slices `W_g` be linearly independent, let the rows of `Q` span (`Q` injective), let the
columns of the signature matrix `V` be independent (`V` injective) and let every entry of `M` be
nonzero. Then the attachment matrices `B_b = F b ⊗ φ(-M_b)` and
`D_gc = (base (W_g Qᵀ e_c) + ∑ b, V b g M b c F b) ⊗ φ(e_c)`, indexed by their labels, are linearly
independent. -/
theorem linearIndependent_localTerms {t p u n nj dJ dK : ℕ} (base : Vec nj K →ₗ[K] Vec dJ K)
    (F : Fin t → Vec dJ K)
    (hbase : ∀ (w : Vec nj K) (a : Fin t → K), base w + ∑ b, a b • F b = 0 → w = 0 ∧ a = 0)
    (φ : Vec u K →ₗ[K] Vec dK K) (hφ : Function.Injective φ)
    (W : Fin p → Matrix (Fin nj) (Fin n) K) (hW : LinearIndependent K W)
    (Q : Matrix (Fin u) (Fin n) K) (hQ : Function.Injective Q.mulVec)
    (V : Matrix (Fin t) (Fin p) K) (hV : Function.Injective V.mulVec)
    (M : Matrix (Fin t) (Fin u) K) (hM : ∀ b c, M b c ≠ 0) (hu : 0 < u) :
    LinearIndependent K (localTerms (fun b => (labelB b : Vec (t + p * u) K))
      (fun g c => labelD g c) F (leftD base W Q V M F) (fun b => φ (-M b))
      (fun c => φ (Pi.single c 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro coef hcoef
  rw [sum_localTerms] at hcoef
  set l : Fin t → K := fun b => coef (Fin.castAdd (p * u) b) with hl
  set r : Fin p → Fin u → K := fun g c => coef (Fin.natAdd t (finProdFinEquiv (g, c))) with hr
  set lD := leftD base W Q V M F with hlD
  -- undo `φ` in every row `β` of the first matrix mode
  have hrow : ∀ β, ∑ b, (l b * F b β) • (-M b) +
      ∑ g, ∑ c, (r g c * lD g c β) • (Pi.single c 1 : Vec u K) = 0 := by
    intro β
    apply hφ
    rw [map_zero]
    funext γ
    have e := congrFun (congrFun hcoef β) γ
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    rw [← e]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => by ring
  -- the column `c`, in the first matrix mode
  have hvec : ∀ c, ∑ g, r g c • lD g c - ∑ b, (l b * M b c) • F b = 0 := by
    intro c
    funext β
    have e := congrFun (hrow β) c
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Pi.zero_apply] at e
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e' : ∑ x, l x * F x β * -M x c = -∑ x, l x * M x c * F x β := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e'] at e
    linear_combination e
  -- expand the first factors of the matrices `D_gc`
  have hexp : ∀ c, ∑ g, r g c • lD g c - ∑ b, (l b * M b c) • F b =
      base (∑ g, r g c • (W g *ᵥ Q c)) +
        ∑ b, (M b c * ((V *ᵥ fun g => r g c) b - l b)) • F b := by
    intro c
    simp only [hlD, leftD, smul_add, Finset.sum_add_distrib, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm (s := univ) (t := univ), add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, ← sub_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · ring
  have hmatch : ∀ b c, (V *ᵥ fun g => r g c) b = l b := by
    intro b c
    have h := congrFun (hbase _ _ ((hexp c).symm.trans (hvec c))).2 b
    simp only [Pi.zero_apply, mul_eq_zero, hM b c, false_or] at h
    exact sub_eq_zero.mp h
  set c₀ : Fin u := ⟨0, hu⟩
  have hrc : ∀ g c, r g c = r g c₀ := by
    intro g c
    have : (fun g => r g c) = fun g => r g c₀ := hV (funext fun b => by rw [hmatch, hmatch])
    exact congrFun this g
  have hsum : ∑ g, r g c₀ • W g = 0 := by
    ext β d
    have hQrow : Q *ᵥ (fun d => (∑ g, r g c₀ • W g) β d) = 0 := by
      funext c
      have h := congrFun (hbase _ _ ((hexp c).symm.trans (hvec c))).1 β
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.smul_apply, Pi.zero_apply] at h ⊢
      rw [← h]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hrc g c]
      ring
    have := congrFun (hQ (hQrow.trans (Matrix.mulVec_zero Q).symm)) d
    simpa using this
  have hr0 : ∀ g, r g c₀ = 0 := (Fintype.linearIndependent_iff.mp hW) _ hsum
  have hl0 : ∀ b, l b = 0 := by
    intro b
    rw [← hmatch b c₀]
    simp [Matrix.mulVec, dotProduct, hr0]
  intro ν
  induction ν using Fin.addCases with
  | left b => exact hl0 b
  | right k =>
    obtain ⟨⟨g, c⟩, rfl⟩ := finProdFinEquiv.surjective k
    change r g c = 0
    rw [hrc g c]
    exact hr0 g

/-- The mixed slices are independent. Let `W_g = ∑ h, (y h)_g xj h ⊗ xk h`. If the pure matrices
`xj h ⊗ xk h` are linearly independent and only the zero vector is orthogonal to every `y h`, then
the matrices `W_g` are linearly independent. -/
theorem linearIndependent_mixedSlice {q p a b : ℕ} (y : Fin q → Vec p K) (xj : Fin q → Vec a K)
    (xk : Fin q → Vec b K)
    (hG : LinearIndependent K fun h => (Matrix.of fun β γ => xj h β * xk h γ :
      Matrix (Fin a) (Fin b) K))
    (hy : ∀ r : Vec p K, (∀ h, y h ⬝ᵥ r = 0) → r = 0) :
    LinearIndependent K (mixedSlice y xj xk) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e : ∑ h, (y h ⬝ᵥ c) • (Matrix.of fun β γ => xj h β * xk h γ :
      Matrix (Fin a) (Fin b) K) = 0 := by
    rw [← hc]
    ext β γ
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mixedSlice,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
  have h0 := (Fintype.linearIndependent_iff.mp hG) _ e
  have := hy c h0
  exact fun g => congrFun this g

end Leakage

/-! ## Coordinates of the auxiliary blocks -/

section Coordinates

variable {R : Type*} [CommRing R]

/-- Concatenation of vectors is additive. -/
theorem append_add_append {a b : ℕ} (x x' : Vec a R) (y y' : Vec b R) :
    Fin.append x y + Fin.append x' y' = Fin.append (x + x') (y + y') := by
  funext i
  induction i using Fin.addCases <;> simp

/-- Concatenation of vectors commutes with scalar multiplication. -/
theorem append_smul {a b : ℕ} (c : R) (x : Vec a R) (y : Vec b R) :
    c • Fin.append x y = Fin.append (c • x) (c • y) := by
  funext i
  induction i using Fin.addCases <;> simp

/-- Concatenation of vectors commutes with finite sums. -/
theorem sum_append {ι : Type*} (A : Finset ι) {a b : ℕ} (x : ι → Vec a R) (y : ι → Vec b R) :
    ∑ i ∈ A, Fin.append (x i) (y i) = Fin.append (∑ i ∈ A, x i) (∑ i ∈ A, y i) := by
  funext j
  induction j using Fin.addCases <;> simp [Finset.sum_apply]

/-- A concatenation of two vectors is zero exactly when both vectors are zero. -/
theorem append_eq_zero_iff {a b : ℕ} (x : Vec a R) (y : Vec b R) :
    Fin.append x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h (Fin.castAdd b i)
    · simpa using congrFun h (Fin.natAdd a i)
  · rintro ⟨rfl, rfl⟩
    exact append_zero_zero

/-- A linear map is the composition of a linear map with an attachment's first factor. -/
theorem map_leftD {p t u n a dJ dJ' : ℕ} (f : Vec dJ R →ₗ[R] Vec dJ' R) (baseJ : Vec a R → Vec dJ R)
    (W : Fin p → Matrix (Fin a) (Fin n) R) (Q : Matrix (Fin u) (Fin n) R)
    (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R) (F : Fin t → Vec dJ R)
    (g : Fin p) (c : Fin u) :
    f (leftD baseJ W Q V M F g c) = leftD (fun x => f (baseJ x)) W Q V M (fun b => f (F b)) g c := by
  simp only [leftD, map_add, map_sum, map_smul]

end Coordinates

/-! ## The integral placement over a field of characteristic zero -/

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, the Vandermonde matrix with nodes `1, …, n` has nonzero
determinant. -/
theorem headQ_det_ne_zero (n : ℕ) : (headQ n : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
  rw [headQ, Matrix.det_vandermonde_ne_zero_iff]
  intro d d' h
  have : ((d : ℕ) : K) = ((d' : ℕ) : K) := by simpa using h
  exact Fin.ext (Nat.cast_injective this)

/-- Over a field of characteristic zero, the matrix `Q` with entries `(c + 1)^d` of size
`(n + r) × n` is injective. -/
theorem localQ_mulVec_injective (n r : ℕ) :
    Function.Injective (localQ (n + r) n : Matrix (Fin (n + r)) (Fin n) K).mulVec := by
  refine (injective_iff_map_eq_zero (localQ (n + r) n : Matrix (Fin (n + r)) (Fin n) K).mulVecLin).mpr
    fun v hv => ?_
  refine Matrix.eq_zero_of_mulVec_eq_zero (headQ_det_ne_zero n) ?_
  funext d
  have := congrFun hv (Fin.castAdd r d)
  simpa [Matrix.mulVec, dotProduct, localQ, headQ, Matrix.vandermonde_apply] using this

/-- Over a field of characteristic zero, the integral coordinate change is injective when its two
placing maps have independent images. -/
theorem adjChange_injective {n r e : ℕ} (base : Vec n K →ₗ[K] Vec e K) (slot : Vec r K →ₗ[K] Vec e K)
    (h : ∀ x y, base x + slot y = 0 → x = 0 ∧ y = 0) : Function.Injective (adjChange base slot) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  simp only [adjChange, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.mulVecLin_apply] at hv
  obtain ⟨h₁, h₂⟩ := h _ _ hv
  have hd := headQ_det_ne_zero (K := K) n
  have hhead : LinearMap.funLeft K K (Fin.castAdd r) v = 0 := by
    have : headQ n *ᵥ ((headQ n).adjugate *ᵥ LinearMap.funLeft K K (Fin.castAdd r) v) =
        (headQ n : Matrix (Fin n) (Fin n) K).det • LinearMap.funLeft K K (Fin.castAdd r) v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h₁, Matrix.mulVec_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hd
  rw [hhead, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at h₂
  have htail : LinearMap.funLeft K K (Fin.natAdd n) v = 0 := (smul_eq_zero.mp h₂).resolve_left hd
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun hhead i
  | right i => exact congrFun htail i

omit [CharZero K] in
/-- A vector of the base plus a vector of the last block vanishes only when both vanish. -/
theorem base_add_appendRight_eq_zero {a b c d : ℕ} (x : Vec a K) (z : Vec d K)
    (h : (appendLeft (appendLeft (appendLeft x)) : Vec (a + b + c + d) K) + appendRight z = 0) :
    x = 0 ∧ z = 0 := by
  have h' : Fin.append (Fin.append (Fin.append x 0) 0) 0 + Fin.append (0 : Vec (a + b + c) K) z = 0 :=
    h
  rw [append_add_append, append_eq_zero_iff, add_zero, zero_add, append_eq_zero_iff,
    append_eq_zero_iff] at h'
  exact ⟨h'.1.1.1, h'.2⟩

omit [CharZero K] in
private theorem appendLeft_eq_zero {a b : ℕ} {y : Vec a K} (h : (appendLeft y : Vec (a + b) K) = 0) :
    y = 0 :=
  ((append_eq_zero_iff y 0).mp h).1

omit [CharZero K] in
private theorem appendRight_eq_zero {a b : ℕ} {y : Vec b K} (h : (appendRight y : Vec (a + b) K) = 0) :
    y = 0 :=
  ((append_eq_zero_iff 0 y).mp h).2

private theorem toMatrix'_smul_adjChange_injective {n r e : ℕ} (d : K) (hd : d ≠ 0)
    (base : Vec n K →ₗ[K] Vec e K) (slot : Vec r K →ₗ[K] Vec e K)
    (h : ∀ x y, base x + slot y = 0 → x = 0 ∧ y = 0) :
    Function.Injective (LinearMap.toMatrix' (d • adjChange base slot)).mulVec := by
  intro v w hvw
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.smul_apply,
    LinearMap.smul_apply] at hvw
  exact adjChange_injective base slot h (smul_right_injective _ hd hvw)

/-- Over a field of characteristic zero, the three coordinate changes of the integral placement are
injective. -/
theorem Shape.adjPlacement_injective (S : Shape) :
    Function.Injective (S.adjPlacement K).Φ₀.mulVec ∧
      Function.Injective (S.adjPlacement K).Φ₁.mulVec ∧
      Function.Injective (S.adjPlacement K).Φ₂.mulVec := by
  refine ⟨?_, ?_, ?_⟩
  · refine toMatrix'_smul_adjChange_injective _ (headQ_det_ne_zero _) _ _ fun x y hxy => ?_
    obtain ⟨hx, hz⟩ := base_add_appendRight_eq_zero x _ hxy
    exact ⟨hx, appendLeft_eq_zero hz⟩
  · exact toMatrix'_smul_adjChange_injective _ (headQ_det_ne_zero _) _ _ fun x y hxy =>
      base_add_appendRight_eq_zero x y hxy
  · refine toMatrix'_smul_adjChange_injective _ (headQ_det_ne_zero _) _ _ fun x y hxy => ?_
    obtain ⟨hx, hz⟩ := base_add_appendRight_eq_zero x _ hxy
    exact ⟨hx, appendRight_eq_zero hz⟩

end CharZero

/-! ## Independence of the attachment matrices -/

section Attachments

variable {K : Type*} [Field K]

/-- The base and the first auxiliary vectors of a mode are jointly independent: let the vectors
`G b` be independent. Then `(w, 0, 0) + ∑ b, a b (0, G b, 0) = 0` only for `w = 0` and `a = 0`. -/
theorem base_add_first_eq_zero {t a c d : ℕ} (G : Fin t → Vec c K)
    (hG : ∀ a' : Fin t → K, ∑ b, a' b • G b = 0 → a' = 0) (w : Vec a K) (a' : Fin t → K)
    (h : Fin.append (Fin.append w 0) (0 : Vec d K) +
      ∑ b, a' b • Fin.append (Fin.append (0 : Vec a K) (G b)) (0 : Vec d K) = 0) :
    w = 0 ∧ a' = 0 := by
  simp only [append_smul, smul_zero, sum_append, Finset.sum_const_zero, append_add_append,
    add_zero, zero_add, append_eq_zero_iff] at h
  exact ⟨h.1.1, hG a' h.1.2⟩

private theorem sum_smul_append_single_left {t t' : ℕ} (a' : Fin t → K) :
    ∑ b, a' b • (Fin.append (Pi.single b 1) 0 : Vec (t + t') K) = Fin.append a' 0 := by
  simp only [append_smul, smul_zero, sum_append, Finset.sum_const_zero, sum_smul_single]

private theorem sum_smul_append_single_right {t t' : ℕ} (a' : Fin t' → K) :
    ∑ b, a' b • (Fin.append 0 (Pi.single b 1) : Vec (t + t') K) = Fin.append 0 a' := by
  simp only [append_smul, smul_zero, sum_append, Finset.sum_const_zero, sum_smul_single]

namespace Params

variable {S : Shape} (P : Params S K) (L : Placement S K)

/-- The extra slices of mode 0 are independent. Let the placement avoid the labels and let its
coordinate change `Φ₀` be injective. Suppose that every entry of `M₀` is nonzero, that the columns
of the signature `V₀` are independent, that the mixed slices `W^s_{0g}` are independent, that the
matrix `Q` of the attachment is injective and that `u₀ > 0`. Then the attachment matrices of
attachment 0 on side `s` are linearly independent. -/
theorem linearIndependent_attach₀ (s : Fin 2) (hL : L.AvoidsLabels)
    (hΦ : Function.Injective L.Φ₀.mulVec) (hM : ∀ b c, P.M₀ b c ≠ 0)
    (hV : Function.Injective (P.V 0).mulVec) (hW : LinearIndependent K (P.W₀ s))
    (hQ : Function.Injective (localQ S.u₀ (S.n 1) : Matrix (Fin S.u₀) (Fin (S.n 1)) K).mulVec)
    (hu : 0 < S.u₀) : LinearIndependent K (P.attach₀ L s) := by
  have hφ : Function.Injective (S.toA₁ ∘ₗ L.Φ₀.mulVecLin) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => hΦ ?_
    rw [Matrix.mulVec_zero]
    exact eq_zero_of_restrict _ hv (hL.1 v)
  have hbase : ∀ (w : Vec (S.n 2) K) (a' : Fin (S.t 0) → K),
      (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) w +
        ∑ b, a' b • S.toA₂ (S.F₀ b) = 0 → w = 0 ∧ a' = 0 := by
    intro w a' h
    change restrictA (baseVec w : Vec S.dim₂ K) + ∑ b, a' b • restrictA
      (firstVec (Fin.append (Pi.single b 1) 0 : Vec (S.t 0 + S.t 1) K) : Vec S.dim₂ K) = 0 at h
    rw [restrictA_baseVec] at h
    simp only [restrictA_firstVec] at h
    refine base_add_first_eq_zero (fun b => (Fin.append (Pi.single b 1) 0 : Vec (S.t 0 + S.t 1) K))
      (fun a' ha => ?_) w a' h
    rw [sum_smul_append_single_left] at ha
    exact ((append_eq_zero_iff _ _).mp ha).1
  have key := linearIndependent_localTerms
    (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (fun b => S.toA₂ (S.F₀ b)) hbase
    _ hφ (P.W₀ s) hW _ hQ (P.V 0) hV P.M₀ hM hu
  have e : P.attach₀ L s = (localTerms (fun b => (labelB b : Vec S.labels₀ K))
      (fun g c => labelD g c) (fun b => S.toA₂ (S.F₀ b))
      (leftD (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (P.W₀ s)
        (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ fun b => S.toA₂ (S.F₀ b))
      (fun b => (S.toA₁ ∘ₗ L.Φ₀.mulVecLin) (-P.M₀ b))
      (fun c => (S.toA₁ ∘ₗ L.Φ₀.mulVecLin) (Pi.single c 1))).swap.cycle := by
    simp only [attach₀, map_leftD]
    rfl
  rw [e]
  exact linearIndependent_swap_cycle key

/-- The extra slices of mode 1 are independent, under the hypotheses of
`linearIndependent_attach₀` for attachment 1. -/
theorem linearIndependent_attach₁ (s : Fin 2) (hL : L.AvoidsLabels)
    (hΦ : Function.Injective L.Φ₁.mulVec) (hM : ∀ b c, P.M₁ b c ≠ 0)
    (hV : Function.Injective (P.V 1).mulVec) (hW : LinearIndependent K (P.W₁ s))
    (hQ : Function.Injective (localQ S.u₁ (S.n 0) : Matrix (Fin S.u₁) (Fin (S.n 0)) K).mulVec)
    (hu : 0 < S.u₁) : LinearIndependent K (P.attach₁ L s) := by
  have hφ : Function.Injective (S.toA₀ ∘ₗ L.Φ₁.mulVecLin) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => hΦ ?_
    rw [Matrix.mulVec_zero]
    exact eq_zero_of_restrict _ hv (hL.2.1 v)
  have hbase : ∀ (w : Vec (S.n 2) K) (a' : Fin (S.t 1) → K),
      (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) w +
        ∑ b, a' b • S.toA₂ (S.F₁ b) = 0 → w = 0 ∧ a' = 0 := by
    intro w a' h
    change restrictA (baseVec w : Vec S.dim₂ K) + ∑ b, a' b • restrictA
      (firstVec (Fin.append 0 (Pi.single b 1) : Vec (S.t 0 + S.t 1) K) : Vec S.dim₂ K) = 0 at h
    rw [restrictA_baseVec] at h
    simp only [restrictA_firstVec] at h
    refine base_add_first_eq_zero (fun b => (Fin.append 0 (Pi.single b 1) : Vec (S.t 0 + S.t 1) K))
      (fun a' ha => ?_) w a' h
    rw [sum_smul_append_single_right] at ha
    exact ((append_eq_zero_iff _ _).mp ha).2
  have key := linearIndependent_localTerms
    (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (fun b => S.toA₂ (S.F₁ b)) hbase
    _ hφ (P.W₁ s) hW _ hQ (P.V 1) hV P.M₁ hM hu
  have e : P.attach₁ L s = (localTerms (fun b => (labelB b : Vec S.labels₁ K))
      (fun g c => labelD g c) (fun b => S.toA₂ (S.F₁ b))
      (leftD (S.toA₂ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (P.W₁ s)
        (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ fun b => S.toA₂ (S.F₁ b))
      (fun b => (S.toA₀ ∘ₗ L.Φ₁.mulVecLin) (-P.M₁ b))
      (fun c => (S.toA₀ ∘ₗ L.Φ₁.mulVecLin) (Pi.single c 1))).swap.cycle := by
    simp only [attach₁, map_leftD]
    rfl
  rw [e]
  exact linearIndependent_swap_cycle key

/-- The extra slices of mode 2 are independent, under the hypotheses of
`linearIndependent_attach₀` for attachment 2. -/
theorem linearIndependent_attach₂ (s : Fin 2) (hL : L.AvoidsLabels)
    (hΦ : Function.Injective L.Φ₂.mulVec) (hM : ∀ b c, P.M₂ b c ≠ 0)
    (hV : Function.Injective (P.V 2).mulVec) (hW : LinearIndependent K (P.W₂ s))
    (hQ : Function.Injective (localQ S.u₂ (S.n 1) : Matrix (Fin S.u₂) (Fin (S.n 1)) K).mulVec)
    (hu : 0 < S.u₂) : LinearIndependent K (P.attach₂ L s) := by
  have hφ : Function.Injective (S.toA₁ ∘ₗ L.Φ₂.mulVecLin) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => hΦ ?_
    rw [Matrix.mulVec_zero]
    exact eq_zero_of_restrict _ hv (hL.2.2 v)
  have hbase : ∀ (w : Vec (S.n 0) K) (a' : Fin (S.t 2) → K),
      (S.toA₀ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) w +
        ∑ b, a' b • S.toA₀ (S.F₂ b) = 0 → w = 0 ∧ a' = 0 := by
    intro w a' h
    change restrictA (baseVec w : Vec S.dim₀ K) + ∑ b, a' b • restrictA
      (firstVec (Pi.single b 1 : Vec (S.t 2) K) : Vec S.dim₀ K) = 0 at h
    rw [restrictA_baseVec] at h
    simp only [restrictA_firstVec] at h
    refine base_add_first_eq_zero (fun b => (Pi.single b 1 : Vec (S.t 2) K))
      (fun a' ha => ?_) w a' h
    rwa [sum_smul_single] at ha
  have key := linearIndependent_localTerms
    (S.toA₀ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (fun b => S.toA₀ (S.F₂ b)) hbase
    _ hφ (P.W₂ s) hW _ hQ (P.V 2) hV P.M₂ hM hu
  have e : P.attach₂ L s = localTerms (fun b => (labelB b : Vec S.labels₂ K))
      (fun g c => labelD g c) (fun b => S.toA₀ (S.F₂ b))
      (leftD (S.toA₀ ∘ₗ appendLeft.comp (appendLeft.comp appendLeft)) (P.W₂ s)
        (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ fun b => S.toA₀ (S.F₂ b))
      (fun b => (S.toA₁ ∘ₗ L.Φ₂.mulVecLin) (-P.M₂ b))
      (fun c => (S.toA₁ ∘ₗ L.Φ₂.mulVecLin) (Pi.single c 1)) := by
    simp only [attach₂, map_leftD]
    rfl
  rw [e]
  exact key

end Params

end Attachments

end OpenTanuki.Additivity.ExplicitPair
