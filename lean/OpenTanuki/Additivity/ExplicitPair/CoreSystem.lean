import OpenTanuki.Additivity.ExplicitPair.GenericCore
import OpenTanuki.Algebra.CoefficientBound

/-!
# The explicit pair: rank bounds for modified cores as polynomial systems

Fix a shape `S`, a side `s` and a number `r` of terms. Write `n_i` for the base widths of `S` and
`z` for the family of core entries `z_{s,i,h,d}`. This module writes the statement "some modified
core of side `s` has rank at most `r`" as the solvability of a finite polynomial system whose
coefficients lie in `ℤ[z]`.

The unknowns are the entries `L_i(α, g)` of the three maps `L_i`, which are `n_i × n_i`
matrices, and the coordinates `a_t(α)`, `b_t(β)`, `c_t(γ)` of the factors of `r` pure tensors
`a_t ⊗ b_t ⊗ c_t`. There are `n₀² + n₁² + n₂² + r (n₀ + n₁ + n₂)` of them. Write `Z(z, L)` for the
modified core of side `s` with core entries `z` and maps `L`. The system has one equation for each
position `(α, β, γ)` of the format `n₀ × n₁ × n₂`:

  `Z(z, L)_{αβγ} - ∑_{t < r} a_t(α) b_t(β) c_t(γ) = 0`.

Let `φ` be a ring homomorphism from `ℤ[z]` to a commutative ring `K`, and let `P` be parameters
over `K` whose core entries are the images `φ(z_{s,i,h,d})`. The common zeros over `K` of the
system with coefficients mapped by `φ` are exactly the maps `L_i` over `K` together with a
decomposition of length `r` of the modified core of `P` with these maps
(`exists_coreSystem_eq_zero_iff`). Two choices of `φ` matter: evaluation at an integer point,
and the embedding of `ℤ[z]` into the algebraic closure of the field `ℚ(z)`.

Every equation has degree at most `3` in the unknowns. Every coefficient has degree at most `3`
in each core entry, and the sum of the absolute values of the integer coefficients of each
coefficient is at most `q (1 + n₀ + n₁ + n₂) + r`, where `q` is the number of terms of the core
(`coreSystem_bound`). For the explicit pair and `r = 26` there are `1419` unknowns, `1872`
equations, and the coefficient bound is `2040`.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix MvPolynomial
open OpenTanuki.Specialization

/-- The bounds for an entry of a pure tensor: the bounds of the three factors add up, and their
norm bounds multiply. -/
theorem systemBound_pure {σ τ : Type*} {m n k : ℕ}
    {a : Vec m (MvPolynomial τ (MvPolynomial σ ℤ))} {b : Vec n (MvPolynomial τ (MvPolynomial σ ℤ))}
    {c : Vec k (MvPolynomial τ (MvPolynomial σ ℤ))} {α : Fin m} {β : Fin n} {γ : Fin k}
    {d₁ δ₁ H₁ d₂ δ₂ H₂ d₃ δ₃ H₃ : ℕ} (ha : SystemBound d₁ δ₁ H₁ (a α))
    (hb : SystemBound d₂ δ₂ H₂ (b β)) (hc : SystemBound d₃ δ₃ H₃ (c γ)) :
    SystemBound (d₁ + d₂ + d₃) (δ₁ + δ₂ + δ₃) (H₁ * H₂ * H₃) (Tensor.pure a b c α β γ) :=
  (ha.mul hb).mul hc

namespace Shape

variable (S : Shape) (r : ℕ)

/-- The unknowns of the core system with `r` terms. The first three summands index the entries
`L_i(α, g)` of the maps `L₀`, `L₁`, `L₂`. The last summand indexes the coordinates of the factors
of `r` pure tensors: `(t, inl α)` stands for `a_t(α)`, `(t, inr (inl β))` for `b_t(β)` and
`(t, inr (inr γ))` for `c_t(γ)`. -/
abbrev CoreUnknown : Type :=
  (Fin (S.n 0) × Fin (S.n 0)) ⊕ (Fin (S.n 1) × Fin (S.n 1)) ⊕ (Fin (S.n 2) × Fin (S.n 2)) ⊕
    (Fin r × (Fin (S.n 0) ⊕ Fin (S.n 1) ⊕ Fin (S.n 2)))

/-- The positions `(α, β, γ)` of a tensor of format `n₀ × n₁ × n₂`, one for each equation of the
core system. -/
abbrev CorePosition : Type := Fin (S.n 0) × Fin (S.n 1) × Fin (S.n 2)

/-- The core system with `r` terms has `n₀² + n₁² + n₂² + r (n₀ + n₁ + n₂)` unknowns. -/
theorem card_coreUnknown : Fintype.card (S.CoreUnknown r) =
    S.n 0 * S.n 0 + S.n 1 * S.n 1 + S.n 2 * S.n 2 + r * (S.n 0 + S.n 1 + S.n 2) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The core system has one equation for each of the `n₀ n₁ n₂` positions. -/
theorem card_corePosition : Fintype.card S.CorePosition = S.n 0 * S.n 1 * S.n 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

variable {S r} {R : Type*}

/-- The map `L₀` of an assignment `w` of the unknowns: its entry `(α, g)` is `w(L₀(α, g))`. -/
def coreMap₀ (w : S.CoreUnknown r → R) : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R :=
  Matrix.of fun α g => w (Sum.inl (α, g))

/-- The map `L₁` of an assignment `w` of the unknowns. -/
def coreMap₁ (w : S.CoreUnknown r → R) : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R :=
  Matrix.of fun β g => w (Sum.inr (Sum.inl (β, g)))

/-- The map `L₂` of an assignment `w` of the unknowns. -/
def coreMap₂ (w : S.CoreUnknown r → R) : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R :=
  Matrix.of fun γ g => w (Sum.inr (Sum.inr (Sum.inl (γ, g))))

/-- The first factor `a_t` of term `t` of an assignment `w` of the unknowns. -/
def coreFactor₀ (w : S.CoreUnknown r → R) (t : Fin r) : Vec (S.n 0) R :=
  fun α => w (Sum.inr (Sum.inr (Sum.inr (t, Sum.inl α))))

/-- The second factor `b_t` of term `t` of an assignment `w` of the unknowns. -/
def coreFactor₁ (w : S.CoreUnknown r → R) (t : Fin r) : Vec (S.n 1) R :=
  fun β => w (Sum.inr (Sum.inr (Sum.inr (t, Sum.inr (Sum.inl β)))))

/-- The third factor `c_t` of term `t` of an assignment `w` of the unknowns. -/
def coreFactor₂ (w : S.CoreUnknown r → R) (t : Fin r) : Vec (S.n 2) R :=
  fun γ => w (Sum.inr (Sum.inr (Sum.inr (t, Sum.inr (Sum.inr γ)))))

/-- The parameters over `R` with core entries `z`, and with zero signatures and zero matrices
`M`, which do not enter the modified cores. -/
def coreParams [Zero R] (z : S.CoreVar → R) : Params S R where
  x s i h d := z ⟨s, i, h, d⟩
  V _ := 0
  M₀ := 0
  M₁ := 0
  M₂ := 0

@[simp] theorem coreParams_x [Zero R] (z : S.CoreVar → R) (s : Fin 2) (i : Fin 3) (h : Fin S.q)
    (d : Fin (S.n i)) : (coreParams z).x s i h d = z ⟨s, i, h, d⟩ := rfl

variable (S r)

/-- The ring of the core system: polynomials in the unknowns whose coefficients are polynomials
with integer coefficients in the core entries. -/
abbrev CoreRing : Type := MvPolynomial (S.CoreUnknown r) (MvPolynomial S.CoreVar ℤ)

/-- The unknowns as elements of the ring of the core system. -/
noncomputable abbrev coreX : S.CoreUnknown r → S.CoreRing r := fun j => X j

/-- The core system of side `s` with `r` terms. Its equation at the position `p = (α, β, γ)` is
`Z(z, L)_{αβγ} - ∑_{t < r} a_t(α) b_t(β) c_t(γ)`, where `Z(z, L)` is the modified core of side
`s` with the core entries `z` as constants and the maps `L_i` and factors as unknowns. -/
noncomputable def coreSystem (s : Fin 2) (p : S.CorePosition) : S.CoreRing r :=
  (coreParams fun v => (C (X v) : S.CoreRing r)).modifiedCore s (coreMap₀ (S.coreX r))
      (coreMap₁ (S.coreX r)) (coreMap₂ (S.coreX r)) p.1 p.2.1 p.2.2 -
    ∑ t, coreFactor₀ (S.coreX r) t p.1 * coreFactor₁ (S.coreX r) t p.2.1 *
      coreFactor₂ (S.coreX r) t p.2.2

variable {S r}

/-! ## Common zeros and decompositions -/

section Zeros

variable {K : Type*} [CommRing K] (φ : MvPolynomial S.CoreVar ℤ →+* K)

/-- Evaluating the core system. Let `φ` map `ℤ[z]` to `K`, and let `P` be parameters over `K`
with core entries `φ(z_{s,i,h,d})`. At an assignment `w` of the unknowns, the equation at the
position `(α, β, γ)` takes the value `Z_{αβγ} - ∑_t a_t(α) b_t(β) c_t(γ)`. Here `Z` is the
modified core of `P` with the maps of `w`, and `a_t`, `b_t`, `c_t` are the factors of `w`. -/
theorem eval₂_coreSystem {P : Params S K} (hP : ∀ s i h d, P.x s i h d = φ (X ⟨s, i, h, d⟩))
    (w : S.CoreUnknown r → K) (s : Fin 2) (p : S.CorePosition) :
    eval₂ φ w (S.coreSystem r s p) =
      P.modifiedCore s (coreMap₀ w) (coreMap₁ w) (coreMap₂ w) p.1 p.2.1 p.2.2 -
        ∑ t, coreFactor₀ w t p.1 * coreFactor₁ w t p.2.1 * coreFactor₂ w t p.2.2 := by
  set ψ := eval₂Hom φ w
  have hx : ((coreParams fun v => (C (X v) : S.CoreRing r)).map ψ).x = P.x := by
    funext s i h d
    simp [Params.map, ψ, hP]
  have h₀ : (coreMap₀ (S.coreX r)).map ψ = coreMap₀ w := by
    ext
    simp [coreMap₀, ψ]
  have h₁ : (coreMap₁ (S.coreX r)).map ψ = coreMap₁ w := by
    ext
    simp [coreMap₁, ψ]
  have h₂ : (coreMap₂ (S.coreX r)).map ψ = coreMap₂ w := by
    ext
    simp [coreMap₂, ψ]
  have key : ψ ((coreParams fun v => (C (X v) : S.CoreRing r)).modifiedCore s
      (coreMap₀ (S.coreX r)) (coreMap₁ (S.coreX r)) (coreMap₂ (S.coreX r)) p.1 p.2.1 p.2.2) =
      P.modifiedCore s (coreMap₀ w) (coreMap₁ w) (coreMap₂ w) p.1 p.2.1 p.2.2 := by
    have e := congrFun (congrFun (congrFun (Params.tmap_modifiedCore ψ
      (coreParams fun v => (C (X v) : S.CoreRing r)) s (coreMap₀ (S.coreX r))
      (coreMap₁ (S.coreX r)) (coreMap₂ (S.coreX r))) p.1) p.2.1) p.2.2
    refine e.trans ?_
    rw [Params.modifiedCore_congr hx, h₀, h₁, h₂]
  rw [← coe_eval₂Hom, coreSystem, map_sub, map_sum]
  change ψ _ - _ = _
  rw [key]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [coreFactor₀, coreFactor₁, coreFactor₂]

/-- Common zeros of the core system are rank bounds for modified cores. Let `φ` map `ℤ[z]` to a
commutative ring `K`, and let `P` be parameters over `K` with core entries `φ(z_{s,i,h,d})`. Then
the core system of side `s` with `r` terms, with coefficients mapped by `φ`, has a common zero
over `K` if and only if some modified core of `P` of side `s`, with maps `L_i` over `K`, has rank
at most `r` over `K`. -/
theorem exists_coreSystem_eq_zero_iff {P : Params S K}
    (hP : ∀ s i h d, P.x s i h d = φ (X ⟨s, i, h, d⟩)) (s : Fin 2) :
    (∃ w : S.CoreUnknown r → K, ∀ p, eval₂ φ w (S.coreSystem r s p) = 0) ↔
      ∃ L₀ L₁ L₂, tensorRank (P.modifiedCore s L₀ L₁ L₂) ≤ r := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨coreMap₀ w, coreMap₁ w, coreMap₂ w, tensorRank_le
      ⟨coreFactor₀ w, coreFactor₁ w, coreFactor₂ w, fun α β γ => ?_⟩⟩
    have e := hw (α, β, γ)
    rw [eval₂_coreSystem φ hP] at e
    exact sub_eq_zero.mp e
  · rintro ⟨L₀, L₁, L₂, hr⟩
    obtain ⟨d⟩ := tensorRank_le_iff.mp hr
    let w : S.CoreUnknown r → K := Sum.elim (fun x => L₀ x.1 x.2)
      (Sum.elim (fun x => L₁ x.1 x.2) (Sum.elim (fun x => L₂ x.1 x.2)
        fun x => Sum.elim (d.a x.1) (Sum.elim (d.b x.1) (d.c x.1)) x.2))
    refine ⟨w, fun p => ?_⟩
    rw [eval₂_coreSystem φ hP]
    exact sub_eq_zero.mpr (d.coefficients p.1 p.2.1 p.2.2)

/-- The core system at an integer point. Let `z` assign an integer to every core entry, and let
`P` be parameters over a commutative ring `K` whose core entries are these integers. Then the
core system of side `s` with `r` terms, evaluated at `z`, has a common zero over `K` if and only
if some modified core of `P` of side `s` has rank at most `r` over `K`. -/
theorem exists_aeval_coreSystem_eq_zero_iff (z : S.CoreVar → ℤ) {P : Params S K}
    (hP : ∀ s i h d, P.x s i h d = (z ⟨s, i, h, d⟩ : K)) (s : Fin 2) :
    (∃ w : S.CoreUnknown r → K, ∀ p, aeval w (map (eval z) (S.coreSystem r s p)) = 0) ↔
      ∃ L₀ L₁ L₂, tensorRank (P.modifiedCore s L₀ L₁ L₂) ≤ r := by
  have e : ∀ (w : S.CoreUnknown r → K) p, aeval w (map (eval z) (S.coreSystem r s p)) =
      eval₂ ((algebraMap ℤ K).comp (eval z)) w (S.coreSystem r s p) := fun w p => by
    rw [aeval_def, eval₂_map]
  simp only [e]
  exact exists_coreSystem_eq_zero_iff _ (fun s i h d => by simp [hP]) s

/-- The core system with mapped coefficients. Let `φ` map `ℤ[z]` to a commutative ring `K`, for
instance the embedding into the algebraic closure of `ℚ(z)`, and let `P` be parameters over `K`
with core entries `φ(z_{s,i,h,d})`. Then the core system of side `s` with `r` terms, with
coefficients mapped by `φ`, has a common zero over `K` if and only if some modified core of `P`
of side `s` has rank at most `r` over `K`. -/
theorem exists_eval_map_coreSystem_eq_zero_iff {P : Params S K}
    (hP : ∀ s i h d, P.x s i h d = φ (X ⟨s, i, h, d⟩)) (s : Fin 2) :
    (∃ w : S.CoreUnknown r → K, ∀ p, eval w (map φ (S.coreSystem r s p)) = 0) ↔
      ∃ L₀ L₁ L₂, tensorRank (P.modifiedCore s L₀ L₁ L₂) ≤ r := by
  simp only [eval_map]
  exact exists_coreSystem_eq_zero_iff φ hP s

end Zeros

/-! ## Degrees and heights -/

section Bounds

variable (S r)

/-- The bounds of the core system. Every equation of the core system of side `s` with `r` terms
has degree at most `3` in the unknowns, every coefficient has degree at most `3` in each core
entry, and the total norm is at most `q (1 + n₀ + n₁ + n₂) + r`. -/
theorem coreSystem_bound (s : Fin 2) (p : S.CorePosition) :
    SystemBound 3 3 (S.q * (1 + S.n 0 + S.n 1 + S.n 2) + r) (S.coreSystem r s p) := by
  obtain ⟨α, β, γ⟩ := p
  have hz : ∀ s i h d, SystemBound 0 1 1
      ((coreParams fun v => (C (X v) : S.CoreRing r)).x s i h d) := fun _ _ _ _ =>
    systemBound_C_X _
  have hX : ∀ j, SystemBound 1 0 1 (S.coreX r j) := fun j => systemBound_X j
  have hcore : SystemBound 3 3 (S.q * (1 + S.n 0 + S.n 1 + S.n 2))
      ((coreParams fun v => (C (X v) : S.CoreRing r)).modifiedCore s (coreMap₀ (S.coreX r))
        (coreMap₁ (S.coreX r)) (coreMap₂ (S.coreX r)) α β γ) := by
    rw [Params.modifiedCore_eq_sum]
    simp only [Finset.sum_apply]
    have h := systemBound_sum_const (univ : Finset (Fin S.q)) (d := 3) (δ := 3)
      (H := 1 + S.n 0 + S.n 1 + S.n 2)
      (f := fun h => (Tensor.pure ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 0 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 1 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 2 h) +
        Tensor.pure (coreMap₀ (S.coreX r) *ᵥ
            (coreParams fun v => (C (X v) : S.CoreRing r)).x (opp s) 0 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 1 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 2 h) +
        Tensor.pure ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 0 h)
          (coreMap₁ (S.coreX r) *ᵥ
            (coreParams fun v => (C (X v) : S.CoreRing r)).x (opp s) 1 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 2 h) +
        Tensor.pure ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 0 h)
          ((coreParams fun v => (C (X v) : S.CoreRing r)).x s 1 h)
          (coreMap₂ (S.coreX r) *ᵥ
            (coreParams fun v => (C (X v) : S.CoreRing r)).x (opp s) 2 h)) α β γ)
      fun h _ => by
        have t₀ := systemBound_pure (α := α) (β := β) (γ := γ) (hz s 0 h _) (hz s 1 h _)
          (hz s 2 h _)
        have t₁ := systemBound_pure (α := α) (β := β) (γ := γ)
          (systemBound_mulVec (L := coreMap₀ (S.coreX r)) (α := α)
            (fun g => hX (Sum.inl (α, g))) (fun g => hz (opp s) 0 h g))
          (hz s 1 h _) (hz s 2 h _)
        have t₂ := systemBound_pure (α := α) (β := β) (γ := γ) (hz s 0 h _)
          (systemBound_mulVec (L := coreMap₁ (S.coreX r)) (α := β)
            (fun g => hX (Sum.inr (Sum.inl (β, g)))) (fun g => hz (opp s) 1 h g))
          (hz s 2 h _)
        have t₃ := systemBound_pure (α := α) (β := β) (γ := γ) (hz s 0 h _) (hz s 1 h _)
          (systemBound_mulVec (L := coreMap₂ (S.coreX r)) (α := γ)
            (fun g => hX (Sum.inr (Sum.inr (Sum.inl (γ, g))))) (fun g => hz (opp s) 2 h g))
        have u := ((t₀.mono (d' := 3) (δ' := 3) (by omega) (by omega) le_rfl).add
          (t₁.mono (d' := 3) (δ' := 3) (by omega) (by omega) le_rfl)).add
            (t₂.mono (d' := 3) (δ' := 3) (by omega) (by omega) le_rfl) |>.add
              (t₃.mono (d' := 3) (δ' := 3) (by omega) (by omega) le_rfl)
        refine u.mono le_rfl le_rfl (le_of_eq ?_)
        ring
    rw [card_univ, Fintype.card_fin] at h
    exact h
  have hterms : SystemBound 3 3 r (∑ t, coreFactor₀ (S.coreX r) t α *
      coreFactor₁ (S.coreX r) t β * coreFactor₂ (S.coreX r) t γ) := by
    have h := systemBound_sum_const (univ : Finset (Fin r))
      (f := fun t => coreFactor₀ (S.coreX r) t α * coreFactor₁ (S.coreX r) t β *
        coreFactor₂ (S.coreX r) t γ) fun t _ =>
      ((((hX (Sum.inr (Sum.inr (Sum.inr (t, Sum.inl α))))).mul
        (hX (Sum.inr (Sum.inr (Sum.inr (t, Sum.inr (Sum.inl β))))))).mul
          (hX (Sum.inr (Sum.inr (Sum.inr (t, Sum.inr (Sum.inr γ))))))).mono (d' := 3) (δ' := 3)
            (by omega) (by omega) le_rfl)
    rw [card_univ, Fintype.card_fin] at h
    simpa only [mul_one] using h
  exact hcore.sub hterms

/-- Every equation of the core system has degree at most `3` in the unknowns. -/
theorem coreSystem_totalDegree_le (s : Fin 2) (p : S.CorePosition) :
    (S.coreSystem r s p).totalDegree ≤ 3 :=
  (S.coreSystem_bound r s p).totalDegree_le

/-- Every coefficient of the core system has degree at most `3` in each core entry. -/
theorem coreSystem_degreeOf_coeff_le (s : Fin 2) (p : S.CorePosition) (α : S.CoreUnknown r →₀ ℕ)
    (i : S.CoreVar) : ((S.coreSystem r s p).coeff α).degreeOf i ≤ 3 :=
  (S.coreSystem_bound r s p).degreeOf_coeff_le α i

/-- The integer coefficients of each coefficient of the core system have absolute values summing
to at most `q (1 + n₀ + n₁ + n₂) + r`. -/
theorem coreSystem_l1Norm_coeff_le (s : Fin 2) (p : S.CorePosition) (α : S.CoreUnknown r →₀ ℕ) :
    Radix.l1Norm ((S.coreSystem r s p).coeff α) ≤ S.q * (1 + S.n 0 + S.n 1 + S.n 2) + r :=
  (S.coreSystem_bound r s p).l1Norm_coeff_le α

end Bounds

end Shape

/-! ## The explicit pair -/

namespace Explicit

/-- For the explicit pair and `26` terms, the core system has `144 + 144 + 169 + 26 · 37 = 1419`
unknowns. -/
theorem card_coreUnknown : Fintype.card (explicitShape.CoreUnknown 26) = 1419 := by
  rw [Shape.card_coreUnknown]
  rfl

/-- For the explicit pair, the core system has `12 · 12 · 13 = 1872` equations. -/
theorem card_corePosition : Fintype.card explicitShape.CorePosition = 1872 := by
  rw [Shape.card_corePosition]
  rfl

/-- For the explicit pair and `26` terms, the coefficient bound of the core system is
`53 · (1 + 12 + 12 + 13) + 26 = 2040`. -/
theorem coreSystem_height : explicitShape.q * (1 + explicitShape.n 0 + explicitShape.n 1 +
    explicitShape.n 2) + 26 = 2040 := rfl

end Explicit

end OpenTanuki.Additivity.ExplicitPair
