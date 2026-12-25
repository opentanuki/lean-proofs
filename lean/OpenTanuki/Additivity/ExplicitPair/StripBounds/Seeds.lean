import OpenTanuki.Additivity.ExplicitPair.StripBounds.Tangent
import OpenTanuki.Additivity.ExplicitPair.StripBounds.Generic
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates

/-!
# Strip bounds: seeds from Jacobian ranks

A seed of the strip recurrence starts the bound at a box from a Jacobian rank. Let `K ⊆ L` be
fields of characteristic zero such that `L` has finite transcendence degree over `K`, and let
the entries of `∑_h u_h ⊗ v_h ⊗ w_h`, in raw widths `(n₀, n₁, n₂)`, have transcendence degree at
least `J` over `K`. Then the tangent space at the sum has dimension at least `J`, and projecting
the three factors by matrices of full row rank to widths `(m₀, m₁, m₂)` leaves a tangent space of
dimension at least `J + m₀ m₁ m₂ - n₀ n₁ n₂` (`seed_le_finrank_cpTangent`).

With the certified Jacobian ranks this gives two kinds of seeds.

* The projected tangent seed (`tangentSeed_le_finrank_cpTangent`). Let `P_i` be matrices of
  size `f_i × n_i` and full row rank over the algebraic closure `F` of `ℚ(z)`, for instance
  quotients by the images of the maps `L_i`. The core factors of either side have independent
  coordinates and `J((12, 12, 13), 53) ≥ 1851`, so the tangent space at the projected core
  `∑_h P₀ x_{0h} ⊗ P₁ x_{1h} ⊗ P₂ x_{2h}` has dimension at least
  `1851 + f₀ f₁ f₂ - 12 · 12 · 13`.
* Raw seeds (`rawSeed_8_11_25_le_finrank_cpTangent`, `rawSeed_10_10_22_le_finrank_cpTangent`).
  For factors with independent coordinates in the raw formats `8 × 11 × 25` and `10 × 10 × 22`,
  projections of full row rank to widths `(m₀, m₁, m₂)` leave tangent spaces of dimension at
  least `2200 + m₀ m₁ m₂ - 8 · 11 · 25` and `2116 + m₀ m₁ m₂ - 10 · 10 · 22`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki

variable {L : Type*} [Field L]

/-- The seed from a transcendence-degree bound. Let `K ⊆ L` be fields of characteristic zero such
that `L` has finite transcendence degree over `K`, and let the entries of
`∑_h u_h ⊗ v_h ⊗ w_h` in raw widths `(n₀, n₁, n₂)` have transcendence degree at least `J` over
`K`. Let `P`, `Q` and `R` be matrices of full row rank with `m₀`, `m₁` and `m₂` rows. Then the
tangent space at the projected factors has dimension at least `J + m₀ m₁ m₂ - n₀ n₁ n₂`. -/
theorem seed_le_finrank_cpTangent {K : Type*} [Field K] [CharZero K] [Algebra K L]
    [FinTrdeg K L] {q n₀ n₁ n₂ m₀ m₁ m₂ : ℕ} (u : Fin q → Fin n₀ → L)
    (v : Fin q → Fin n₁ → L) (w : Fin q → Fin n₂ → L) (P : Matrix (Fin m₀) (Fin n₀) L)
    (Q : Matrix (Fin m₁) (Fin n₁) L) (R : Matrix (Fin m₂) (Fin n₂) L) (hP : m₀ ≤ P.rank)
    (hQ : m₁ ≤ Q.rank) (hR : m₂ ≤ R.rank) (J : ℕ)
    (hJ : (J : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K
      (Tensor.entrySet (∑ h, Tensor.pure (u h) (v h) (w h))))) :
    J + m₀ * m₁ * m₂ - n₀ * n₁ * n₂ ≤
      finrank L (cpTangent (fun h => P *ᵥ u h) (fun h => Q *ᵥ v h) (fun h => R *ᵥ w h)) := by
  have h1 : J ≤ finrank L (cpTangent u v w) :=
    Nat.cast_le.mp (hJ.trans (trdeg_entrySet_le_finrank_cpTangent u v w))
  have h2 := finrank_cpTangent_le_add u v w P Q R hP hQ hR
  have hm₀ : m₀ ≤ n₀ := hP.trans ((Matrix.rank_le_width P).trans (by simp))
  have hm₁ : m₁ ≤ n₁ := hQ.trans ((Matrix.rank_le_width Q).trans (by simp))
  have hm₂ : m₂ ≤ n₂ := hR.trans ((Matrix.rank_le_width R).trans (by simp))
  have : m₀ * m₁ * m₂ ≤ n₀ * n₁ * n₂ := Nat.mul_le_mul (Nat.mul_le_mul hm₀ hm₁) hm₂
  omega

/-- The coordinates of the three core factors of side `s`, over all `53` terms, are
algebraically independent over `ℚ`. -/
theorem algebraicIndependent_coreFactors (s : Fin 2) :
    AlgebraicIndependent ℚ (factorCoords (m := 12) (n := 12) (k := 13) (h := 53)
      (fun h => Explicit.genericParams.x s 0 h) (fun h => Explicit.genericParams.x s 1 h)
      (fun h => Explicit.genericParams.x s 2 h)) := by
  let f : FactorCoord 12 12 13 53 → explicitShape.CoreVar
    | (h, Sum.inl d) => ⟨s, 0, h, d⟩
    | (h, Sum.inr (Sum.inl d)) => ⟨s, 1, h, d⟩
    | (h, Sum.inr (Sum.inr d)) => ⟨s, 2, h, d⟩
  have hf : Function.Injective f := by
    rintro ⟨h, d | d | d⟩ ⟨h', d' | d' | d'⟩ e <;>
      simp only [f, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e <;>
      first
        | (have h1 : h = h' := congrArg Prod.fst e
           have h2 : d = d' := congrArg Prod.snd e
           subst h1 h2
           rfl)
        | exact absurd e.1 (by decide)
  have hfun : factorCoords (m := 12) (n := 12) (k := 13) (h := 53)
      (fun h => Explicit.genericParams.x s 0 h) (fun h => Explicit.genericParams.x s 1 h)
      (fun h => Explicit.genericParams.x s 2 h) =
        (fun v : explicitShape.CoreVar =>
          Explicit.genericParams.x v.1 v.2.1 v.2.2.1 v.2.2.2) ∘ f := by
    funext c
    rcases c with ⟨h, d | d | d⟩ <;> rfl
  rw [hfun]
  exact Explicit.algebraicIndependent_genericParams.comp f hf

/-- The projected tangent seed. Let `P₀`, `P₁` and `P₂` be matrices over the algebraic closure
`F` of `ℚ(z)` of sizes `f₀ × 12`, `f₁ × 12` and `f₂ × 13` and full row rank. Then the tangent
space at the projected core `∑_h P₀ x_{0h} ⊗ P₁ x_{1h} ⊗ P₂ x_{2h}` of either side has dimension
at least `1851 + f₀ f₁ f₂ - 12 · 12 · 13`. -/
theorem tangentSeed_le_finrank_cpTangent (s : Fin 2) {f₀ f₁ f₂ : ℕ}
    (P₀ : Matrix (Fin f₀) (Fin 12) Explicit.GenericField)
    (P₁ : Matrix (Fin f₁) (Fin 12) Explicit.GenericField)
    (P₂ : Matrix (Fin f₂) (Fin 13) Explicit.GenericField) (h₀ : f₀ ≤ P₀.rank) (h₁ : f₁ ≤ P₁.rank)
    (h₂ : f₂ ≤ P₂.rank) :
    1851 + f₀ * f₁ * f₂ - 12 * 12 * 13 ≤
      finrank Explicit.GenericField (cpTangent
        (fun h : Fin 53 => P₀ *ᵥ (Explicit.genericParams.x s 0 h : Vec 12 _))
        (fun h : Fin 53 => P₁ *ᵥ (Explicit.genericParams.x s 1 h : Vec 12 _))
        (fun h : Fin 53 => P₂ *ᵥ (Explicit.genericParams.x s 2 h : Vec 13 _))) :=
  haveI := finTrdeg_genericField
  seed_le_finrank_cpTangent (K := ℚ) _ _ _ P₀ P₁ P₂ h₀ h₁ h₂ 1851
    (le_trdeg_entrySet_12_12_13 (algebraicIndependent_coreFactors s))

/-- The raw seed of format `8 × 11 × 25`. Let `K ⊆ L` be fields of characteristic zero such that
`L` has finite transcendence degree over `K`, and let the factors of `53` terms in format
`8 × 11 × 25` have coordinates algebraically independent over `K`. Projecting them by matrices of
full row rank to widths `(m₀, m₁, m₂)` leaves a tangent space of dimension at least
`2200 + m₀ m₁ m₂ - 8 · 11 · 25`. -/
theorem rawSeed_8_11_25_le_finrank_cpTangent {K : Type*} [Field K] [CharZero K] [Algebra K L]
    [FinTrdeg K L] {m₀ m₁ m₂ : ℕ} (a : Fin 53 → Vec 8 L) (b : Fin 53 → Vec 11 L)
    (c : Fin 53 → Vec 25 L) (hx : AlgebraicIndependent K (factorCoords a b c))
    (P : Matrix (Fin m₀) (Fin 8) L) (Q : Matrix (Fin m₁) (Fin 11) L)
    (R : Matrix (Fin m₂) (Fin 25) L) (hP : m₀ ≤ P.rank) (hQ : m₁ ≤ Q.rank) (hR : m₂ ≤ R.rank) :
    2200 + m₀ * m₁ * m₂ - 8 * 11 * 25 ≤
      finrank L (cpTangent (fun h => P *ᵥ a h) (fun h => Q *ᵥ b h) (fun h => R *ᵥ c h)) :=
  seed_le_finrank_cpTangent a b c P Q R hP hQ hR 2200 (le_trdeg_entrySet_8_11_25 hx)

/-- The raw seed of format `10 × 10 × 22`. Let `K ⊆ L` be fields of characteristic zero such that
`L` has finite transcendence degree over `K`, and let the factors of `53` terms in format
`10 × 10 × 22` have coordinates algebraically independent over `K`. Projecting them by matrices
of full row rank to widths `(m₀, m₁, m₂)` leaves a tangent space of dimension at least
`2116 + m₀ m₁ m₂ - 10 · 10 · 22`. -/
theorem rawSeed_10_10_22_le_finrank_cpTangent {K : Type*} [Field K] [CharZero K] [Algebra K L]
    [FinTrdeg K L] {m₀ m₁ m₂ : ℕ} (a : Fin 53 → Vec 10 L) (b : Fin 53 → Vec 10 L)
    (c : Fin 53 → Vec 22 L) (hx : AlgebraicIndependent K (factorCoords a b c))
    (P : Matrix (Fin m₀) (Fin 10) L) (Q : Matrix (Fin m₁) (Fin 10) L)
    (R : Matrix (Fin m₂) (Fin 22) L) (hP : m₀ ≤ P.rank) (hQ : m₁ ≤ Q.rank) (hR : m₂ ≤ R.rank) :
    2116 + m₀ * m₁ * m₂ - 10 * 10 * 22 ≤
      finrank L (cpTangent (fun h => P *ᵥ a h) (fun h => Q *ᵥ b h) (fun h => R *ᵥ c h)) :=
  seed_le_finrank_cpTangent a b c P Q R hP hQ hR 2116 (le_trdeg_entrySet_10_10_22 hx)

end OpenTanuki.Additivity.ExplicitPair.StripBound
