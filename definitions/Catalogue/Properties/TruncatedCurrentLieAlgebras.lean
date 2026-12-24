import Catalogue.TruncatedCurrentLieAlgebras
import Catalogue.Properties.Support.Lie

/-! Properties of the truncated current Lie algebras `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` that the record O000203
asserts, for the Cartan types whose structure constants are checked in Lean, those whose brackets
pass the computational check `SplitSimpleLie.lieCheck`: `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`,
and `G_2`.

* For such a type and every `ℓ`, the bracket is a Lie bracket (`isLie_of_lieCheck`, `isLie`) and is
  alternating (`isAnticommutative_of_lieCheck`, `isAnticommutative`).
* For such a type and `ℓ ≥ 2`, the elements with coordinates only along the `b_i ⊗ t^{ℓ-1}` form an
  ideal (`topIdeal`) other than `0` and the whole algebra, so the algebra is not simple
  (`not_isSimpleLie_of_lieCheck`), for the Lie algebra structure that the check gives, which is
  the structure of the definition's instances (`not_isSimpleLie_A1`, …). -/

namespace Catalogue

open OpenTanuki Properties SplitSimpleLieAlgebras

namespace TruncatedCurrentLieAlgebras

/-- For a Cartan type whose brackets pass the check of the Lie identities, the bracket of
`𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is a Lie bracket. -/
theorem isLie_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : IsLie (TruncatedCurrentLieAlgebras t ℓ F) :=
  isLie_of_leibniz (mul_self_of_lieCheck h) (leibniz_of_lieCheck h)

/-- For a Cartan type whose brackets pass the check of the Lie identities, the bracket of
`𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is alternating. -/
theorem isAnticommutative_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : IsAnticommutative (TruncatedCurrentLieAlgebras t ℓ F) :=
  mul_self_of_lieCheck h

/-- The brackets of the types `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2` pass the check. -/
private theorem lieCheck_small (t : CartanType)
    (ht : t = .A 1 ∨ t = .A 2 ∨ t = .A 3 ∨ t = .B 2 ∨ t = .B 3 ∨ t = .C 3 ∨ t = .G2) :
    SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lieCheck_A1, lieCheck_A2, lieCheck_A3, lieCheck_B2, lieCheck_B3, lieCheck_C3,
    lieCheck_G2]

/-- For the Cartan types `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`, every `ℓ`, and every
field of characteristic zero, the bracket of `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is a Lie bracket. -/
theorem isLie (t : CartanType)
    (ht : t = .A 1 ∨ t = .A 2 ∨ t = .A 3 ∨ t = .B 2 ∨ t = .B 3 ∨ t = .C 3 ∨ t = .G2)
    (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] : IsLie (TruncatedCurrentLieAlgebras t ℓ F) :=
  isLie_of_lieCheck (lieCheck_small t ht) ℓ F

/-- For the Cartan types `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`, every `ℓ`, and every
field of characteristic zero, the bracket of `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is alternating. -/
theorem isAnticommutative (t : CartanType)
    (ht : t = .A 1 ∨ t = .A 2 ∨ t = .A 3 ∨ t = .B 2 ∨ t = .B 3 ∨ t = .C 3 ∨ t = .G2)
    (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    IsAnticommutative (TruncatedCurrentLieAlgebras t ℓ F) :=
  isAnticommutative_of_lieCheck (lieCheck_small t ht) ℓ F

/-- The Lie ring structure that the check gives, the one of the definition's instances. -/
abbrev lieRingOf {t : CartanType} (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true)
    (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] : LieRing (TruncatedCurrentLieAlgebras t ℓ F) :=
  StructAlg.lieRing (mul_self_of_lieCheck h) (leibniz_of_lieCheck h)

/-- The Lie algebra structure that the check gives, the one of the definition's instances. -/
abbrev lieAlgebraOf {t : CartanType} (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true)
    (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    @LieAlgebra F (TruncatedCurrentLieAlgebras t ℓ F) _ (lieRingOf h ℓ F) :=
  StructAlg.lieAlgebra (mul_self_of_lieCheck h) (leibniz_of_lieCheck h)

/-- Every Cartan type has positive dimension. -/
private theorem dim_pos (t : CartanType) : 0 < dim t := by
  unfold dim
  have : 1 ≤ t.rank := by cases t <;> simp only [CartanType.rank] <;> omega
  omega

/-- The elements whose coordinates vanish off the `b_i ⊗ t^{ℓ-1}`: an ideal. -/
def topIdeal {t : CartanType} (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true)
    (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    @LieIdeal F (TruncatedCurrentLieAlgebras t ℓ F) _ (lieRingOf h ℓ F) (lieAlgebraOf h ℓ F) :=
  letI := lieRingOf h ℓ F
  letI := lieAlgebraOf h ℓ F
  { carrier := {x | ∀ c, ((finProdFinEquiv.symm c).1 : ℕ) + 1 < ℓ → x c = 0}
    add_mem' := fun hx hy c hc => by
      simp only [StructAlg.add_apply, hx c hc, hy c hc, add_zero]
    zero_mem' := fun c _ => rfl
    smul_mem' := fun r x hx c hc => by
      simp only [StructAlg.smul_apply, hx c hc, mul_zero]
    lie_mem := fun {y x} hx c hc => by
      show (y * x) c = 0
      rw [StructAlg.mul_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : ((finProdFinEquiv.symm b).1 : ℕ) + 1 < ℓ
      · rw [hx b hb, mul_zero]
      · have hT : tensor t ℓ F a b c = 0 := by
          simp only [tensor, currentTensor]
          rw [ite_eq_right]
          intro hsum
          omega
        rw [hT, zero_mul, zero_mul] }

/-- For a Cartan type whose brackets pass the check of the Lie identities and `ℓ ≥ 2`,
`𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is not simple, for the Lie algebra structure that the check gives: the
elements with coordinates only along the `b_i ⊗ t^{ℓ-1}` form an ideal other than `0` and the whole
algebra. -/
theorem not_isSimpleLie_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (F : Type*) [Field F] [CharZero F] :
    ¬ @IsSimpleLie F (TruncatedCurrentLieAlgebras t ℓ F) _ (lieRingOf h ℓ F)
      (lieAlgebraOf h ℓ F) := by
  let _ := lieRingOf h ℓ F
  let _ := lieAlgebraOf h ℓ F
  have hd := dim_pos t
  refine not_isSimpleLie_of_ideal (topIdeal h ℓ F) (fun hbot => ?_) (fun htop => ?_)
  · -- the basis element `b_1 ⊗ t^{ℓ-1}` is a nonzero element of the ideal
    set a := finProdFinEquiv ((⟨ℓ - 1, by omega⟩ : Fin ℓ), (⟨0, hd⟩ : Fin (dim t)))
    have hmem : basis t ℓ F a ∈ topIdeal h ℓ F := by
      intro c hc
      simp only [basis, StructAlg.basis_apply]
      refine ite_eq_right fun hac => ?_
      rw [← hac, Equiv.symm_apply_apply] at hc
      simp at hc
      omega
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (basis t ℓ F).ne_zero a hmem
  · -- the basis element `b_1 ⊗ t^0` is not in the ideal
    set a := finProdFinEquiv ((⟨0, by omega⟩ : Fin ℓ), (⟨0, hd⟩ : Fin (dim t)))
    have hmem : basis t ℓ F a ∈ topIdeal h ℓ F := htop ▸ LieSubmodule.mem_top _
    have := (show ∀ c, ((finProdFinEquiv.symm c).1 : ℕ) + 1 < ℓ → basis t ℓ F a c = 0 from hmem)
      a (by rw [Equiv.symm_apply_apply]; simp; omega)
    simp [basis, StructAlg.basis_apply] at this

/-- For `ℓ ≥ 2`, `𝔤_{A_1}(F) ⊗ F[t]/(t^ℓ)` is not simple. -/
theorem not_isSimpleLie_A1 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : Type*) [Field F] [CharZero F] :
    ¬ IsSimpleLie F (TruncatedCurrentLieAlgebras (.A 1) ℓ F) :=
  not_isSimpleLie_of_lieCheck lieCheck_A1 ℓ hℓ F

end TruncatedCurrentLieAlgebras

end Catalogue
