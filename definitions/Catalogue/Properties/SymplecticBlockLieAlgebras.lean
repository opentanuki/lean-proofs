import Catalogue.SymplecticBlockLieAlgebras
import Catalogue.Properties.Families.ModularLieAlgebras

/-! The properties of the symplectic Block Lie algebras `L(𝔽_p^{2m}, ω)` that the record O000217
asserts, for every prime `p`, every `m`, and every field `F` of characteristic `p`.

* The bracket is alternating (`isAnticommutative`).
* The bracket is a Lie bracket (`isLie`). The basis `e_α`, `α ∈ 𝔽_p^{2m} ∖ {0}`, is graded by the
  group `𝔽_p^{2m}`, with `[e_α, e_β] = ω(α, β) e_{α+β}`, and the vectors `α` of the basis elements
  are distinct (`vec_injective`) and are all the nonzero vectors (`exists_index`), using that every
  vector is the vector of digits of a number below `p^{2m}`. When `α + β = 0` there is no basis
  element `e_{α+β}`, but then `ω(α, β) = -ω(α, α) = 0`. The form `ω` is bilinear and alternating,
  so the Jacobi identity reduces to
  `ω(β, γ) ω(α, β + γ) = ω(α, β) ω(α + β, γ) + ω(α, γ) ω(β, α + γ)` (`omega_jacobi`). -/

namespace Catalogue

open OpenTanuki Properties

namespace SymplecticBlockLieAlgebras

variable {m p : ℕ}

/-- The bracket of `L(𝔽_p^{2m}, ω)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    IsAnticommutative (SymplecticBlockLieAlgebras m p F) :=
  mul_self m p F

/-- The form `ω` is additive in its second argument. -/
theorem omega_add_right (α β γ : Fin (2 * m) → ZMod p) :
    omega m p α (β + γ) = omega m p α β + omega m p α γ := by
  simp only [omega, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form `ω` is additive in its first argument. -/
theorem omega_add_left (α β γ : Fin (2 * m) → ZMod p) :
    omega m p (α + β) γ = omega m p α γ + omega m p β γ := by
  simp only [omega, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The identity of the weights that the Jacobi identity reduces to:
`ω(β, γ) ω(α, β + γ) = ω(α, β) ω(α + β, γ) + ω(α, γ) ω(β, α + γ)`. -/
theorem omega_jacobi (α β γ : Fin (2 * m) → ZMod p) :
    omega m p β γ * omega m p α (β + γ) =
      omega m p α β * omega m p (α + β) γ + omega m p α γ * omega m p β (α + γ) := by
  rw [omega_add_right, omega_add_left, omega_add_right, omega_swap m p α β]
  ring

/-- Distinct basis elements have distinct vectors. -/
theorem vec_injective [Fact p.Prime] :
    Function.Injective (fun a : Fin (p ^ (2 * m) - 1) => vec m p a) := by
  intro a b h
  have hp : 0 < p ^ (2 * m) := pow_pos (Fact.out : p.Prime).pos _
  have := cast_digitsVec_injective (b := p) (2 * m) (t := a + 1) (t' := b + 1) (by omega)
    (by omega) (fun i => congrFun h i)
  exact Fin.ext (by omega)

/-- Every nonzero vector is the vector of a basis element. -/
theorem exists_index [Fact p.Prime] (y : Fin (2 * m) → ZMod p) (hy : y ≠ 0) :
    ∃ a : Fin (p ^ (2 * m) - 1), vec m p a = y := by
  obtain ⟨t, ht, hty⟩ := exists_cast_digitsVec_eq (b := p) (2 * m) y
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hy
    funext i
    rw [← hty i]
    simp [digitsVec]
  refine ⟨⟨t - 1, by omega⟩, funext fun i => ?_⟩
  simp only [vec, show t - 1 + 1 = t by omega]
  exact hty i

/-- The bracket of `L(𝔽_p^{2m}, ω)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (x y z : SymplecticBlockLieAlgebras m p F) : x * (y * z) = x * y * z + y * (x * z) := by
  refine StructAlg.leibniz_of_group_graded (fun a : Fin (p ^ (2 * m) - 1) => vec m p a)
    vec_injective (fun α β => ZMod.castHom (dvd_refl p) F (omega m p α β)) (fun i j k => rfl)
    (fun i j k l _ => ?_) x y z
  -- a weight `ω(α, β)` vanishes when no basis element has the vector `α + β`
  have hz : ∀ α β : Fin (2 * m) → ZMod p,
      ¬ (∃ n : Fin (p ^ (2 * m) - 1), vec m p n = α + β) →
        ZMod.castHom (dvd_refl p) F (omega m p α β) = 0 := by
    intro α β h
    by_cases hab : α + β = 0
    · have h0 : omega m p α (-α) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Pi.neg_apply, Pi.neg_apply]; ring
      rw [eq_neg_of_add_eq_zero_right hab, h0, map_zero]
    · exact absurd (exists_index _ hab) h
  rw [ite_mul_of_not (hz _ _), ite_mul_of_not (hz _ _), ite_mul_of_not (hz _ _), ← map_mul,
    ← map_mul, ← map_mul, ← map_add, omega_jacobi]

/-- The bracket of `L(𝔽_p^{2m}, ω)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity
holds. -/
theorem isLie (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    IsLie (SymplecticBlockLieAlgebras m p F) :=
  isLie_of_leibniz (mul_self m p F) (leibniz m p F)

end SymplecticBlockLieAlgebras

end Catalogue
