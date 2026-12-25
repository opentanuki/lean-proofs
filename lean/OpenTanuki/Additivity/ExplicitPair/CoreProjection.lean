import OpenTanuki.Additivity.ExplicitPair.GenericCore
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates
import OpenTanuki.Tensor.ProjectionTest

/-!
# The explicit pair: the projection test for modified cores with generic entries

Fix a side `s`, write `x_{ih}` for the core factors of side `s` and `y_{ih}` for those of the
opposite side, and let `L_0`, `L_1`, `L_2` be maps of the base spaces of the three modes. The
modified core of side `s` is the modified sum
`∑ h, (x_{0h} ⊗ x_{1h} ⊗ x_{2h} + L_0 y_{0h} ⊗ x_{1h} ⊗ x_{2h} + x_{0h} ⊗ L_1 y_{1h} ⊗ x_{2h} +
x_{0h} ⊗ x_{1h} ⊗ L_2 y_{2h})`. With generic core entries, the coordinates of the `x_{ih}` and the
`y_{ih}` are distinct variables, hence together algebraically independent over `ℚ`. So the
projection test applies to every modified core over the algebraic closure `F` of `ℚ(z)`.

Write `p_i` for the rank of `L_i` and put `D := ∑ i, p_i (2 n_i - p_i)`, where
`n = (12, 12, 13)`. The test needs a lower bound `J` for the Jacobian rank of the generic sum of
`h'` pure tensors in the projected format `b_i := n_i - d`, together with `D < (d + 1)(w + 1)` and
`26 (b_0 + b_1 + b_2 - 2) + w (b_0 + b_1 + b_2) < J` for `h' + w = 53`. Three certified binary
Jacobian ranks supply `J`.

- With `d = 0` and `w = 0`, which forces `D = 0`, the rank `1851` in format `12 × 12 × 13` with
  `53` terms gives the bound for the core itself: `26 · 35 = 910 < 1851`.
- With `d = 1` and `w = 11`, which allows `D ≤ 23`, the rank `1344` in format `11 × 11 × 12` with
  `42` terms gives `26 · 32 + 11 · 34 = 1206 < 1344`.
- With `d = 1` and `w = 12`, which allows `D ≤ 25`, the rank `1312` in format `11 × 11 × 12` with
  `41` terms gives `26 · 32 + 12 · 34 = 1240 < 1312`.

A map of rank `p ≥ 1` costs at least `2 n - 1 ≥ 23`, and two maps of rank one already cost `46`.
So the condition `D ≤ 25` holds exactly when the ranks of the three maps sum to at most one. Hence
every generic modified core whose maps have total rank at most one has rank at least `27` over `F`.
This proves the generic form of assertion 1 for these four rank profiles. The other profiles need
the further tests on restricted tangents, strips and widths.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix MvPolynomial

namespace Params

variable {S : Shape} {R : Type*} [CommRing R]

/-- The three maps `L_0`, `L_1`, `L_2` of a modified core as one family indexed by the modes. -/
def modeMaps (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R)
    (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R) (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    (i : Fin 3) → Matrix (Fin (S.n i)) (Fin (S.n i)) R
  | 0 => L₀
  | 1 => L₁
  | 2 => L₂

/-- A modified core is a modified sum. The modified core of side `s` with maps `L_i` is the
modified sum of the core factors of side `s`, the core factors of the opposite side and the maps
`L_i`. -/
theorem modifiedCore_eq_modifiedSum (P : Params S R) (s : Fin 2)
    (L₀ : Matrix (Fin (S.n 0)) (Fin (S.n 0)) R) (L₁ : Matrix (Fin (S.n 1)) (Fin (S.n 1)) R)
    (L₂ : Matrix (Fin (S.n 2)) (Fin (S.n 2)) R) :
    P.modifiedCore s L₀ L₁ L₂ = modifiedSum (P.x s) (P.x (opp s)) (modeMaps L₀ L₁ L₂) := by
  rw [modifiedCore_eq_sum]
  rfl

end Params

namespace Explicit

/-- The generic core factors of the two sides are together algebraically independent over `ℚ`:
the coordinates of the factors of side `s`, followed by those of the opposite side, are distinct
variables. -/
theorem algebraicIndependent_sides (s : Fin 2) :
    AlgebraicIndependent ℚ (Sum.elim
      (factorCoords (genericParams.x s 0) (genericParams.x s 1) (genericParams.x s 2))
      (factorCoords (genericParams.x (opp s) 0) (genericParams.x (opp s) 1)
        (genericParams.x (opp s) 2))) := by
  let ι : FactorCoord (explicitShape.n 0) (explicitShape.n 1) (explicitShape.n 2) explicitShape.q ⊕
      FactorCoord (explicitShape.n 0) (explicitShape.n 1) (explicitShape.n 2) explicitShape.q →
      explicitShape.CoreVar
    | Sum.inl (h, Sum.inl c) => ⟨s, 0, h, c⟩
    | Sum.inl (h, Sum.inr (Sum.inl c)) => ⟨s, 1, h, c⟩
    | Sum.inl (h, Sum.inr (Sum.inr c)) => ⟨s, 2, h, c⟩
    | Sum.inr (h, Sum.inl c) => ⟨opp s, 0, h, c⟩
    | Sum.inr (h, Sum.inr (Sum.inl c)) => ⟨opp s, 1, h, c⟩
    | Sum.inr (h, Sum.inr (Sum.inr c)) => ⟨opp s, 2, h, c⟩
  have hs : s ≠ opp s := by fin_cases s <;> decide
  have hι : Function.Injective ι := by
    rintro (⟨h, c | c | c⟩ | ⟨h, c | c | c⟩) (⟨h', c' | c' | c'⟩ | ⟨h', c' | c' | c'⟩) e <;>
      simp [ι] at e ⊢ <;> grind
  have := algebraicIndependent_genericParams.comp ι hι
  convert this using 1
  funext j
  rcases j with (⟨h, c | c | c⟩ | ⟨h, c | c | c⟩) <;> rfl

/-- The projection test for the generic modified cores. Let `L_i` be maps over the algebraic
closure `F` of `ℚ(z)` of ranks at most `p_i ≤ n_i`, where `n = (12, 12, 13)`. Let
`b_i + d = n_i`, let `h' + w = 53` with `∑ i, p_i (2 n_i - p_i) < (d + 1)(w + 1)`, and suppose
the Jacobian matrix of the generic sum of `h'` pure tensors in format `b_0 × b_1 × b_2`, evaluated
at some point over some field, has rank at least `J`. If
`r (b_0 + b_1 + b_2 - 2) + w (b_0 + b_1 + b_2) < J`, then the generic modified core of either side
with maps `L_i` has rank greater than `r` over `F`. -/
theorem lt_tensorRank_genericModifiedCore_of_projection_test (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField) (p : Fin 3 → ℕ)
    (hp : ∀ i, (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank ≤ p i)
    (hpn : ∀ i, p i ≤ explicitShape.n i) (b : Fin 3 → ℕ) (d : ℕ)
    (hb : ∀ i, b i + d = explicitShape.n i) (h' w : ℕ) (hq : h' + w = 53)
    (hD : ∑ i, p i * (explicitShape.n i + explicitShape.n i - p i) < (d + 1) * (w + 1))
    {S : Type*} [Field S] (z : FactorCoord (b 0) (b 1) (b 2) h' → S) {J : ℕ}
    (hJ : J ≤ ((jacobianMatrix (genericEntries S (b 0) (b 1) (b 2) h')).map (eval z)).rank)
    {r : ℕ} (htest : r * (b 0 + b 1 + b 2 - 2) + w * (b 0 + b 1 + b 2) < J) :
    r < tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  have e : genericModifiedCore s L₀ L₁ L₂ = modifiedSum (genericParams.x s)
      (genericParams.x (opp s)) (Params.modeMaps L₀ L₁ L₂) :=
    Params.modifiedCore_eq_modifiedSum genericParams s L₀ L₁ L₂
  exact lt_of_lt_of_eq (lt_tensorRank_modifiedSum_of_projection_test (K₀ := ℚ) _ _ _
    (algebraicIndependent_sides s) p hp hpn b d hb h' w hq hD z hJ htest)
    (congrArg tensorRank e.symm)

/-- The generic core has rank at least `27`. With all maps zero, the modified core of either side
with generic core entries is the core itself, and the projection test with `d = 0` and `w = 0`
and the certified Jacobian rank `1851` in format `12 × 12 × 13` gives rank at least `27` over the
algebraic closure `F` of `ℚ(z)`. -/
theorem le_tensorRank_genericModifiedCore_zero (s : Fin 2) :
    27 ≤ tensorRank (genericModifiedCore s 0 0 0) :=
  lt_tensorRank_genericModifiedCore_of_projection_test s 0 0 0 0
    (fun i => by fin_cases i <;> exact (Matrix.rank_zero (R := GenericField)).le)
    (fun i => by simp) ![12, 12, 13] 0 (fun i => by fin_cases i <;> rfl) 53 0 rfl (by simp)
    jacobianPoint le_rank_jacobian_12_12_13 (r := 26) (by norm_num)

/-- The cost of the maps `L_i` is `∑ i, p_i (n_i + n_i - p_i)`, where `p_i` is the rank of `L_i`
and `n = (12, 12, 13)`. -/
theorem sum_modeMaps_cost (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField) :
    ∑ i, (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank *
        (explicitShape.n i + explicitShape.n i -
          (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank) =
      L₀.rank * (24 - L₀.rank) + L₁.rank * (24 - L₁.rank) + L₂.rank * (26 - L₂.rank) := by
  rw [Fin.sum_univ_three]
  rfl

/-- The projection test with the certified rank `1344`. Let `p_i` be the rank of `L_i` over the
algebraic closure `F` of `ℚ(z)`. If `p_0 (24 - p_0) + p_1 (24 - p_1) + p_2 (26 - p_2) ≤ 23`, then
the generic modified core of either side with maps `L_i` has rank at least `27` over `F`. This is
the test with `d = 1` and `w = 11` and the Jacobian rank `1344` of the generic sum of `42` pure
tensors in format `11 × 11 × 12`. -/
theorem le_tensorRank_genericModifiedCore_of_cost_le_23 (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (hcost : L₀.rank * (24 - L₀.rank) + L₁.rank * (24 - L₁.rank) + L₂.rank * (26 - L₂.rank) ≤
      23) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) :=
  lt_tensorRank_genericModifiedCore_of_projection_test s L₀ L₁ L₂
    (fun i => (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank) (fun _ => le_rfl)
    (fun i => Matrix.rank_le_height _) ![11, 11, 12] 1 (fun i => by fin_cases i <;> rfl) 42 11 rfl
    (by rw [sum_modeMaps_cost]; omega) jacobianPoint le_rank_jacobian_11_11_12_terms42 (r := 26)
    (by norm_num)

/-- The projection test with the certified rank `1312`. Let `p_i` be the rank of `L_i` over the
algebraic closure `F` of `ℚ(z)`. If `p_0 (24 - p_0) + p_1 (24 - p_1) + p_2 (26 - p_2) ≤ 25`, then
the generic modified core of either side with maps `L_i` has rank at least `27` over `F`. This is
the test with `d = 1` and `w = 12` and the Jacobian rank `1312` of the generic sum of `41` pure
tensors in format `11 × 11 × 12`. -/
theorem le_tensorRank_genericModifiedCore_of_cost_le_25 (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (hcost : L₀.rank * (24 - L₀.rank) + L₁.rank * (24 - L₁.rank) + L₂.rank * (26 - L₂.rank) ≤
      25) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) :=
  lt_tensorRank_genericModifiedCore_of_projection_test s L₀ L₁ L₂
    (fun i => (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank) (fun _ => le_rfl)
    (fun i => Matrix.rank_le_height _) ![11, 11, 12] 1 (fun i => by fin_cases i <;> rfl) 41 12 rfl
    (by rw [sum_modeMaps_cost]; omega) jacobianPoint le_rank_jacobian_11_11_12_terms41 (r := 26)
    (by norm_num)

/-- Generic modified cores whose maps have total rank at most one. Let `L_0`, `L_1`, `L_2` be maps
over the algebraic closure `F` of `ℚ(z)` whose ranks sum to at most one. Then the generic modified
core of either side with maps `L_i` has rank at least `27` over `F`. This covers the rank profiles
`(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`. -/
theorem le_tensorRank_genericModifiedCore_of_rank_add_le_one (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField) (hrk : L₀.rank + L₁.rank + L₂.rank ≤ 1) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  refine le_tensorRank_genericModifiedCore_of_cost_le_25 s L₀ L₁ L₂ ?_
  generalize L₀.rank = a at *
  generalize L₁.rank = b at *
  generalize L₂.rank = c at *
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

end Explicit

end OpenTanuki.Additivity.ExplicitPair
