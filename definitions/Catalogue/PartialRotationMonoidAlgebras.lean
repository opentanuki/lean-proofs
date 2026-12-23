import Catalogue.Support.Combinatorial

/-! The partial rotation monoid algebras and their maps: O000290 (Partial rotation monoid algebras),
M000540 (Multiplication of the partial rotation monoid algebras), M000879 (Partial rotation monoid
algebra squaring), M000880 (Partial rotation monoid algebra commutator), and M000914 (Partial
rotation monoid algebra anti-involution).

The residue `x` of `ℤ/n`, for `0 ≤ x < n`, is the point `x + 1` of `{1, …, n}`, so that a partial
bijection `σ` of `ℤ/n` is written as the word whose entry at position `x` is `σ(x) + 1`, or `0` when
`x` is not in the domain. The monoid `PRot_n` is the `ListMonoid` of the words of the restrictions
of the rotations `ρ^j : x ↦ x + j` under composition `pmul`. The algebra `F[PRot_n]` is Mathlib's
`MonoidAlgebra` of this monoid, with the basis `e_σ` in the lexicographic order of these words,
where `0` comes first, as in the record. The number of elements is proved to be `n 2^n - n + 1` for
`n ≤ 4` (`length_elems`), not in general. The record asks for a positive `n`, which is the instance
`NeZero n`. -/

namespace Catalogue

open OpenTanuki Module

namespace PartialRotationMonoidAlgebras

/-- The condition that a partial map of `ℤ/n` written as a word is the restriction of a rotation
`ρ^j : x ↦ x + j` for some `0 ≤ j < n`: every entry at a position `x` is `0` or
`(x + j) mod n + 1`. -/
def IsRotation (n : ℕ) (f : List ℕ) : Bool :=
  (List.range n).any fun j =>
    (List.range n).all fun x => decide (f.getD x 0 = 0 ∨ f.getD x 0 = (x + j) % n + 1)

/-- Composites of restrictions of rotations are restrictions of rotations,
`ρ^j|_D ∘ ρ^k|_E ⊆ ρ^(j + k)`. -/
theorem isRotation_pmul {n : ℕ} (f g : List ℕ) (_ : f.length = n) (_ : ∀ v ∈ f, v ≤ n)
    (_ : g.length = n) (_ : ∀ v ∈ g, v ≤ n) (hf : IsRotation n f = true)
    (hg : IsRotation n g = true) : IsRotation n (pmul f g) = true := by
  simp only [IsRotation, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hf hg ⊢
  obtain ⟨j, hj, hfj⟩ := hf
  obtain ⟨k, hk, hgk⟩ := hg
  refine ⟨(j + k) % n, Nat.mod_lt _ (by omega), fun x hx => ?_⟩
  rw [getD_pmul]
  rcases hgk x hx with h | h
  · exact Or.inl (by rw [h]; rfl)
  · rw [h]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases hfj ((x + k) % n) (Nat.mod_lt _ (by omega)) with h' | h'
    · exact Or.inl h'
    · refine Or.inr (h'.trans ?_)
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm k j]

/-- The identity is the restriction of `ρ^0` to `ℤ/n`. -/
theorem isRotation_pid (n : ℕ) [NeZero n] : IsRotation n (pid n) = true := by
  simp only [IsRotation, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨0, Nat.pos_of_ne_zero (NeZero.ne n), fun x hx => Or.inr ?_⟩
  rw [getD_pid hx]
  simp [Nat.mod_eq_of_lt hx]

/-- The monoid `PRot_n` of the restrictions of the rotations `ρ^j : x ↦ x + j` of `ℤ/n` to
subsets, under the composition of the rook monoid, with the residue `x` written as the point
`x + 1`: its elements are these restrictions written as words, in lexicographic order. -/
def monoid (n : ℕ) [NeZero n] : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n (IsRotation n) (isRotation_pid n) isRotation_pmul

/-- For `1 ≤ n ≤ 4` the monoid `PRot_n` has `n 2^n - n + 1` elements: `2, 7, 22, 61`. -/
theorem length_elems :
    (monoid 1).elems.length = 1 * 2 ^ 1 - 1 + 1 ∧ (monoid 2).elems.length = 2 * 2 ^ 2 - 2 + 1 ∧
      (monoid 3).elems.length = 3 * 2 ^ 3 - 3 + 1 ∧ (monoid 4).elems.length = 4 * 2 ^ 4 - 4 + 1 := by
  decide

end PartialRotationMonoidAlgebras

/-- The partial rotation monoid algebra `F[PRot_n]` over a field `F`: the algebra with basis `e_σ`
for the restrictions `σ ∈ PRot_n` of the rotations of `ℤ/n` and product `e_σ e_τ := e_{στ}`. -/
abbrev PartialRotationMonoidAlgebras (n : ℕ) [NeZero n] (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (PartialRotationMonoidAlgebras.monoid n).Carrier

/-- The basis `e_σ` of `F[PRot_n]`, in the lexicographic order of the words of the partial maps. -/
noncomputable def PartialRotationMonoidAlgebras.basis (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Basis (Fin (PartialRotationMonoidAlgebras.monoid n).elems.length) F
      (PartialRotationMonoidAlgebras n F) :=
  (PartialRotationMonoidAlgebras.monoid n).basis F

/-- Multiplication of the partial rotation monoid algebra, the bilinear map `(x, y) ↦ xy` of
`F[PRot_n]`, whose coordinates are `z_ρ := ∑_{στ = ρ} x_σ y_τ`. -/
noncomputable def partialRotationMonoidMultiplication (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras n F →ₗ[F] PartialRotationMonoidAlgebras n F →ₗ[F]
      PartialRotationMonoidAlgebras n F :=
  LinearMap.mul F (PartialRotationMonoidAlgebras n F)

/-- Squaring in `F[PRot_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_σ` as
polynomials in the coordinates of `x`. -/
noncomputable def partialRotationMonoidSquaring (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin (PartialRotationMonoidAlgebras.monoid n).elems.length →
      MvPolynomial (Fin (PartialRotationMonoidAlgebras.monoid n).elems.length) F :=
  diagonalPolynomial (PartialRotationMonoidAlgebras.basis n F)
    (PartialRotationMonoidAlgebras.basis n F)
    (LinearMap.mul F (PartialRotationMonoidAlgebras n F))

/-- The commutator of `F[PRot_n]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def partialRotationMonoidCommutator (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras n F →ₗ[F] PartialRotationMonoidAlgebras n F →ₗ[F]
      PartialRotationMonoidAlgebras n F :=
  LinearMap.mul F (PartialRotationMonoidAlgebras n F) -
    (LinearMap.mul F (PartialRotationMonoidAlgebras n F)).flip

/-- The anti-involution `x* := ∑_σ x_σ e_{σ⁻¹}` of `F[PRot_n]`: the linear map that sends `e_σ` to
the sum of the basis elements `e_τ` with `τ = σ⁻¹`, the inverse partial bijection computed by
`pinv`. -/
noncomputable def partialRotationMonoidAntiInvolution (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    PartialRotationMonoidAlgebras n F →ₗ[F] PartialRotationMonoidAlgebras n F :=
  basisRelabel (PartialRotationMonoidAlgebras.basis n F) fun a c =>
    pinv n ((PartialRotationMonoidAlgebras.monoid n).elems.get a) ==
      (PartialRotationMonoidAlgebras.monoid n).elems.get c

end Catalogue
