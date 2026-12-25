import OpenTanuki.Additivity.ExplicitPair.Recovery
import OpenTanuki.Additivity.ExplicitPair.AgreementAtLayouts

/-!
# The explicit pair: assertion 2 for generic matrices `M`

The recovery theorem `Params.residualRecovery_of_columnAgreement` reduces assertion 2 to the
column agreement property of each attachment, at rank `26` and for `n = 12` columns. This property
is the conclusion of the graph agreement lemma for the row space of `Qᵀ`, where `Q` is the
`u × 12` matrix with entries `Q c d = (c + 1)^d`. Every `12` columns of `Qᵀ` are independent, so
the row space has dimension `κ = 12`, and its entries are integers, so it depends on `θ = 0`
parameters. Hence the graph agreement lemma at the attachment layouts gives the column agreement
property whenever the entries of `M` are algebraically independent over a subfield of
characteristic zero (`Explicit.columnAgreement_of_algebraicIndependent`). With it comes
assertion 2 for such matrices `M` (`Explicit.residualRecovery_of_algebraicIndependent`).

The core factors play no role in this argument. Assertion 2 holds for arbitrary core factors, the
signature matrices of the explicit pair and generic matrices `M`. The parameters whose matrices `M`
consist of the variables of a rational function field over `ℚ` satisfy these hypotheses
(`Explicit.genericGraphParams_residualRecovery`).

At the integer parameters, assertion 2 follows from the column agreement property of the three
integer matrices `M` over `ℂ` (`Explicit.assertion₂_of_columnAgreement`). The main theorem then
follows from assertion 1 and that property of the three matrices
(`explicitTensor_main_of_assertion₁_of_columnAgreement`). Moving
the column agreement property from generic matrices `M` to the integer ones is a statement about
the matrices `M` and the signature matrices alone.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Matrix

/-- Every `n` columns of `Qᵀ` are independent. Over a field of characteristic zero, the `n × n`
submatrix of `Qᵀ` on any `n` distinct columns `e j` is the transposed Vandermonde matrix with the
distinct nodes `e j + 1`, so its determinant is nonzero. -/
theorem det_localQ_transpose_submatrix_ne_zero {k : Type*} [Field k] [CharZero k] {u n : ℕ}
    (e : Fin n → Fin u) (he : Function.Injective e) :
    ((localQ u n : Matrix (Fin u) (Fin n) k)ᵀ.submatrix id e).det ≠ 0 := by
  have h : (localQ u n : Matrix (Fin u) (Fin n) k)ᵀ.submatrix id e =
      (Matrix.vandermonde fun j => ((e j : ℕ) + 1 : k))ᵀ := by
    ext d j
    simp [localQ, Matrix.vandermonde_apply]
  rw [h, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have h' : ((e i : ℕ) : k) = ((e j : ℕ) : k) := by simpa using hij
  exact he (Fin.ext (Nat.cast_injective h'))

namespace Explicit

/-- The column agreement property for generic matrices `M`. Let `k ⊆ K` be fields of
characteristic zero and `i` an attachment, with `t = t_i` signature rows and local right width
`u = u_i`. Let `M` be a `t × u` matrix over `K` whose entries are algebraically independent over
`k`. Then the signature matrix of attachment `i` and `M` have the column agreement property for
`12` columns and rank `26`. -/
theorem columnAgreement_of_algebraicIndependent {k K : Type*} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] (i : Fin 3)
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2)) :
    ColumnAgreement ((explicitParamsIn K).V i) M 12 26 := by
  classical
  intro r l hρ
  have hU : ((localQ (width i) 12 : Matrix (Fin (width i)) (Fin 12) k)ᵀ).map (algebraMap k K) =
      (localQ (width i) 12 : Matrix (Fin (width i)) (Fin 12) K)ᵀ := by
    rw [Matrix.transpose_map, localQ_map]
  obtain ⟨c, hc⟩ := graph_agreement_at_layout_fixed (k := k) i M hM
    (localQ (width i) 12 : Matrix (Fin (width i)) (Fin 12) k)ᵀ
    (fun e he => det_localQ_transpose_submatrix_ne_zero e he) r l (by rw [hU]; exact hρ)
  exact ⟨_, hc, fun c₁ h₁ c₂ h₂ =>
    (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm⟩

/-- Assertion 2 for generic matrices `M`. Let `k ⊆ K` be fields of characteristic zero and let `P`
be parameters of the explicit shape over `K` with the signature matrices of the explicit pair and
arbitrary core factors. Suppose that the entries of each of the three matrices `M` are
algebraically independent over `k`. Then every residual tensor of either side of rank at most `26`,
built with the rational placement, maps by linear maps on its three modes to a modified core of
the same side. -/
theorem residualRecovery_of_algebraicIndependent {k K : Type*} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] (P : Params explicitShape K) (hV : P.V = (explicitParamsIn K).V)
    (hM₀ : AlgebraicIndependent k
      (fun q : Fin (explicitShape.t 0) × Fin explicitShape.u₀ => P.M₀ q.1 q.2))
    (hM₁ : AlgebraicIndependent k
      (fun q : Fin (explicitShape.t 1) × Fin explicitShape.u₁ => P.M₁ q.1 q.2))
    (hM₂ : AlgebraicIndependent k
      (fun q : Fin (explicitShape.t 2) × Fin explicitShape.u₂ => P.M₂ q.1 q.2)) (s : Fin 2) :
    P.ResidualRecovery (explicitShape.invPlacement K) s 26 := by
  refine P.residualRecovery_of_columnAgreement ?_ ?_ ?_ s <;> rw [hV]
  · exact columnAgreement_of_algebraicIndependent (k := k) 0 P.M₀ hM₀
  · exact columnAgreement_of_algebraicIndependent (k := k) 1 P.M₁ hM₁
  · exact columnAgreement_of_algebraicIndependent (k := k) 2 P.M₂ hM₂

/-- Assertion 2 at the integer parameters from the column agreement property. Suppose that, over
`ℂ`, the signature matrix and the integer matrix `M` of each attachment have the column agreement
property for `12` columns and rank `26`. Then assertion 2 holds. -/
theorem assertion₂_of_columnAgreement
    (h₀ : ColumnAgreement ((explicitParamsIn ℂ).V 0) (explicitParamsIn ℂ).M₀ 12 26)
    (h₁ : ColumnAgreement ((explicitParamsIn ℂ).V 1) (explicitParamsIn ℂ).M₁ 12 26)
    (h₂ : ColumnAgreement ((explicitParamsIn ℂ).V 2) (explicitParamsIn ℂ).M₂ 12 26) :
    Assertion₂ :=
  fun s => (explicitParamsIn ℂ).residualRecovery_of_columnAgreement h₀ h₁ h₂ s

/-! ## An instance with generic matrices `M` -/

/-- The index set of the entries of the three matrices `M`. -/
abbrev GraphVar : Type :=
  (Fin (explicitShape.t 0) × Fin explicitShape.u₀) ⊕
    (Fin (explicitShape.t 1) × Fin explicitShape.u₁) ⊕
      (Fin (explicitShape.t 2) × Fin explicitShape.u₂)

/-- The rational function field over `ℚ` in one variable for each entry of the matrices `M`. -/
abbrev GraphField : Type := FractionRing (MvPolynomial GraphVar ℚ)

/-- The variable of an entry of the matrices `M`, in the rational function field. -/
noncomputable def graphVar (v : GraphVar) : GraphField :=
  algebraMap (MvPolynomial GraphVar ℚ) GraphField (MvPolynomial.X v)

/-- The parameters of the explicit shape over `GraphField` with the integer core factors and
signature matrices and with the matrices `M` made of the variables. -/
noncomputable def genericGraphParams : Params explicitShape GraphField where
  x := (explicitParamsIn GraphField).x
  V := (explicitParamsIn GraphField).V
  M₀ b c := graphVar (Sum.inl (b, c))
  M₁ b c := graphVar (Sum.inr (Sum.inl (b, c)))
  M₂ b c := graphVar (Sum.inr (Sum.inr (b, c)))

/-- The variables are algebraically independent over `ℚ` in the rational function field. -/
theorem algebraicIndependent_graphVar : AlgebraicIndependent ℚ graphVar :=
  (MvPolynomial.algebraicIndependent_X GraphVar ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial GraphVar ℚ) GraphField)
    (IsFractionRing.injective _ _)

/-- The generic parameters have the signature matrices of the explicit pair. -/
theorem genericGraphParams_V : genericGraphParams.V = (explicitParamsIn GraphField).V := by
  unfold genericGraphParams
  exact Eq.refl _

/-- Assertion 2 for the generic parameters: every residual tensor of either side of rank at most
`26` maps legwise to a modified core. -/
theorem genericGraphParams_residualRecovery (s : Fin 2) :
    genericGraphParams.ResidualRecovery (explicitShape.invPlacement GraphField) s 26 :=
  residualRecovery_of_algebraicIndependent (k := ℚ) genericGraphParams genericGraphParams_V
    (algebraicIndependent_graphVar.comp _ Sum.inl_injective)
    (algebraicIndependent_graphVar.comp _ (Sum.inr_injective.comp Sum.inl_injective))
    (algebraicIndependent_graphVar.comp _ (Sum.inr_injective.comp Sum.inr_injective)) s

end Explicit

/-- The main theorem, conditional on assertion 1 and on the column agreement property of the
integer matrices `M`. Suppose that every modified core of either side has complex rank at least
`27`, and that over `ℂ` the signature matrix and the integer matrix `M` of each attachment have the
column agreement property for `12` columns and rank `26`. Then over each of `ℚ`, `ℝ` and `ℂ`, each
integer tensor `T_s` has rank in `[2056, 2069]`, their direct sum has rank in `[4085, 4111]`, and
`R(T₁ ⊕ T₂) ≤ 4111 < 4112 ≤ R(T₁) + R(T₂)`. -/
theorem explicitTensor_main_of_assertion₁_of_columnAgreement (h₁ : Explicit.Assertion₁)
    (h₀ : ColumnAgreement ((explicitParamsIn ℂ).V 0) (explicitParamsIn ℂ).M₀ 12 26)
    (h₁' : ColumnAgreement ((explicitParamsIn ℂ).V 1) (explicitParamsIn ℂ).M₁ 12 26)
    (h₂ : ColumnAgreement ((explicitParamsIn ℂ).V 2) (explicitParamsIn ℂ).M₂ 12 26) :
    (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
          4111) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℚ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℚ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℝ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℝ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) :=
  explicitTensor_main_of_assertions h₁ (Explicit.assertion₂_of_columnAgreement h₀ h₁' h₂)

end OpenTanuki.Additivity.ExplicitPair
