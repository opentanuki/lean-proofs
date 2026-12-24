import Tests.QuasigroupCharacters

/-! The decomposition of the rational loop algebra of the octonion loop. -/

namespace OpenTanuki.Tests.QuasigroupCharacters

noncomputable section

open Combinatorics Structures RepresentationTheory FieldTheory

namespace OctonionLoopAlgebra

/-! The rational algebra of the octonion loop `Q_3` is the product of the rational octonions `A_3`
and eight copies of `ℚ`: the map `±e_i ↦ (±e_i, (χ_s(i))_s)` with the characters `χ_s` of
`(ℤ/2)^3`. -/

/-- The dimensions of the factors. -/
def dims : Fin 9 → ℕ := Fin.cons 8 fun _ => 1

/-- The structure tensors of the factors: the octonions and eight copies of `ℚ`. -/
def factors : (i : Fin 9) → Tensor (dims i) (dims i) (dims i) ℚ :=
  Fin.cons (α := fun i => Tensor (dims i) (dims i) (dims i) ℚ) (Tensor.cayleyDickson ℚ 3)
    fun _ _ _ _ => 1

/-- The forward matrix and its inverse. -/
def cert : FactorDecompositionCert ℚ 16 dims :=
  ⟨⟨Matrix.of fun i j => (([[1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1], [1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1], [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1], [1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1], [1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1], [1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1], [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1]] : List (List ℚ)).getD i.val []).getD j.val 0,
    Matrix.of fun i j => (([[1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16], [0, 1 / 2, 0, 0, 0, 0, 0, 0, 1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, -1 / 16], [0, 0, 1 / 2, 0, 0, 0, 0, 0, 1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16], [0, 0, 0, 1 / 2, 0, 0, 0, 0, 1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16], [0, 0, 0, 0, 1 / 2, 0, 0, 0, 1 / 16, 1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16, -1 / 16, -1 / 16], [0, 0, 0, 0, 0, 1 / 2, 0, 0, 1 / 16, -1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16], [0, 0, 0, 0, 0, 0, 1 / 2, 0, 1 / 16, 1 / 16, -1 / 16, -1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16], [0, 0, 0, 0, 0, 0, 0, 1 / 2, 1 / 16, -1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16], [-1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16, 1 / 16], [0, -1 / 2, 0, 0, 0, 0, 0, 0, 1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, -1 / 16], [0, 0, -1 / 2, 0, 0, 0, 0, 0, 1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16], [0, 0, 0, -1 / 2, 0, 0, 0, 0, 1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16], [0, 0, 0, 0, -1 / 2, 0, 0, 0, 1 / 16, 1 / 16, 1 / 16, 1 / 16, -1 / 16, -1 / 16, -1 / 16, -1 / 16], [0, 0, 0, 0, 0, -1 / 2, 0, 0, 1 / 16, -1 / 16, 1 / 16, -1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16], [0, 0, 0, 0, 0, 0, -1 / 2, 0, 1 / 16, 1 / 16, -1 / 16, -1 / 16, -1 / 16, -1 / 16, 1 / 16, 1 / 16], [0, 0, 0, 0, 0, 0, 0, -1 / 2, 1 / 16, -1 / 16, -1 / 16, 1 / 16, -1 / 16, 1 / 16, 1 / 16, -1 / 16]] : List (List ℚ)).getD i.val []).getD j.val 0⟩⟩

theorem cert_inverse : cert.linear.check = true := by decide +kernel

theorem cert_row0 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 0 = true := by
  decide +kernel

theorem cert_row1 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 1 = true := by
  decide +kernel

theorem cert_row2 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 2 = true := by
  decide +kernel

theorem cert_row3 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 3 = true := by
  decide +kernel

theorem cert_row4 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 4 = true := by
  decide +kernel

theorem cert_row5 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 5 = true := by
  decide +kernel

theorem cert_row6 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 6 = true := by
  decide +kernel

theorem cert_row7 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 7 = true := by
  decide +kernel

theorem cert_row8 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 8 = true := by
  decide +kernel

theorem cert_row9 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 9 = true := by
  decide +kernel

theorem cert_row10 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 10 = true := by
  decide +kernel

theorem cert_row11 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 11 = true := by
  decide +kernel

theorem cert_row12 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 12 = true := by
  decide +kernel

theorem cert_row13 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 13 = true := by
  decide +kernel

theorem cert_row14 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 14 = true := by
  decide +kernel

theorem cert_row15 : cert.checkMagmaRow (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors 15 = true := by
  decide +kernel

theorem cert_check : cert.checkMagma (Catalogue.CayleyDicksonLoops.indexEquiv 3) factors = true :=
  cert.checkMagma_of_rows cert_inverse fun i => by
    fin_cases i
    exacts [cert_row0, cert_row1, cert_row2, cert_row3, cert_row4, cert_row5, cert_row6, cert_row7, cert_row8, cert_row9, cert_row10, cert_row11, cert_row12, cert_row13, cert_row14, cert_row15]

/-- The rational loop algebra of the octonion loop is the product of the factors. -/
noncomputable def equiv : MagmaAlgebra ℚ (Catalogue.CayleyDicksonLoops 3) ≃+*
    ((i : Fin 9) → Catalogue.StructAlg ℚ (factors i)) :=
  cert.soundMagma _ factors cert_check

/-- The isomorphism as a rational linear equivalence. -/
noncomputable def linearEquiv : MagmaAlgebra ℚ (Catalogue.CayleyDicksonLoops 3) ≃ₗ[ℚ]
    ((i : Fin 9) → Catalogue.StructAlg ℚ (factors i)) :=
  LinearEquiv.ofBijective equiv.toAddEquiv.toAddMonoidHom.toRatLinearMap (by exact equiv.bijective)

theorem linearEquiv_mul (x y : MagmaAlgebra ℚ (Catalogue.CayleyDicksonLoops 3)) :
    linearEquiv (x * y) = linearEquiv x * linearEquiv y := by
  exact map_mul equiv x y

/-- The ideals of the factors split the loop algebra into a direct sum. -/
theorem isInternal : DirectSum.IsInternal fun b => factorIdeal linearEquiv b :=
  isInternal_factorIdeal linearEquiv

/-- The ideal of each factor is a two-sided ideal. -/
theorem isTwoSidedIdeal (b : Fin 9) : IsTwoSidedIdeal (factorIdeal linearEquiv b) :=
  isTwoSidedIdeal_factorIdeal linearEquiv linearEquiv_mul b

/-- The ideals of the copies of `ℚ` are minimal two-sided ideals. -/
theorem minimal (b : Fin 8) (J : Submodule ℚ (MagmaAlgebra ℚ (Catalogue.CayleyDicksonLoops 3)))
    (hJ : IsTwoSidedIdeal J) (hle : J ≤ factorIdeal linearEquiv b.succ) :
    J = ⊥ ∨ J = factorIdeal linearEquiv b.succ := by
  refine eq_bot_or_eq_factorIdeal linearEquiv linearEquiv_mul b.succ (fun J' _ => ?_) J hJ hle
  have h : Module.finrank ℚ (Catalogue.StructAlg ℚ (factors b.succ)) = 1 := by
    rw [Module.finrank_eq_card_basis Catalogue.StructAlg.basis, Fintype.card_fin]
    rfl
  have _ := is_simple_module_of_finrank_eq_one (A := ℚ) h
  exact eq_bot_or_eq_top J'

end OctonionLoopAlgebra

end

end OpenTanuki.Tests.QuasigroupCharacters
