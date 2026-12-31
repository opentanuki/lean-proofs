import Catalogue.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.Support.StructAlgRings
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the face semigroup algebra of an arrangement of
`c ≥ 3` lines through the origin of the plane needs at least `7c` operations in a straight-line
program. The algebra is associative and unital of dimension `4c + 1`. Modulo commutators, opposite
rays agree (`R_j R_{j+c} = R_j`, `R_{j+c} R_j = R_{j+c}`) and all sectors agree (`S S' = S`), so
the origin, one ray on each line, and one sector span the algebra together with the commutators;
hence it has at most `c + 2` maximal two-sided ideals. The Alder–Strassen bound for quadratic
algorithms gives `2(4c + 1) - (c + 2) = 7c` products, and the operations bound the products. -/

namespace FaceSemigroupAlgebrasLineArrangements.R004393
open OpenTanuki Catalogue Module Catalogue.FaceSemigroupAlgebrasLineArrangements

/-- Every straight-line program for homogeneous quadratic polynomials yields a quadratic
algorithm with no more products than its operations. -/
theorem quad_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) :
    StraightLine.quadraticComplexity f ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hm : P.cost StraightLine.Costs.multiplicative ≤ P.cost StraightLine.Costs.total :=
    StraightLine.Program.cost_mono (w := StraightLine.Costs.multiplicative)
      (w' := StraightLine.Costs.total) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl P
  exact (StraightLine.quadraticComplexity_le hq).trans (hm.trans hcost)

theorem instr_cost_split {F : Type} [Field F] {m : ℕ} (ins : StraightLine.Instr F m) :
    ins.cost StraightLine.Costs.multiplicative + ins.cost StraightLine.Costs.additive ≤
      ins.cost StraightLine.Costs.total := by
  cases ins <;> simp [StraightLine.Instr.cost, StraightLine.Costs.multiplicative,
    StraightLine.Costs.additive, StraightLine.Costs.total]

/-- Additions and subtractions together with products bound the total cost. -/
theorem cost_split {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.multiplicative + P.cost StraightLine.Costs.additive ≤
      P.cost StraightLine.Costs.total
  | _, .input => by simp [StraightLine.Program.cost]
  | _, .step prev ins => by
    have ih := cost_split prev
    have hi := instr_cost_split ins
    simp only [StraightLine.Program.cost]
    omega

/-- A program without additions computes only scalar multiples of monomials. -/
theorem mono_of_noadd {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.additive = 0 →
      ∀ i, ∃ (e : Fin n →₀ ℕ) (c : F), P.run (MvPolynomial.X) i = MvPolynomial.monomial e c
  | _, .input => fun _ i => ⟨Finsupp.single i 1, 1, rfl⟩
  | _, .step prev ins => by
    intro h i
    simp only [StraightLine.Program.cost] at h
    have hp : prev.cost StraightLine.Costs.additive = 0 := by omega
    have hi : ins.cost StraightLine.Costs.additive = 0 := by omega
    have ih := mono_of_noadd prev hp
    induction i using Fin.lastCases with
    | last =>
      simp only [StraightLine.Program.run, Fin.snoc_last]
      cases ins with
      | const c =>
        refine ⟨0, c, ?_⟩
        simp only [StraightLine.Instr.eval, MvPolynomial.algebraMap_eq]
        exact MvPolynomial.C_apply
      | add a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | sub a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | smul a j =>
        obtain ⟨e, c, hc⟩ := ih j
        exact ⟨e, a * c, by simp [StraightLine.Instr.eval, hc, MvPolynomial.smul_monomial]⟩
      | mul a b =>
        obtain ⟨e, c, hc⟩ := ih a
        obtain ⟨e', c', hc'⟩ := ih b
        exact ⟨e + e', c * c', by simp [StraightLine.Instr.eval, hc, hc']⟩
    | cast j =>
      simp only [StraightLine.Program.run, Fin.snoc_castSucc]
      exact ih j

/-- When some output is not a monomial, a program also needs an addition besides its products. -/
theorem quad_succ_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) (o : Fin d)
    (hno : ∀ (e : Fin n →₀ ℕ) (c : F), f o ≠ MvPolynomial.monomial e c) :
    StraightLine.quadraticComplexity f + 1 ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hadd : 1 ≤ P.cost StraightLine.Costs.additive := by
    by_contra h0
    obtain ⟨e, c, hc⟩ := mono_of_noadd P (by omega) (outs o)
    exact hno e c (by rw [← hP o, hc])
  have := cost_split P
  have := StraightLine.quadraticComplexity_le hq
  change P.cost StraightLine.Costs.total ≤ StraightLine.totalComplexity f at hcost
  omega

/-- A polynomial with two distinct monomials is not a monomial. -/
theorem ne_monomial_of_coeff {F : Type} [Field F] {N : ℕ} (p : MvPolynomial (Fin N) F)
    (m₁ m₂ : Fin N →₀ ℕ) (hm : m₁ ≠ m₂) (h₁ : p.coeff m₁ ≠ 0) (h₂ : p.coeff m₂ ≠ 0) :
    ∀ (e : Fin N →₀ ℕ) (c : F), p ≠ MvPolynomial.monomial e c := by
  classical
  intro e c h
  subst h
  rw [MvPolynomial.coeff_monomial] at h₁ h₂
  have ha : e = m₁ := by
    by_contra ha
    exact h₁ (by simp [ha])
  have hb : e = m₂ := by
    by_contra hb
    exact h₂ (by simp [hb])
  exact hm (ha.symm.trans hb)

/-- Total operations of a tensor's coordinate polynomials: one more than the products of a
quadratic algorithm, when one output has two nonzero coefficients with different first
indices. -/
theorem tensor_tc_succ {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) (o : Fin c)
    (i i' : Fin a) (j j' : Fin b) (hi : i ≠ i') (h₁ : T i j o ≠ 0) (h₂ : T i' j' o ≠ 0) :
    StraightLine.quadraticComplexity T.bilinearPolynomial + 1 ≤
      StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  refine quad_succ_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _) o
    (ne_monomial_of_coeff _
      (Finsupp.single (Fin.castAdd b i) 1 + Finsupp.single (Fin.natAdd a j) 1)
      (Finsupp.single (Fin.castAdd b i') 1 + Finsupp.single (Fin.natAdd a j') 1) ?_
      (by rwa [Tensor.coeff_bilinearPolynomial]) (by rwa [Tensor.coeff_bilinearPolynomial]))
  intro h
  have h' := DFunLike.congr_fun h (Fin.castAdd b i)
  have hj : (Fin.natAdd a j : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hj' : (Fin.natAdd a j' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    have := congrArg Fin.val hh
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hii : (Fin.castAdd b i' : Fin (a + b)) ≠ Fin.castAdd b i := by
    intro hh
    exact hi (Fin.castAdd_inj.mp hh).symm
  simp [hj, hj', hii] at h'

/-- Total operations of a tensor's coordinate polynomials bound the products of a quadratic
algorithm. -/
theorem tensor_quad_le_tc {F : Type} [Field F] {a b c : ℕ} (T : Tensor a b c F) :
    StraightLine.quadraticComplexity T.bilinearPolynomial ≤
      StraightLine.totalComplexity T.bilinearPolynomial :=
  quad_le_tc _ (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _)

/-- The ray `R_j` is the face of index `j + 1`. -/
theorem get_ray (c j : ℕ) (hj : j < 2 * c) (h : j + 1 < (faces c).length) :
    (faces c).get ⟨j + 1, h⟩ = face c (raySign c j) := by
  simp [faces, face, List.getElem_append_left, hj]

/-- The sector `S_j` is the face of index `2c + j + 1`. -/
theorem get_sector (c j : ℕ) (h : 2 * c + j + 1 < (faces c).length) :
    (faces c).get ⟨2 * c + j + 1, h⟩ = face c (sectorSign c j) := by
  simp [faces, face, List.getElem_append_right]

/-- Two rays on the same line multiply to the first. -/
theorem ray_mul_ray {c j j' : ℕ} (hj : j < 2 * c) (hj' : j' < 2 * c)
    (hl : rayLine c j = rayLine c j') :
    mul (face c (raySign c j)) (face c (raySign c j')) = face c (raySign c j) := by
  rw [mul_face]
  refine face_eq_face fun k hk => ?_
  split_ifs with hz
  · have hk0 := (raySign_eq_zero_iff hj hk).1 hz
    rw [hz, raySign_eq_zero_iff hj' hk, hk0, hl]
  · rfl

/-- A sector times any face is the sector. -/
theorem sector_mul {c j : ℕ} (g : ℕ → ℤ) :
    mul (face c (sectorSign c j)) (face c g) = face c (sectorSign c j) := by
  rw [mul_face]
  exact face_eq_face fun k _ => by
    rcases sectorSign_cases c j k with h1 | h1 <;> simp [h1]

/-- The basis vector of index `m`. -/
noncomputable def bv (c : ℕ) (hc : 2 ≤ c) (m : ℕ) (hm : m < 4 * c + 1) :
    FaceSemigroupAlgebrasLineArrangements c hc ℂ :=
  StructAlg.basis ⟨m, by rw [length_faces]; exact hm⟩

/-- Products of basis vectors follow the products of faces. -/
theorem bv_mul {c : ℕ} (hc : 2 ≤ c) {a b d : ℕ} (ha : a < 4 * c + 1) (hb : b < 4 * c + 1)
    (hd : d < 4 * c + 1)
    (h : mul ((faces c).get ⟨a, by rw [length_faces]; exact ha⟩)
      ((faces c).get ⟨b, by rw [length_faces]; exact hb⟩) =
      (faces c).get ⟨d, by rw [length_faces]; exact hd⟩) :
    bv c hc a ha * bv c hc b hb = bv c hc d hd :=
  listMonoidTensor_basis_mul (nodup_faces hc) h

/-- The origin, the rays `R_0, …, R_{c-1}` (one on each line), and the sector `S_0`. -/
noncomputable def gens (c : ℕ) (hc : 2 ≤ c) (i : Fin (c + 2)) :
    FaceSemigroupAlgebrasLineArrangements c hc ℂ :=
  if h : (i : ℕ) ≤ c then bv c hc i (by omega) else bv c hc (2 * c + 1) (by omega)

/-- The origin, one ray on each line, and one sector span the algebra modulo commutators. -/
theorem span_gens (c : ℕ) (hc : 2 ≤ c) :
    Submodule.span ℂ (Set.range (gens c hc)) ⊔
      Submodule.span ℂ {z : FaceSemigroupAlgebrasLineArrangements c hc ℂ |
        ∃ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, z = x * y - y * x} = ⊤ := by
  set S := Submodule.span ℂ (Set.range (gens c hc)) ⊔
      Submodule.span ℂ {z : FaceSemigroupAlgebrasLineArrangements c hc ℂ |
        ∃ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, z = x * y - y * x} with hS
  have hgen : ∀ i, gens c hc i ∈ S := fun i =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have hcomm : ∀ x y : FaceSemigroupAlgebrasLineArrangements c hc ℂ, x * y - y * x ∈ S :=
    fun x y => Submodule.mem_sup_right (Submodule.subset_span ⟨x, y, rfl⟩)
  have hbv : ∀ m (hm : m < 4 * c + 1), bv c hc m hm ∈ S := by
    intro m hm
    by_cases h1 : m ≤ c
    · have := hgen ⟨m, by omega⟩
      simpa [gens, h1] using this
    by_cases h2 : m ≤ 2 * c
    · -- the ray `R_{m-1}`, on the same line as `R_{m-1-c}`
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hj : j < 2 * c := by omega
      have hj' : j - c < 2 * c := by omega
      have hl : rayLine c j = rayLine c (j - c) := by
        rcases rayLine_cases c j with ⟨h, hl⟩ | ⟨h, hl⟩ <;>
          rcases rayLine_cases c (j - c) with ⟨h', hl'⟩ | ⟨h', hl'⟩ <;> omega
      have e1 : bv c hc (j + 1) hm * bv c hc (j - c + 1) (by omega) = bv c hc (j + 1) hm :=
        bv_mul hc _ _ _ (by rw [get_ray c j hj, get_ray c (j - c) hj', ray_mul_ray hj hj' hl])
      have e2 : bv c hc (j - c + 1) (by omega) * bv c hc (j + 1) hm =
          bv c hc (j - c + 1) (by omega) :=
        bv_mul hc _ _ _ (by rw [get_ray c j hj, get_ray c (j - c) hj', ray_mul_ray hj' hj hl.symm])
      have hg : bv c hc (j - c + 1) (by omega) ∈ S := by
        have := hgen ⟨j - c + 1, by omega⟩
        have hle : j - c + 1 ≤ c := by omega
        simpa [gens, hle] using this
      have := S.add_mem hg (hcomm (bv c hc (j + 1) hm) (bv c hc (j - c + 1) (by omega)))
      rwa [e1, e2, add_sub_cancel] at this
    · -- the sector `S_{m-2c-1}`
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * c + j + 1 := ⟨m - 2 * c - 1, by omega⟩
      have e1 : bv c hc (2 * c + j + 1) hm * bv c hc (2 * c + 0 + 1) (by omega) =
          bv c hc (2 * c + j + 1) hm :=
        bv_mul hc _ _ _ (by rw [get_sector c j, get_sector c 0, sector_mul])
      have e2 : bv c hc (2 * c + 0 + 1) (by omega) * bv c hc (2 * c + j + 1) hm =
          bv c hc (2 * c + 0 + 1) (by omega) :=
        bv_mul hc _ _ _ (by rw [get_sector c j, get_sector c 0, sector_mul])
      have hg : bv c hc (2 * c + 0 + 1) (by omega) ∈ S := by
        have := hgen ⟨c + 1, by omega⟩
        have hle : ¬ (c + 1 ≤ c) := by omega
        simpa [gens, hle] using this
      have := S.add_mem hg (hcomm (bv c hc (2 * c + j + 1) hm) (bv c hc (2 * c + 0 + 1) (by omega)))
      rwa [e1, e2, add_sub_cancel] at this
  rw [eq_top_iff, ← (StructAlg.basis : Basis _ ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ)).span_eq,
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (i : ℕ) < 4 * c + 1 := by
    have h1 := i.2
    have h2 := length_faces c
    omega
  exact hbv i hi

/-- The face semigroup algebra has at most `c + 2` maximal two-sided ideals. -/
theorem card_max_le (c : ℕ) (hc : 2 ≤ c) :
    Nat.card (MaximalTwoSidedIdeal (FaceSemigroupAlgebrasLineArrangements c hc ℂ)) ≤ c + 2 := by
  have h := card_maximalTwoSidedIdeal_le_of_span ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ)
    (gens c hc) (span_gens c hc)
  simpa using h

/-- The face semigroup algebra has dimension `4c + 1`. -/
theorem finrank_face (c : ℕ) (hc : 2 ≤ c) :
    finrank ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ) = 4 * c + 1 := by
  rw [Module.finrank_eq_card_basis (FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ),
    Fintype.card_fin, length_faces]

theorem main (c : ℕ) (hc : 2 ≤ c) (h_c : 3 ≤ c) :
    (7 * c) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ) (Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ) (Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ) (Catalogue.lineArrangementFaceMultiplication c hc ℂ)) := by
  have _hc3 := h_c
  set b := Catalogue.FaceSemigroupAlgebrasLineArrangements.basis c hc ℂ with hbdef
  have hT : OpenTanuki.coordinatePolynomialsIn b b b
      (Catalogue.lineArrangementFaceMultiplication c hc ℂ) =
      (structureTensor b).bilinearPolynomial := rfl
  rw [hT]
  have h1 : 2 * finrank ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ) -
      Nat.card (MaximalTwoSidedIdeal (FaceSemigroupAlgebrasLineArrangements c hc ℂ)) ≤
      StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ))) :=
    quadraticComplexity_alderStrassen ℂ _
  have he : StraightLine.quadraticComplexity (bilinearPolynomials
        (LinearMap.mul ℂ (FaceSemigroupAlgebrasLineArrangements c hc ℂ))) =
      StraightLine.quadraticComplexity (structureTensor b).bilinearPolynomial := by
    rw [quadraticComplexity_bilinearPolynomials b b b]
    rfl
  have h2 := tensor_quad_le_tc (structureTensor b)
  have h3 := card_max_le c hc
  have h4 := finrank_face c hc
  omega

end FaceSemigroupAlgebrasLineArrangements.R004393