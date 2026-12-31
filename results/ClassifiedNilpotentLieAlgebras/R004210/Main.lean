import Catalogue.NilpotentLieAlgebrasLieAlgdb
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import OpenTanuki.Bilinear.UniformSubstitution
import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants

namespace ClassifiedNilpotentLieAlgebras.R004210
open OpenTanuki Catalogue Module Finset

section Bridges

variable {F : Type*} [Field F] {m d : ℕ}

/-- The integer structure constants `Tz` read through the identification `Fin d = Fin m`. -/
def castTable (Tz : Tensor m m m ℤ) (h : d = m) : Fin d → Fin d → Fin d → ℤ :=
  fun i j k => Tz (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)

theorem rank_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearRank (LinearMap.mul F (StructAlg F T)) =
      tensorRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.algebraRank_structAlg _

theorem border_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) =
      borderRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.bilinearBorderRank_structAlg _

theorem quad_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.quadraticComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _

theorem mult_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.multiplicativeComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _

end Bridges
section BasisBridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

theorem mult_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.multiplicativeComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact multiplicativeComplexity_bilinearPolynomials_mul b

end BasisBridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

section Generic
variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]
/-- Substitution in the output: if the values of `f` cover `W` under `Φ`, then some linear map
`π`, the identity on the kernel of `Φ`, removes `dim W` terms. -/
theorem subst_output (f : M →ₗ[F] N →ₗ[F] P) {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Φ : P →ₗ[F] W)
    (hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : M × N => Φ (f xy.1 xy.2))) :
    ∃ π : P →ₗ[F] P, (∀ z, Φ z = 0 → π z = z) ∧
      bilinearRank (f.compr₂ π) + finrank F W ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, h⟩ := exists_bilinearRank_sum f
  have hspan : Submodule.span F ((fun i => Φ (c i)) '' (univ : Finset (Fin (bilinearRank f))))
      = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine (Submodule.span_le.mpr ?_) (hΦ w)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only
    rw [h, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
  obtain ⟨s, -, B, hB⟩ := exists_basis_in univ (fun i => Φ (c i)) hspan
  let π : P →ₗ[F] P := LinearMap.id - ∑ i : s, ((B.coord i) ∘ₗ Φ).smulRight (c i)
  have hπc : ∀ i ∈ s, π (c i) = 0 := by
    intro i hi
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply]
    rw [show Φ (c i) = B ⟨i, hi⟩ from (hB ⟨i, hi⟩).symm, Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr
        (fun e => absurd e.symm hj), zero_smul]
    · intro h'
      exact absurd (mem_univ _) h'
  have hπz : ∀ z, Φ z = 0 → π z = z := by
    intro z hz
    simp [π, hz]
  refine ⟨π, hπz, ?_⟩
  have hsum : ∀ x y, (f.compr₂ π) x y = ∑ i ∈ univ \ s, (a i x * b i y) • π (c i) := by
    intro x y
    rw [LinearMap.compr₂_apply, h, map_sum, ← Finset.sum_sdiff (subset_univ s)]
    rw [Finset.sum_eq_zero (s := s) (fun i hi => by rw [map_smul, hπc i hi, smul_zero]),
      add_zero]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hle := bilinearRank_le_of_sum (univ \ s) a b (fun i => π (c i)) hsum
  have hW : finrank F W = s.card := by
    rw [finrank_eq_card_basis B]
    simp
  have hs : s.card ≤ bilinearRank f := (card_le_univ s).trans (by simp)
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin] at hle
  exact by omega

end Generic

section Pencil

variable {F : Type*} [Field F] {d : ℕ}

theorem tensorBilin_single (T : Tensor d d d F) (i j : Fin d) :
    tensorBilin T (Pi.single i 1) (Pi.single j 1) = fun o => T i j o := by
  funext o
  simp [tensorBilin_apply, Tensor.eval, Pi.single_apply]

/-- After an output correction `π` that fixes the vectors with zero coordinate `p`, the coordinate
`q ≠ p` of a product of basis vectors is `T i j q + T i j p * γ` with `γ := (π e_p) q`. -/
theorem compr_val (T : Tensor d d d F) {p q : Fin d} (hpq : p ≠ q)
    (π : (Fin d → F) →ₗ[F] (Fin d → F)) (hπ : ∀ z, z p = 0 → π z = z) (i j : Fin d) :
    π (tensorBilin T (Pi.single i 1) (Pi.single j 1)) q =
      T i j q + T i j p * π (Pi.single p 1) q := by
  classical
  rw [tensorBilin_single]
  have h : (fun o => T i j o) = T i j p • (Pi.single p 1 : Fin d → F) +
      (fun o => if o = p then 0 else T i j o) := by
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h1 <;> simp [h1]
  rw [h, map_add, map_smul, hπ (fun o => if o = p then 0 else T i j o) (by simp)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ne.symm hpq, ite_false]
  ring

/-- Substitution in the output: if the coordinate `p` of some product is nonzero and, after any
correction of the output fixing the vectors with zero coordinate `p`, the coordinate `q` still has
`r` independent slices, then the rank is at least `r + 1`. -/
theorem pencil_lower (T : Tensor d d d F) (p q : Fin d) (i0 j0 : Fin d) (hp : T i0 j0 p ≠ 0) (r : ℕ)
    (hrank : ∀ π : (Fin d → F) →ₗ[F] (Fin d → F), (∀ z, z p = 0 → π z = z) →
      r ≤ Module.finrank F (LinearMap.range (((tensorBilin T).compr₂ π).compr₂
        (LinearMap.proj q : (Fin d → F) →ₗ[F] F)))) :
    r + 1 ≤ tensorRank T := by
  rw [← Phase1.bilinearRank_tensorBilin]
  have hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : (Fin d → F) × (Fin d → F) =>
      (LinearMap.proj p : (Fin d → F) →ₗ[F] F) (tensorBilin T xy.1 xy.2)) := by
    intro w
    have hv : (LinearMap.proj p : (Fin d → F) →ₗ[F] F) (tensorBilin T (Pi.single i0 1) (Pi.single j0 1)) =
        T i0 j0 p := by
      rw [tensorBilin_single]
      rfl
    have hw : w = (w / T i0 j0 p) • (LinearMap.proj p : (Fin d → F) →ₗ[F] F)
        (tensorBilin T (Pi.single i0 1) (Pi.single j0 1)) := by
      rw [hv, smul_eq_mul, div_mul_cancel₀ _ hp]
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single i0 1, Pi.single j0 1), rfl⟩)
  obtain ⟨π, hπ, hle⟩ := subst_output (tensorBilin T) (LinearMap.proj p : (Fin d → F) →ₗ[F] F) hΦ
  have h1 := hrank π hπ
  have h2 := finrank_range_le_bilinearRank (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F))
  have h3 := bilinearRank_comp_le ((tensorBilin T).compr₂ π) (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F)) LinearMap.id LinearMap.id
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F) (fun x y => rfl)
  rw [Module.finrank_self] at hle
  omega

/-- Linearly independent slices give a lower bound for the dimension of the range. -/
theorem le_finrank_range_of_li {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Module.Finite F M] (G : M →ₗ[F] N) {r : ℕ} (x : Fin r → M) (hx : LinearIndependent F fun a => G (x a)) :
    r ≤ Module.finrank F (LinearMap.range G) := by
  have hli : LinearIndependent F (fun a => (⟨G (x a), LinearMap.mem_range_self G (x a)⟩ : LinearMap.range G)) :=
    LinearIndependent.of_comp (LinearMap.range G).subtype hx
  simpa using hli.fintype_card_le_finrank

end Pencil

section Pencil2

variable {F : Type*} [Field F] {d : ℕ}

/-- After an output correction `π` that fixes the vectors with zero coordinates `p₀, p₁`, the
coordinate `q` of a product of basis vectors is `T i j q + T i j p₀ γ₀ + T i j p₁ γ₁`. -/
theorem compr_val2 (T : Tensor d d d F) {p₀ p₁ q : Fin d} (h01 : p₀ ≠ p₁) (h0 : p₀ ≠ q) (h1 : p₁ ≠ q)
    (π : (Fin d → F) →ₗ[F] (Fin d → F)) (hπ : ∀ z : Fin d → F, z p₀ = 0 → z p₁ = 0 → π z = z) (i j : Fin d) :
    π (tensorBilin T (Pi.single i 1) (Pi.single j 1)) q =
      T i j q + T i j p₀ * π (Pi.single p₀ 1) q + T i j p₁ * π (Pi.single p₁ 1) q := by
  classical
  rw [tensorBilin_single]
  have h : (fun o => T i j o) = T i j p₀ • (Pi.single p₀ 1 : Fin d → F) + T i j p₁ • (Pi.single p₁ 1 : Fin d → F) +
      (fun o => if o = p₀ ∨ o = p₁ then 0 else T i j o) := by
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases ha : o = p₀
    · subst ha; simp [h01]
    · by_cases hb : o = p₁
      · subst hb; simp [ha]
      · simp [ha, hb]
  rw [h, map_add, map_add, map_smul, map_smul,
    hπ (fun o => if o = p₀ ∨ o = p₁ then 0 else T i j o) (by simp) (by simp)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0.symm, h1.symm, false_or, ite_false]
  ring

/-- Output substitution for two coordinates. -/
theorem pencil2_lower (T : Tensor d d d F) (p₀ p₁ q : Fin d) (a b c e : Fin d)
    (hab : T a b p₀ = 1) (hab' : T a b p₁ = 0) (hce : T c e p₀ = 0) (hce' : T c e p₁ = 1) (r : ℕ)
    (hrank : ∀ π : (Fin d → F) →ₗ[F] (Fin d → F), (∀ z : Fin d → F, z p₀ = 0 → z p₁ = 0 → π z = z) →
      r ≤ Module.finrank F (LinearMap.range (((tensorBilin T).compr₂ π).compr₂
        (LinearMap.proj q : (Fin d → F) →ₗ[F] F)))) :
    r + 2 ≤ tensorRank T := by
  classical
  rw [← Phase1.bilinearRank_tensorBilin]
  let Φ : (Fin d → F) →ₗ[F] (Fin 2 → F) := LinearMap.pi ![LinearMap.proj p₀, LinearMap.proj p₁]
  have hv1 : Φ (tensorBilin T (Pi.single a 1) (Pi.single b 1)) = ![1, 0] := by
    rw [tensorBilin_single]; funext k; fin_cases k <;> simp [Φ, hab, hab']
  have hv2 : Φ (tensorBilin T (Pi.single c 1) (Pi.single e 1)) = ![0, 1] := by
    rw [tensorBilin_single]; funext k; fin_cases k <;> simp [Φ, hce, hce']
  have hΦ : ∀ w, w ∈ Submodule.span F (Set.range fun xy : (Fin d → F) × (Fin d → F) => Φ (tensorBilin T xy.1 xy.2)) := by
    intro w
    have hw : w = w 0 • Φ (tensorBilin T (Pi.single a 1) (Pi.single b 1)) +
        w 1 • Φ (tensorBilin T (Pi.single c 1) (Pi.single e 1)) := by
      rw [hv1, hv2]; funext k; fin_cases k <;> simp
    rw [hw]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
  obtain ⟨π, hπ, hle⟩ := subst_output (tensorBilin T) Φ hΦ
  have hπ' : ∀ z : Fin d → F, z p₀ = 0 → z p₁ = 0 → π z = z := by
    intro z h0 h1
    apply hπ
    funext k; fin_cases k <;> simp [Φ, h0, h1]
  have h1 := hrank π hπ'
  have h2 := finrank_range_le_bilinearRank (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F))
  have h3 := bilinearRank_comp_le ((tensorBilin T).compr₂ π) (((tensorBilin T).compr₂ π).compr₂
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F)) LinearMap.id LinearMap.id
    (LinearMap.proj q : (Fin d → F) →ₗ[F] F) (fun x y => rfl)
  rw [Module.finrank_fin_fun] at hle
  omega

end Pencil2

/-- The structure constants of `L_{5,6}` as an explicit integer table. -/
def cT : Fin 5 → Fin 5 → Fin 5 → ℤ := ![![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0]], ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, -1, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]

theorem lookup_cast (t : List (ℕ × ℕ × ℕ × ℤ)) (j k l : ℕ) :
    NilpotentLieAlgebrasLieAlgdb.lookup (t.map fun e => (e.1, e.2.1, e.2.2.1, (e.2.2.2 : ℂ))) j k l =
      ((NilpotentLieAlgebrasLieAlgdb.lookup t j k l : ℤ) : ℂ) := by
  induction t with
  | nil => simp [NilpotentLieAlgebrasLieAlgdb.lookup]
  | cons e t ih =>
    simp only [NilpotentLieAlgebrasLieAlgdb.lookup] at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    split_ifs <;> simp_all

theorem hlist : NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (0 : ℂ) =
    (NilpotentLieAlgebrasLieAlgdb.deGraaf (R := ℤ) 5 6 0).map fun e => (e.1, e.2.1, e.2.2.1, (e.2.2.2 : ℂ)) := by
  simp [NilpotentLieAlgebrasLieAlgdb.deGraaf]

theorem hcast (a b c : Fin 5) :
    NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (0 : ℂ)) a b c =
      ((NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf (R := ℤ) 5 6 0) a b c : ℤ) : ℂ) := by
  simp only [NilpotentLieAlgebrasLieAlgdb.tensor, hlist, lookup_cast, Int.cast_sub]

theorem htab : castTable (NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf (R := ℤ) 5 6 0)) rfl = cT := by
  have h : ∀ a b c, castTable (NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf (R := ℤ) 5 6 0)) rfl a b c = cT a b c := by
    decide
  funext a b c
  exact h a b c

theorem lower : 6 ≤ tensorRank (Tensor.structureConstants (R := ℂ) cT) := by
  refine pencil2_lower (Tensor.structureConstants (R := ℂ) cT) 2 3 4 0 1 0 2
    (by simp [Tensor.structureConstants, cT]) (by simp [Tensor.structureConstants, cT])
    (by simp [Tensor.structureConstants, cT]) (by simp [Tensor.structureConstants, cT]) 4 fun π hπ => ?_
  refine le_finrank_range_of_li _ (fun a => Pi.single (![0, 1, 2, 3] a) (1 : ℂ)) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set γ₀ := π (Pi.single 2 1) 4
  set γ₁ := π (Pi.single 3 1) 4
  have hv : ∀ i j, (((tensorBilin (Tensor.structureConstants (R := ℂ) cT)).compr₂ π).compr₂
      (LinearMap.proj 4 : (Fin 5 → ℂ) →ₗ[ℂ] ℂ)) (Pi.single i 1) (Pi.single j 1) =
      Tensor.structureConstants (R := ℂ) cT i j 4 + Tensor.structureConstants (R := ℂ) cT i j 2 * γ₀ +
        Tensor.structureConstants (R := ℂ) cT i j 3 * γ₁ :=
    fun i j => compr_val2 _ (by decide) (by decide) (by decide) π hπ i j
  have e0 : c 0 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (3 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ] at this
    simp [Tensor.structureConstants, cT] at this
    linear_combination this
  have e1 : c 0 * γ₁ + c 1 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (2 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ] at this
    simp [Tensor.structureConstants, cT] at this
    linear_combination this
  have e2 : c 0 * γ₀ - c 2 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (1 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ] at this
    simp [Tensor.structureConstants, cT] at this
    linear_combination this
  have e3 : -(c 1 * γ₀) - c 2 * γ₁ - c 3 = 0 := by
    have := LinearMap.congr_fun hc (Pi.single (0 : Fin 5) (1 : ℂ))
    simp [hv, Fin.sum_univ_succ] at this
    simp [Tensor.structureConstants, cT] at this
    linear_combination this
  intro a
  fin_cases a
  · show c 0 = 0
    linear_combination e0
  · show c 1 = 0
    linear_combination e1 - γ₁ * e0
  · show c 2 = 0
    linear_combination γ₀ * e0 - e2
  · show c 3 = 0
    linear_combination -e3 - γ₀ * (e1 - γ₁ * e0) - γ₁ * (γ₀ * e0 - e2)

theorem main  :
    6 ≤ OpenTanuki.bilinearRank (Catalogue.nilpotentLieAlgdbBracket 5 ℂ (Catalogue.NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 0)) := by
  unfold Catalogue.nilpotentLieAlgdbBracket
  rw [rank_bridge _ _ hcast rfl, htab]
  exact lower

end ClassifiedNilpotentLieAlgebras.R004210