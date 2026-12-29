import MatrixAlgebras.R017773.CubicStep

/-! A pencil of inverse matrices gives a quadratic family of original matrices.
Any such family outside at most six active exceptions allows at most twelve
dimensions of lifted words. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}

open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Lifting
variable [IsAlgClosed K] (F : Pair d v) (I : Support 21)

omit [IsAlgClosed K] in
lemma adjugate_pencil (A B : Mat K) (a b : K) :
    (a • A + b • B).adjugate =
      a^2 • A.adjugate + (a*b) • ((A + B).adjugate - A.adjugate - B.adjugate) +
      b^2 • B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> ring

omit [IsAlgClosed K] in
lemma pencil {M : Mat K} (inj : Function.Injective M.mulVecLin)
    (e : ∃ a b : K, M⁻¹ = a • A + b • B) :
    ∃ x y z : K, M = x • A.adjugate +
      y • ((A + B).adjugate - A.adjugate - B.adjugate) + z • B.adjugate := by
  obtain ⟨a,b,eq⟩ := e
  have u : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj)
  have h := Matrix.inv_def M⁻¹
  rw [Matrix.nonsing_inv_nonsing_inv _ u] at h
  rw [congrArg Matrix.adjugate eq,adjugate_pencil,smul_add,smul_add,smul_smul,smul_smul,smul_smul] at h
  exact ⟨_,_,_,h⟩


def weighted (x y z : Fin 21 → K) :
    (Vec 3 K × Vec 3 K × (↥(F.G \ I) → K)) →ₗ[K] (Fin 21 → K) := by
  classical
  exact {
    toFun p i := if hi : i ∈ F.G \ I then p.2.2 ⟨i,hi⟩ else
      F.t i * (x i * p.1 0 + y i * p.1 1 + z i * p.1 2 +
        F.param i * (x i * p.2.1 0 + y i * p.2.1 1 + z i * p.2.1 2))
    map_add' p q := by
      funext i
      by_cases hi : i ∈ F.G \ I
      · simp only [Pi.add_apply,dite_eq_left hi,Prod.snd_add]
      simp only [dite_eq_right hi,Prod.fst_add,Prod.snd_add,Pi.add_apply]
      ring
    map_smul' c p := by
      funext i
      by_cases hi : i ∈ F.G \ I
      · simp only [Pi.smul_apply,dite_eq_left hi,Prod.smul_snd,RingHom.id_apply]
      simp only [dite_eq_right hi,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply]
      ring }

lemma lift_le {A B C : Mat K} (x y z : Fin 21 → K)
    (e : ∀ i ∈ I, U d i = x i • A + y i • B + z i • C) :
    lifted d v ≤ (weighted F I x y z).range := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨T,ht,t,hw,a,u,rfl⟩
  obtain ⟨r,s,coef⟩ := F.coefficients ht hw
  let p : Vec 3 K := ![(A *ᵥ u) a,(B *ᵥ u) a,(C *ᵥ u) a]
  refine ⟨(r • p,s • p,fun i => point d u i.val a * t i.val),?_⟩
  funext i
  by_cases hi : i ∈ F.G \ I
  · simp only [weighted,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi]
  simp only [weighted,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hi,coef,Pi.smul_apply,
    smul_eq_mul]
  by_cases hg : i ∈ F.G
  · have hI : i ∈ I := by by_contra bad; exact hi (mem_sdiff.mpr ⟨hg,bad⟩)
    rw [point,e i hI,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec]
    simp [p]
    ring
  have he := not_ne_iff.mp (mt (F.mem i).mpr hg)
  simp [he]


theorem twelve (_sub : I ⊆ F.G) (small : (F.G \ I).card ≤ 6)
    (inj : ∀ i ∈ I, Function.Injective (U d i).mulVecLin)
    (pen : ∃ i ∈ I, ∃ j ∈ I, ∀ l ∈ I, ∃ a b : K, (U d l)⁻¹ =
      a • (U d i)⁻¹ + b • (U d j)⁻¹) : Module.finrank K (lifted d v) ≤ 12 := by
  classical
  obtain ⟨i,_,j,_,pen⟩ := pen
  have all (l) (hl : l ∈ I) := pencil (inj l hl) (pen l hl)
  choose! x y z e using all
  have h := (Submodule.finrank_mono (lift_le F I x y z e)).trans
    (LinearMap.finrank_range_le _)
  simp only [Module.finrank_prod,Vec,Module.finrank_pi,Fintype.card_fin,
    Fintype.card_coe] at h
  omega

end
end MatrixAlgebras.R017773.TwoImage

