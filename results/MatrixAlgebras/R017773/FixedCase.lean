import MatrixAlgebras.R017773.ThreeFinish
import MatrixAlgebras.R017773.CubicMotion
import MatrixAlgebras.R017773.FlagFinish
namespace MatrixAlgebras.R017773.FixedCase
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.OneWord MatrixAlgebras.R017773.Frontier
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {d : SquareAlgorithm ℂ 21} {v w : Vec 3 ℂ} {i j : Fin 21}

def Few (d : SquareAlgorithm ℂ 21) : Prop :=
  ∀ I : Finset (Fin 21), (∀ i ∈ I, (U d i).rank ≤ 1) → I.card < 15

structure Setup (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) where
  F : CubicCode.Pair d v
  Q : OneWord.Factor d v
  fixed : ∀ i ∈ F.G, ∀ z, point d z i ∈ ℂ ∙ point d v i
  unique : ∀ A ∈ Family.P (E d v), A ∈ ℂ ∙ Q.A
  few : Few d

namespace Setup
variable (P : Setup d v)

lemma many : 12 ≤ P.F.G.card := by
  have sub : E d v ≤ full d v P.F.G := by
    rw [← P.F.tests]
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hC,a,rfl⟩
    exact conductor P.F.R.generic.1 P.F.R.nonzero hC (P.F.all C hC) a
  have h := Submodule.finrank_mono sub
  rw [P.F.he] at h
  have := local_bound d v P.F.G
  omega

include P in
lemma again (R : Ready d w) (C : Triple ℂ) (hc : C ∈ D d v) : C ∈ D d w := by
  obtain ⟨t,ht⟩ := (first_iff d v P.F.R.nonzero C).mp hc
  apply (first_iff d w R.nonzero C).mpr
  have ex (i) : ∃ c : ℂ, ∀ a, gamma d i (C a) = c * point d w i a := by
    by_cases hi : i ∈ support d C
    · have sub := Extras.reverse_line (R.nonzero i) (P.fixed i (P.F.all C hc hi) w)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp sub
      exact ⟨t i * c,fun a => by rw [ht,← hc,Pi.smul_apply,smul_eq_mul,mul_assoc]⟩
    exact ⟨0,fun a => by rw [on_support d C a i hi,zero_mul]⟩
  exact Classical.axiomOfChoice ex

include P in
lemma other (R : Ready d w) : E d v ≤ E d w ∧ 1 ≤ Module.finrank ℂ (Z d w) := by
  have hd := Submodule.finrank_mono (show D d v ≤ D d w from fun C hC => P.again R C hC)
  rw [P.F.hd] at hd
  obtain ⟨h,np⟩ := (Narrow.every d).2.2.2 w R
  rcases h with ⟨e,_⟩ | ⟨_,_,e⟩ | ⟨e,f,_⟩
  · omega
  · refine ⟨?_,e.ge⟩
    rw [← P.F.tests]
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hC,a,rfl⟩
    exact conductor R.generic.1 R.nonzero (P.again R C hC) (subset_univ _) a
  obtain ⟨I,hi,low⟩ := ThreeActive.fifteen R np e f
  exact (hi.not_gt (P.few I low)).elim

def aligned (d : SquareAlgorithm ℂ 21) (A : Mat ℂ) (w f : Vec 3 ℂ) : Prop :=
  f ≠ 0 ∧ f ⬝ᵥ w = 0 ∧ ∀ i, (f ᵥ* V d i) ᵥ* A ∈ ℂ ∙ point d w i



lemma available (R : Ready d w) : ∃ f, aligned d P.Q.A w f := by
  obtain ⟨sub,dim⟩ := P.other R
  obtain ⟨B,hb⟩ : ∃ B : ↥(Z d w), B ≠ 0 := by
    by_contra! bad
    have bot : Z d w = ⊥ := bot_unique fun x hx => congrArg Subtype.val (bad ⟨_,hx⟩)
    rw [bot,finrank_bot] at dim
    omega
  have entry (j) : Left.lift d w B (Pi.single j 1) ∈ ℂ ∙ P.Q.A :=
    P.unique _ (fun T ht => Left.lift_mem d w B (Pi.single j 1) T (sub ht))
  choose f hf using fun j => Submodule.mem_span_singleton.mp (entry j)
  have free (u) : (second_product d w u B).val = vecMulVec (P.Q.A *ᵥ u) f := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Frame.outer_mulVec,dotProduct_single_one,← smul_mulVec,hf,Left.applied]
    rfl
  have non : f ≠ 0 := by
    intro e
    apply hb
    apply second_zero d w R.covers R.nonzero R.generic.1
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d w w B).val = 0
    simp [free,e]
  have kill : f ⬝ᵥ w = 0 := by
    have h : (second_product d w w B).val *ᵥ w = 0 := (second_product d w w B).property
    rw [free,Frame.outer_mulVec] at h
    apply (smul_eq_zero.mp h).resolve_right
    intro z
    exact R.generic.1 (Matrix.mulVec_injective_of_isUnit
      (Matrix.vecMul_injective_iff_isUnit.mp (bijective P.Q.inv).1) (z.trans (mulVec_zero _).symm))
  refine ⟨f,non,kill,fun i => Submodule.mem_span_singleton.mpr ⟨B.val.2 i,?_⟩⟩
  funext a
  let u : Vec 3 ℂ := Pi.single a 1
  have he : beta d (second_product d w u B).val i = B.val.2 i * (u ⬝ᵥ point d w i) :=
    second_eval d w u i B
  rw [free,Frame.eval_row,dotProduct_mulVec] at he
  simpa [u,dotProduct_single,single_dotProduct] using he.symm

end Setup
end
end MatrixAlgebras.R017773.FixedCase

