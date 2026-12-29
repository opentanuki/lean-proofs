import MatrixAlgebras.R017773.ProjectedWitness
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Cutting both outer directions of the first factor produces the
two-by-two-by-three product. The other inputs can be adjusted by
arbitrary linear substitutions in the two unused directions. -/
namespace MatrixAlgebras.R017773.RectCut
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedWitness MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.Few
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}

abbrev TwoMat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def Eleven (K : Type*) [Field K] : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : ι → TwoMat K)
    (β : ι → Restriction K →ₗ[K] K) (γ : ι → Lift K →ₗ[K] K),
    (∀ (u z : Vec 2 K) (B : Restriction K) (C : Lift K),
      ∑ i, (u ⬝ᵥ (U i *ᵥ z)) * β i B * γ i C = u ⬝ᵥ (C *ᵥ (B *ᵥ z))) →
    11 ≤ Fintype.card ι

structure Axes (s : Vec 3 K) where
  into : Restriction K
  back : Lift K
  dual : back * into = 1
  zero : s ᵥ* into = 0

variable {s a : Vec 3 K}

lemma axes : Nonempty (Axes s) := by
  obtain ⟨v,hv,hsv,_⟩ := common_kernel (row s) (row s)
  obtain ⟨w,hsw,hn⟩ := Internal.perpendicular (a := s) hv
  have hw : w ≠ 0 := fun h => hn (by rw [h]; exact Submodule.zero_mem _)
  obtain ⟨f,fw,fv⟩ := Conductor.dual hw (fun h => hn (Extras.reverse_line hv h))
  obtain ⟨g,gv,gw⟩ := Conductor.dual hv hn
  let E : Restriction K := Matrix.of fun i j => ![v,w] j i
  let F : Lift K := Matrix.of fun i j => ![f,g] i j
  refine ⟨⟨E,F,?_,?_⟩⟩
  · ext i j
    change ![f,g] i ⬝ᵥ ![v,w] j = _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp [fv,fw,gv,gw]
  · funext j
    change s ⬝ᵥ ![v,w] j = 0
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact hsv
    · exact hsw

structure EraseB (d : SquareAlgorithm K 21) (s : Vec 3 K) (I : Support 21) where
  edit : Mat K →ₗ[K] Mat K
  preserve : ∀ B z, s ⬝ᵥ z = 0 → edit B *ᵥ z = B *ᵥ z
  zero : ∀ B, ∀ i ∈ I, beta d (edit B) i = 0

structure EraseC (d : SquareAlgorithm K 21) (a : Vec 3 K) (I : Support 21) where
  edit : Mat K →ₗ[K] Mat K
  preserve : ∀ C u, u ⬝ᵥ a = 0 → u ᵥ* edit C = u ᵥ* C
  zero : ∀ C, ∀ i ∈ I, gamma d i (edit C) = 0

variable (A : Axes a) (S : Axes s)
variable {I H L : Support 21} (M : EraseB d s I) (N : EraseC d a H)

def U' (d : SquareAlgorithm K 21) (i : Fin 21) : TwoMat K := A.intoᵀ * U d i * S.into

def beta' (i : Fin 21) : Restriction K →ₗ[K] K :=
  (betaForm d i).comp (M.edit.comp (mulRightLinearMap (Fin 3) K S.back))

def gamma' (i : Fin 21) : Lift K →ₗ[K] K :=
  (gammaForm d i).comp (N.edit.comp (mulLeftLinearMap (Fin 3) K A.backᵀ))

lemma column (z : Vec 2 K) : s ⬝ᵥ (S.into *ᵥ z) = 0 := by
  rw [dotProduct_mulVec,S.zero,zero_dotProduct]

lemma testRow (u : Vec 2 K) : (u ᵥ* A.intoᵀ) ⬝ᵥ a = 0 := by
  rw [← dotProduct_mulVec,Matrix.mulVec_transpose,A.zero,dotProduct_zero]

lemma pairing (u z : Vec 2 K) (B : Restriction K) (C : Lift K) :
    (∑ i, (u ⬝ᵥ (U' A S d i *ᵥ z)) * beta' S M i B * gamma' A N i C) =
      u ⬝ᵥ (C *ᵥ (B *ᵥ z)) := by
  have he := Internal.pair (d := d) (I := univ) (C := N.edit (A.backᵀ * C))
    (fun i hi => (hi (mem_univ _)).elim) (u ᵥ* A.intoᵀ) (S.into *ᵥ z) (M.edit (B * S.back))
  have eq (i : Fin 21) : (u ⬝ᵥ (U' A S d i *ᵥ z)) = b d (u ᵥ* A.intoᵀ) i (S.into *ᵥ z) := by
    rw [U',b,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
  simp_rw [eq]
  refine he.trans ?_
  rw [M.preserve _ _ (column S z),mulVec_mulVec z,Matrix.mul_assoc,S.dual,Matrix.mul_one,
    dotProduct_mulVec,N.preserve _ _ (testRow A u),vecMul_vecMul,← Matrix.mul_assoc,
    ← transpose_mul,A.dual,transpose_one,Matrix.one_mul,← dotProduct_mulVec]

def Gone (d : SquareAlgorithm K 21) (s a : Vec 3 K) (i : Fin 21) : Prop :=
  ∀ z, s ⬝ᵥ z = 0 → U d i *ᵥ z ∈ K ∙ a

include M N in
lemma lower_bound (eleven : Eleven K)
    (covered : ∀ i ∉ L, Gone d s a i ∨ i ∈ I ∨ i ∈ H) : 11 ≤ L.card := by
  obtain ⟨A⟩ := axes (s := a)
  obtain ⟨S⟩ := axes (s := s)
  rw [← Fintype.card_coe]
  apply eleven (fun i : L => U' A S d i.val) (fun i => beta' S M i.val)
    (fun i => gamma' A N i.val)
  intro u z B C
  let wt := fun i => (u ⬝ᵥ (U' A S d i *ᵥ z)) * beta' S M i B * gamma' A N i C
  change (∑ i : L, wt i.val) = _
  rw [sum_coe_sort L wt,sum_subset (subset_univ L) (fun i _ hi => ?_)]
  · exact pairing A S M N u z B C
  unfold wt
  rcases covered i hi with ga | bi | ci
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (ga _ (column S z))
    rw [U',← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← hc,dotProduct_smul,
      testRow,smul_zero,zero_mul,zero_mul]
  · rw [show beta' S M i B = 0 from M.zero _ i bi,mul_zero,zero_mul]
  · rw [show gamma' A N i C = 0 from N.zero _ i ci,mul_zero]

end
end MatrixAlgebras.R017773.RectCut
