import MatrixAlgebras.R017773.Lifting
import MatrixAlgebras.R017773.PairLines

/-! The two-dimensional first conductor. Choose its first basis
word with full active support, retaining a prescribed second word. -/
namespace MatrixAlgebras.R017773.CubicCode
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.Lifting
set_option Elab.async false
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}

def secondSpan (d : SquareAlgorithm K 21) (v : Vec 3 K) (G : Support 21) :
    Submodule K (Fin 21 → K) := by
  classical
  exact Submodule.span K {f | ∃ u t z : Vec 3 K, f = fun i =>
    if i ∈ G then (u ⬝ᵥ point d v i) * (t ⬝ᵥ point d z i) else 0}

structure Pair (d : SquareAlgorithm K 21) (v : Vec 3 K) where
  R : Ready d v
  hd : Module.finrank K (D d v) = 2
  he : Module.finrank K (E d v) = 4
  non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C
  A : Triple K
  B : Triple K
  ha : A ∈ D d v
  hb : B ∈ D d v
  nb : B ≠ 0
  ind : A ∉ K ∙ B
  t : Fin 21 → K
  param : Fin 21 → K
  av : ∀ i a, gamma d i (A a) = t i * point d v i a
  bv : ∀ i a, gamma d i (B a) = t i * param i * point d v i a
  all : ∀ C ∈ D d v, support d C ⊆ support d A

lemma obtain_pair (R : Ready d v) (hd : Module.finrank K (D d v) = 2)
    (he : Module.finrank K (E d v) = 4)
    (non : ∀ C ∈ D d v, C ≠ 0 → ¬ planar d v C)
    {C : Triple K} (hc : C ∈ D d v) (nc : C ≠ 0) :
    ∃ F : Pair d v, F.B = C := by
  classical
  let W := ↥(D d v)
  let b : W := ⟨C,hc⟩
  have nb : b ≠ 0 := fun h => nc (congrArg Subtype.val h)
  let f (j : Fin 21 × Fin 3) : W →ₗ[K] K :=
    (External.gammaForm d j.1).comp ((LinearMap.proj j.2).comp (D d v).subtype)
  let J := {i // (f i).ker ≠ ⊤}
  let p : Option J → Submodule K W
    | none => K ∙ b
    | some i => (f i.val).ker
  have proper (i) : p i ≠ ⊤ := by
    cases i with
    | some j => exact j.property
    | none =>
      intro e
      have h := finrank_span_singleton (K := K) nb
      rw [show K ∙ b = ⊤ from e,finrank_top] at h
      exact (show (2 : ℕ) ≠ 1 by decide) (hd.symm.trans h)
  obtain ⟨X,hX⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p proper
  have ind : X.val ∉ K ∙ C := by
    intro h
    obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp h
    exact hX none (Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext he⟩)
  have all (L) (hL : L ∈ D d v) : support d L ⊆ support d X.val := by
    intro i hi
    obtain ⟨a,ha⟩ := (mem_support d _ _).mp hi
    have nt : (f (i,a)).ker ≠ ⊤ := by
      intro e
      have h : (⟨L,hL⟩ : W) ∈ (f (i,a)).ker := by rw [e]; exact Submodule.mem_top
      exact ha h
    exact (mem_support d _ i).mpr ⟨a,hX (some ⟨(i,a),nt⟩)⟩
  obtain ⟨t,ht⟩ := (first_iff _ _ R.nonzero _).mp X.property
  obtain ⟨u,hu⟩ := (first_iff _ _ R.nonzero _).mp hc
  have zero (i) (hi : t i = 0) : i ∉ support d X.val := by
    intro h
    obtain ⟨j,hj⟩ := (mem_support d _ _).mp h
    exact hj (by rw [ht,hi,zero_mul])
  refine ⟨⟨R,hd,he,non,X.val,C,X.property,hc,nc,ind,t,fun i => u i / t i,ht,?_,all⟩,rfl⟩
  intro i a
  by_cases n : t i = 0
  · rw [n,zero_mul,zero_mul]
    exact on_support d C a i (fun h => zero _ n (all _ hc h))
  rw [mul_div_cancel₀ _ n,hu]

namespace Pair
variable (F : Pair d v)

abbrev G := support d F.A

set_option linter.unusedSectionVars false in
lemma mem (i) : i ∈ F.G ↔ F.t i ≠ 0 := by
  constructor
  · intro hi ht
    obtain ⟨a,ha⟩ := (mem_support d _ _).mp hi
    exact ha (by rw [F.av,ht,zero_mul])
  intro h
  obtain ⟨k,hk⟩ := nonzero_coord (F.R.nonzero i)
  exact (mem_support d _ i).mpr ⟨k,by rw [F.av]; exact mul_ne_zero h hk⟩

lemma mem_second (i) : i ∈ support d F.B ↔ i ∈ F.G ∧ F.param i ≠ 0 := by
  rw [F.mem]
  constructor
  · intro hi
    obtain ⟨a,ha⟩ := (mem_support d _ _).mp hi
    rw [F.bv] at ha
    exact mul_ne_zero_iff.mp (left_ne_zero_of_mul ha)
  rintro ⟨h,h'⟩
  obtain ⟨k,hk⟩ := nonzero_coord (F.R.nonzero i)
  exact (mem_support d _ i).mpr ⟨k,by rw [F.bv]; exact mul_ne_zero (mul_ne_zero h h') hk⟩

include F in
set_option linter.unusedSectionVars false in
lemma tests : Lifting.tests d v = E d v :=
  tests_eq F.R.generic.1 F.R.nonzero (by rw [F.hd]; decide) F.non (by rw [F.hd,F.he])

include F in
lemma lower : 12 + Module.finrank K (residual d v) ≤ Module.finrank K (lifted d v) := by
  have h := Lifting.lower F.R.generic.1 F.R.nonzero
  rw [F.tests,F.he] at h
  exact h

end Pair

end
end MatrixAlgebras.R017773.CubicCode

