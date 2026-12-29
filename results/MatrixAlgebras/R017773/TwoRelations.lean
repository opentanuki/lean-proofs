import MatrixAlgebras.R017773.TwoRow

/-! Tests with image in the row kernel give relations on the
degree-two products. Their dimension is at least six minus the
number of independent tests on the complementary labels. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Frontier MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Placement
noncomputable section
variable {K : Type*} [NontriviallyNormedField K]
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable (F : Pair d v) (s : Vec 3 K) (ns : s ≠ 0)
variable (h : ∀ u, ∃ x, combine (C:=F.B) u = vecMulVec x s)

abbrev code := secondSpan d v F.G

def compress (J : Support 21) : ↥(code F) →ₗ[K] (↥J → K) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp (code F).subtype

def along (s : Vec 3 K) : Mat K →ₗ[K] Vec 3 K where
  toFun C := s ᵥ* C
  map_add' := fun _ _ => vecMul_add _ _ _
  map_smul' := fun _ _ => vecMul_smul _ _ _

def gate (J : Support 21) : ↥(along s).ker →ₗ[K] Module.Dual K (↥J → K) where
  toFun T := {
    toFun w := ∑ i : J, F.t i.val * F.param i.val * betaForm d i.val T.val * w i
    map_add' x y := by simp [mul_add,sum_add_distrib]
    map_smul' a x := by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring }
  map_add' T S := by
    apply LinearMap.ext
    intro w
    simp [mul_add,add_mul,sum_add_distrib]
  map_smul' a T := by
    apply LinearMap.ext
    intro w
    change (∑ i : J, F.t i.val * F.param i.val * betaForm d i.val (a • T.val) * w i) =
        a * ∑ i : J, F.t i.val * F.param i.val * betaForm d i.val T.val * w i
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]; ring

variable {J : Support 21} (keep : core F ⊆ J)
include keep in
lemma gate_kernel [IsAlgClosed K] : Module.finrank K (gate F s J).ker ≤ delta F := by
  let f := (along s).ker.subtype.comp (gate F s J).ker.subtype
  have sub : f.range ≤ space F := by
    rintro _ ⟨T,rfl⟩
    intro i hi
    have mem : i ∈ core F := by_contra fun h => hi (mem_compl.mpr h)
    let j : J := ⟨i,keep mem⟩
    obtain ⟨nz,nt⟩ := (F.mem_second _).mp mem
    have e := congrArg (fun g : Module.Dual K (↥J → K) => g (Pi.single j 1))
      (LinearMap.mem_ker.mp T.property)
    change (∑ k : J, F.t k.val * F.param k.val * betaForm d k.val T.val.val *
      (Pi.single j 1 : ↥J → K) k) = 0 at e
    simp [Pi.single_apply,j] at e
    have eq : F.t i * F.param i * betaForm d i T.val.val = 0 := by
      simpa [mul_eq_zero] using e
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero ((F.mem i).mp nz) nt)
  have h := Submodule.finrank_mono sub
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  rw [LinearMap.finrank_range_of_inj inj] at h
  exact h

variable [IsAlgClosed K]
include h keep in
lemma gate_orthogonal (inside : J ⊆ F.G) :
    (gate F s J).range ≤ (compress F J).range.dualAnnihilator := by
  classical
  rintro _ ⟨T,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨w,rfl⟩
  let read : (Fin 21 → K) →ₗ[K] (↥J → K) := LinearMap.pi fun i => LinearMap.proj i.val
  let f := (gate F s J T).comp read
  have sub : code F ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,b,z,rfl⟩
    let test := combine (C:=F.B) u
    let e := fun i => (b ⬝ᵥ point d z i) * beta d T.val i * gamma d i test
    have vanish : (∑ i ∈ J, e i) = 0 := by
      have supp : Internal.Supported d J test := by
        intro i hi
        change gamma d i (combine (C:=F.B) u) = 0
        rw [eval]
        have ne : F.t i * F.param i = 0 := by
          by_contra n
          exact hi (keep ((F.mem_second _).mpr
            ⟨(F.mem _).mpr (left_ne_zero_of_mul n),right_ne_zero_of_mul n⟩))
        rw [ne,zero_mul]
      have eq := Internal.pair supp b z T.val
      obtain ⟨x,hx⟩ := h u
      refine Eq.trans eq ?_
      rw [show test = _ from hx,Frame.outer_mulVec,dotProduct_mulVec,
        show s ᵥ* T.val = 0 from T.property,zero_dotProduct,zero_smul,dotProduct_zero]
    change (∑ i : J, F.t i.val * F.param i.val * betaForm d i.val T.val *
      (if i.val ∈ F.G then (u ⬝ᵥ point d v i.val) * (b ⬝ᵥ point d z i.val) else 0)) = 0
    rw [← sum_coe_sort J e] at vanish
    apply Eq.trans _ vanish
    apply sum_congr rfl
    intro i _
    rw [ite_eq_left (inside i.property)]
    unfold e test
    rw [eval,show betaForm d i.val T.val = beta d T.val i.val from rfl]
    ring
  exact sub w.property

include h keep in
lemma test_estimate (inside : J ⊆ F.G) (inj : Function.Injective (compress F J)) :
    Module.finrank K (code F) + 6 ≤ J.card + delta F := by
  have le := Submodule.finrank_mono (gate_orthogonal F s h keep inside)
  have hf := Subspace.finrank_add_finrank_dualAnnihilator_eq (compress F J).range
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_coe] at hf
  have hg := (gate F s J).finrank_range_add_finrank_ker
  have hk := gate_kernel F s keep
  have he := (along s).finrank_range_add_finrank_ker
  have hs := Submodule.finrank_le (along s).range
  rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at he
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at hs
  omega

end
end MatrixAlgebras.R017773.TwoImage
