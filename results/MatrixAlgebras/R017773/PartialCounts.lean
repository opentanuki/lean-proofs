import MatrixAlgebras.R017773.RectPhysical

/-!
Counts of matrix functionals needed to detect a plane of rows.
Equality means every functional vanishes on the annihilator.
-/
namespace MatrixAlgebras.R017773.Rect.Model
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence
set_option Elab.async false
noncomputable section
variable {K ι T : Type*} [Field K] [Fintype ι]
variable [AddCommGroup T] [Module K T]
variable (P : Model K ι T 3)

def outerMap {n : ℕ} (a : Vec n K) : Vec 3 K →ₗ[K] M K n 3 where
  toFun := vecMulVec a
  map_add' := vecMulVec_add a
  map_smul' t x := vecMulVec_smul t a x

lemma nine {J : Type*} [Fintype J] (F : Mat K →ₗ[K] J → K)
    (h : ∀ B, F B = 0 → B = 0) : 9 ≤ Fintype.card J ∧
    (Fintype.card J ≤ 9 → Function.Surjective F) := by
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  have l := LinearMap.finrank_le_finrank_of_injective inj
  simp [Mat,Module.finrank_matrix] at l
  refine ⟨l,fun n => LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Mat,Module.finrank_matrix,l.antisymm n]

lemma six {J : Type*} [Fintype J] {t : Vec 3 K} (nt : t ≠ 0)
    (F : Mat K →ₗ[K] J → K)
    (h : ∀ B, F B = 0 → ∀ s : Vec 3 K, s ⬝ᵥ t = 0 → ∀ z, s ⬝ᵥ (B *ᵥ z) = 0) :
    6 ≤ Fintype.card J ∧ (Fintype.card J ≤ 6 → ∀ d, F (vecMulVec t d) = 0) := by
  have sub : F.ker ≤ (outerMap t).range := by
    intro B hb
    choose d hd using fun j : Fin 3 => Submodule.mem_span_singleton.mp
      (Extras.vector_in_line nt (v := B *ᵥ Pi.single j 1)
        (fun s hs => h B hb s hs (Pi.single j 1)))
    refine ⟨d, Matrix.ext_of_mulVec_single fun j => ?_⟩
    change vecMulVec t d *ᵥ _ = _
    rw [outer,dotProduct_single,mul_one,hd]
  have k := Submodule.finrank_mono sub
  have l : Module.finrank K (↥((outerMap t).range : Submodule K (Mat K))) ≤ Module.finrank K (Vec 3 K) := (outerMap t).finrank_range_le
  have m := F.finrank_range_add_finrank_ker
  have n := Submodule.finrank_le F.range
  rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at m
  rw [Module.finrank_fintype_fun_eq_card] at n
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at l
  have kl := k.trans l
  refine ⟨by omega,fun le d => ?_⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (l.trans (by omega))
  change vecMulVec t d ∈ F.ker
  rw [eq]
  exact ⟨d,rfl⟩

def read (I : Finset ↥P.active) : Mat K →ₗ[K] ↥I → K :=
  LinearMap.pi fun i => P.β i.val.val

lemma read_zero (I : Finset ↥P.active) {B : Mat K} :
    P.read I B = 0 ↔ ∀ i ∈ I, P.β i.val B = 0 :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h _ i.property⟩

lemma fullRead (I : Finset ↥P.active)
    (h : ∀ B, (∀ i ∈ I, P.β i.val B = 0) → B = 0) :
    9 ≤ I.card ∧ (I.card ≤ 9 → Function.Surjective (P.read I)) := by
  simpa only [Fintype.card_coe] using nine (P.read I) (fun B hb => h B ((P.read_zero I).mp hb))

lemma plane (I : Finset ↥P.active) {t : Vec 3 K} (nt : t ≠ 0)
    (h : ∀ B, (∀ i ∈ I, P.β i.val B = 0) →
      ∀ s : Vec 3 K, s ⬝ᵥ t = 0 → ∀ z, s ⬝ᵥ (B *ᵥ z) = 0) :
    6 ≤ I.card ∧ (I.card ≤ 6 → ∀ d, P.read I (vecMulVec t d) = 0) := by
  simpa only [Fintype.card_coe] using six nt (P.read I) (fun B hb => h B ((P.read_zero I).mp hb))

lemma transPlane (I : Finset ↥P.active) {t : Vec 3 K} (nt : t ≠ 0)
    (h : ∀ B, (∀ i ∈ I, P.β i.val B = 0) →
      ∀ s : Vec 3 K, s ⬝ᵥ t = 0 → B *ᵥ s = 0) :
    6 ≤ I.card ∧ (I.card ≤ 6 → ∀ d, P.read I (vecMulVec d t) = 0) := by
  let F := (P.read I).comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have h' : ∀ B, F B = 0 → ∀ s : Vec 3 K, s ⬝ᵥ t = 0 → ∀ z, s ⬝ᵥ (B *ᵥ z) = 0 := by
    intro B hb s hs z
    have e := h Bᵀ ((P.read_zero I).mp hb) s hs
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,e,zero_dotProduct]
  have hh := six nt F h'
  rw [Fintype.card_coe] at hh
  refine ⟨hh.1, fun n d => ?_⟩
  rw [← transpose_vecMulVec]
  exact hh.2 n d

lemma three (I : Finset ↥P.active) {s : Vec 3 K} (ns : s ≠ 0)
    (h : ∀ B, (∀ i ∈ I, P.β i.val B = 0) → ∀ z, s ⬝ᵥ (B *ᵥ z) = 0) :
    3 ≤ I.card := by
  obtain ⟨x,hx⟩ := Joint.normalize ns
  let F := (P.read I).comp (outerMap x)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro d hd
    funext j
    have eq := h (vecMulVec x d) ((P.read_zero I).mp hd) (Pi.single j 1)
    rw [outer,dotProduct_single,mul_one,dotProduct_smul,dotProduct_comm,hx,smul_eq_mul,mul_one] at eq
    exact eq
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end
end MatrixAlgebras.R017773.Rect.Model

