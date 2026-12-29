import MatrixAlgebras.R017773.ExteriorBound
import MatrixAlgebras.R017773.TwentyOne

/-!
Remaining alternatives at length 21. For a generic projection with
no atom in the third part there are four possible dimension pairs.
In particular d=3 forces z=0 and d=2 forces e=4. -/
namespace MatrixAlgebras.R017773.Frontier
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Near
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r} {v : Vec 3 K}

theorem plane (size : r ≤ 21) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (two : 2 ≤ Module.finrank K (D d v)) {u : Vec 3 K} (hu : u ≠ 0)
    (all : ∀ C ∈ D d v, ∀ i ∈ support d C, u ⬝ᵥ point d v i = 0) : Single d v := by
  obtain ⟨J,hJ,det⟩ := Sections.two size d u hu
  obtain ⟨I,sub,hI⟩ := exists_subset_card_eq (min_le_left J.card 1)
  have small : (J \ I).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨C,hC,hn,hz⟩ := pick d v hp I (by omega)
  have outside (i) (hi : i ∈ External.outside d u) : i ∉ support d C := by
    obtain ⟨z,hz⟩ := (External.mem_outside d).mp hi
    exact fun hs => hz (stationary hv hC u (all C hC) i hs z)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ : (J \ I).Nonempty := by
    by_contra empty
    apply ha
    apply det
    · exact fun i hi => on_support d C a i (outside i hi)
    intro i hi
    have mem : i ∈ I := by_contra fun h => empty ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
    exact on_support d C a i (hz i mem)
  refine ⟨C a,point d v j,ha,fun l hl => Extras.vector_in_line (hp j) ?_⟩
  intro t ht
  have zero : Physical.combine (C := C) t = 0 := by
    apply det
    · intro i hi
      exact (eval_zero d v hp hC t i).mpr fun hs => (outside i hi hs).elim
    intro i hi
    apply (eval_zero d v hp hC t i).mpr
    intro hs
    have mem : i ∈ J \ I := mem_sdiff.mpr ⟨hi,fun h => hz i h hs⟩
    rw [card_le_one.mp small i mem j hj]
    exact ht
  apply (combine_eval hp hC t l ((mem_support d C l).mpr ⟨a,hl⟩)).mp
  simp [zero,gamma]


theorem near_aux (P : Near.Basis d v) (size : r ≤ 21) (hv : Generic d v) (hp : ∀ i, point d v i ≠ 0)
    (small : Module.finrank K (E d v) ≤ Module.finrank K (D d v) + 1)
    (large : 2 ≤ Module.finrank K (D d v)) : Single d v := by
  by_contra none
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < P.S.card from by
    by_contra! h
    have all (i) (hi : i ∈ P.S) : v ⬝ᵥ point d v i = 0 :=
      (h.not_gt (card_pos.mpr ⟨i,hi⟩)).elim
    exact none (plane size hv hp large hv.1 (fun _ hC => P.project hv.1 hp hC (fun i hi _ => all i hi))))
  let i : P.S := ⟨l,hl⟩
  have ht : (P.T i).val ≠ 0 := by
    intro hz
    have h : gamma d i.val (P.T i).val = 1 := by
      rw [← P.eval,Near.Basis.T,LinearEquiv.apply_symm_apply,Pi.single_eq_same]
    simp [hz,gamma] at h
  obtain ⟨j,hj,hout⟩ : ∃ j, gamma d j (P.T i).val ≠ 0 ∧ point d v j ∉ K ∙ point d v i.val := by
    by_contra! h
    exact none ⟨_,_,ht,h⟩
  have sep : ∃ u : Vec 3 K, u ⬝ᵥ point d v j = 0 ∧ u ⬝ᵥ point d v i.val ≠ 0 := by
    by_contra! h
    exact hout (Extras.reverse_line (hp _) (Extras.vector_in_line (hp j) h))
  obtain ⟨u,hu,hu'⟩ := sep
  obtain ⟨w,hw,h₁,h₂⟩ := common_kernel (Placement.row (point d v i.val))
    (Placement.row (point d v j))
  have hwi : w ⬝ᵥ point d v i.val = 0 := (dotProduct_comm _ _).trans h₁
  have hwj : w ⬝ᵥ point d v j = 0 := (dotProduct_comm _ _).trans h₂
  have all (k) (hk : k ∈ P.S) : w ⬝ᵥ point d v k = 0 := by
    by_contra hne
    let t := (u ⬝ᵥ point d v k) / (w ⬝ᵥ point d v k)
    apply P.project_pair hv.1 hp small none i j hj (u - t • w) _ _ k hk
    · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hne,sub_self]
    · rw [sub_dotProduct,smul_dotProduct,hu,hwj,smul_zero,sub_zero]
    · rwa [sub_dotProduct,smul_dotProduct,hwi,smul_zero,sub_zero]
  exact none (plane size hv hp large hw (fun _ hC => P.project hv.1 hp hC (fun i hi _ => all i hi)))


def Cases (d e z : ℕ) : Prop :=
  (d = 0 ∧ e ≤ 1 ∧ z = 3) ∨
  (d = 1 ∧ 2 ≤ e ∧ e ≤ 4 ∧ z = 2) ∨
  (d = 2 ∧ e = 4 ∧ 1 ≤ z ∧ z ≤ 2) ∨
  (d = 3 ∧ e = 5 ∧ z = 0)

section
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [IsAlgClosed F]
variable {d : SquareAlgorithm F 21} {v : Vec 3 F}

/-- A single projection satisfying all the genericity conditions used
in the conductor, quadratic and exterior-square arguments. -/
structure Ready (d : SquareAlgorithm F 21) (v : Vec 3 F) : Prop where
  generic : Generic d v
  nonzero : ∀ i, point d v i ≠ 0
  covers : Covers d v
  regular : Regular d v
  stable : Quadrics.Stable d v
  good : Exterior.Good d v
  outside : Exterior.Outside d v

theorem ready (d : SquareAlgorithm F 21) : ∃ v, Ready d v := by
  obtain ⟨v,hv,cov,reg,hs,hg,ho⟩ := Exterior.exists_generic d
  have min := le_antisymm (tensorRank_le d) (TwentyOne.lower_bound F)
  exact ⟨v,hv,Nineteen.nonzero d v min hv,cov,reg,hs,hg,ho⟩

variable (R : Ready d v)

def noAtom (d : SquareAlgorithm F 21) : Prop := ¬ (parts d 2).Nonempty

include R in
omit [CompleteSpace F] [CharZero F] in
theorem no_single (none : noAtom d) : ¬ Single d v := by
  rintro ⟨_,_,ht,hr⟩
  exact none (atom_of_point (Line.lineCap d le_rfl) R.generic ht hr)

include R in
theorem reduced (none : noAtom d) :
    Cases (Module.finrank F (D d v)) (Module.finrank F (E d v)) (Module.finrank F (Z d v)) := by
  have hv := R.generic.1
  have hu := Five.bound d v le_rfl hv R.regular R.covers
  have hl := TwoConductors.length_21 v d
  have le := Nineteen.first_le d v hv R.nonzero
  have hz := ZThree.upper d v R.stable hv R.nonzero R.covers
  have one := Joint.z_three hv R.nonzero R.covers R.stable
  have four := Exterior.four le_rfl hv R.good R.outside R.nonzero R.covers
  have n := no_single R none
  have many (two : 2 ≤ Module.finrank F (D d v)) :
      Module.finrank F (D d v) + 2 ≤ Module.finrank F (E d v) := by
    obtain ⟨P⟩ := Near.basis d v hv
    by_contra! h
    exact n (near_aux P le_rfl R.generic R.nonzero (by omega) two)
  have pos (h : 1 ≤ Module.finrank F (D d v)) : 2 ≤ Module.finrank F (E d v) := by
    by_contra! he
    exact n (Joint.single hv R.nonzero (by omega) h)
  unfold Cases
  omega

end

end
end MatrixAlgebras.R017773.Frontier

