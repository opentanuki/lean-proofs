import MatrixAlgebras.R017773.ClassRelations

/-! The six-label case would force a third independent relation in a
two-dimensional relation space. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21} {s : Vec 3 K}
variable (P : Setup d s) (x u v : Vec 3 K)

def v0 : Source s := ⟨P.v,P.sv⟩

def smaller : Source s × K →ₗ[K] Module.Dual K (Space P x) :=
  (joined P x u v).comp ((LinearMap.fst _ _ _).prod
    ((LinearMap.snd _ _ _).smulRight (v0 P)))

lemma small_le (inj : Function.Injective (smaller P x u v)) :
    3 + Module.finrank K (classCode P x).range ≤ (classLabels P x).card := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (classCode P x).range
  rw [show Module.finrank K (Space P x) = (classLabels P x).card by simp [Space]] at he
  have sub : (smaller P x u v).range ≤ (classCode P x).range.dualAnnihilator :=
    (LinearMap.range_comp_le_range _ _).trans (joined_le P x u v)
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_self] at le
  have hs := LinearMap.finrank_range_add_finrank_ker (row s)
  have hr := Submodule.finrank_le (row s).range
  rw [Module.finrank_self] at hr
  rw [show Module.finrank K (Vec 3 K) = 3 by simp [Vec]] at hs
  unfold Source at le
  omega

lemma by_test {C : Mat K} (hc : ∀ i ∈ P.J \ classLabels P x, gamma d i C = 0)
    {w : Vec 3 K} (hu : u ⬝ᵥ (C *ᵥ w) = 1) (hv : v ⬝ᵥ (C *ᵥ w) = 0)
    {i : P.J} (hi : P.rows x i ≠ 0) (hit : v ⬝ᵥ point d P.v i.val ≠ 0) :
    Function.Injective (smaller P x u v) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  let t : Source s := z.2 • v0 P
  have h := joined_zero P x u v (z.1,t) hz
  have first : z.1.val = 0 := by
    funext e
    let B := vecMulVec w (Pi.single e (1 : K))
    have left := Internal.pair (C := C) (d := d) (I := univ)
      (fun i hi => (hi (mem_univ _)).elim) u z.1.val B
    have right := Internal.pair (C := C) (d := d) (I := univ)
      (fun i hi => (hi (mem_univ _)).elim) v t.val B
    have eq := congrArg₂ (· + ·) left right
    rw [← sum_add_distrib,sum_eq_zero] at eq
    · unfold B at eq
      rw [Frame.outer_mulVec,single_dotProduct,one_mul,Frame.outer_mulVec,single_dotProduct,one_mul,
        mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,hu,hv,smul_zero,add_zero,
        smul_eq_mul,mul_one] at eq
      exact eq.symm
    intro j _
    rw [← add_mul,← add_mul]
    by_cases hj : j ∈ classLabels P x
    · rw [show b d u j z.1.val + b d v j t.val = 0 from h j hj,zero_mul,zero_mul]
    by_cases hj' : j ∈ P.J
    · rw [hc j (mem_sdiff.mpr ⟨hj',hj⟩),mul_zero]
    change (u ⬝ᵥ point d z.1.val j + v ⬝ᵥ point d t.val j) * _ * _ = _
    rw [P.zero j hj' _ z.1.property,P.zero j hj' _ t.property,dotProduct_zero,dotProduct_zero,
      add_zero,zero_mul,zero_mul]
  have eq := h _ ((class_iff x i).mpr hi)
  change u ⬝ᵥ (U d i.val *ᵥ z.1.val) + v ⬝ᵥ (U d i.val *ᵥ z.2 • P.v) = 0 at eq
  rw [first,mulVec_zero,dotProduct_zero,zero_add,mulVec_smul,dotProduct_smul,smul_eq_mul] at eq
  exact Prod.ext (Subtype.ext first) ((mul_eq_zero.mp eq).resolve_right hit)

lemma three_relations (sep : Separated P) (nz : P.rows x ≠ 0)
    {C : Mat K} (ne : C ≠ 0) (hc : ∀ i ∈ P.J \ classLabels P x, gamma d i C = 0) :
    3 + Module.finrank K (classCode P x).range ≤ (classLabels P x).card := by
  obtain ⟨w,hw⟩ : ∃ w, C *ᵥ w ≠ 0 := by
    by_contra! h
    exact ne (Matrix.ext_of_mulVec_single (fun i => by rw [h,zero_mulVec]))
  obtain ⟨i,hi,out⟩ := sep x nz _ hw
  obtain ⟨u,hu⟩ := unit hw
  rw [dotProduct_comm] at hu
  obtain ⟨v,hv,hit⟩ := Conductor.dual hw out
  exact small_le P x u v (by_test P x u v hc hu hv hi (by rw [hit]; exact one_ne_zero))

variable {X : Support 21} {B : Mat K} (A : AtomData d B X)
variable (P Q : Setup d A.y)

lemma not_six (hx : X ∈ parts d 1) (hs : IsSupport d B X)
    (hn : Q.v ∉ K ∙ P.v) (full : Full P) (sep : Separated P)
    (T : Two P Q) (large : 6 ≤ (classLabels P T.left.v).card) :
    7 ≤ (classLabels P T.left.v).card := by
  let x := T.left.v
  let O := P.J \ classLabels P x
  have sub : outer P Q T.l ⊆ O :=
    sdiff_subset_sdiff (Subset.refl P.J) T.left.sub
  have sz : O.card ≤ 12 := by
    unfold O x
    rw [card_sdiff_of_subset (class_sub _),full.labels]
    omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp T.right.nz
  have hit := class_exterior P Q T.l T.right ((class_iff _ i).mpr hi)
  rw [P.row_apply] at hi
  have big := seven_observed P Q T.l hn T.nl (x := T.right.v) ⟨i.val,hit,hi⟩
  obtain ⟨C,nc,_,hc⟩ := class_test P Q T.l hn sub big sz
  have h := three_relations P x sep T.left.nz nc hc
  exact (Nat.add_le_add_left (four_word A P hs hx T.left.nz large) 3).trans h

end
end MatrixAlgebras.R017773.RayDimension
