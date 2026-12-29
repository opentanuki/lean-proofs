import MatrixAlgebras.R017773.FixedCase

/-! At most four distinct parameters can have their square in the
transformed four-space of tests. Two linear forms separate any
desired square from four others. -/
namespace MatrixAlgebras.R017773.FixedCase.Setup
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Frontier
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : SquareAlgorithm ℂ 21} {v : Vec 3 ℂ} (P : Setup d v)

def transformed : Submodule ℂ (Mat ℂ) := (E d v).map (LinearMap.mulRight ℂ P.Q.A)

def square (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) (i : Fin 21) :=
  vecMulVec (point d v i) (point d v i)

def squareEval (r s : Vec 3 ℂ) : Mat ℂ →ₗ[ℂ] ℂ where
  toFun C := (r ᵥ* C) ⬝ᵥ s
  map_add' C T := by rw [vecMul_add,add_dotProduct]
  map_smul' t C := by rw [vecMul_smul,smul_dotProduct]; rfl

lemma square_eval (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) (r s) (i : Fin 21) :
    squareEval r s (square d v i) = (r ⬝ᵥ point d v i) * (s ⬝ᵥ point d v i) := by
  change (r ᵥ* vecMulVec _ _) ⬝ᵥ s = _
  rw [vecMul_vecMulVec,smul_dotProduct,dotProduct_comm _ s,smul_eq_mul]

lemma no_five (S : Finset ℂ) (five : S.card = 5)
    (j : ↥S → Fin 21) (act : ∀ i, j i ∈ P.F.G)
    (coord : ∀ i, P.F.param (j i) = i.val)
    (inside : ∀ i, square d v (j i) ∈ P.transformed) : False := by
  classical
  let B (i : S) : ↥P.transformed := ⟨_,inside i⟩
  have ind : LinearIndependent ℂ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have four : (univ.erase i).card = 4 := by simp [card_erase_of_mem,five]
    obtain ⟨a,b,c,e,_,_,_,_,_,_,eq⟩ := card_eq_four.mp four
    have diff (k : S) (hk : k ∈ ({a,b,c,e} : Finset S)) :
        P.F.param (j i) ≠ P.F.param (j k) := by
      rw [← eq] at hk
      rw [coord,coord]
      exact fun h => (mem_erase.mp hk).1 (Subtype.ext h.symm)
    obtain ⟨r,ri,ra,rb⟩ := P.F.interp (act i) (act a) (act b)
      (diff _ (by simp)) (diff _ (by simp))
    obtain ⟨s,si,sc,se⟩ := P.F.interp (act i) (act c) (act e)
      (diff _ (by simp)) (diff _ (by simp))
    let g := (squareEval r s).comp P.transformed.subtype
    have z := congrArg g hf
    rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ _)] at z
    · rw [map_smul,smul_eq_mul] at z
      change f i * squareEval r s (square d v (j i)) = 0 at z
      rw [square_eval] at z
      exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero ri si)
    intro k _ ne
    rw [map_smul]
    change f k • squareEval r s (square d v (j k)) = 0
    rw [square_eval]
    have mem : k ∈ univ.erase i := mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [eq] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [ra,rb,sc,se]
  have bound : Module.finrank ℂ P.transformed ≤ 4 :=
    (Submodule.finrank_map_le _ _).trans P.F.he.le
  have h := ind.fintype_card_le_finrank
  rw [Fintype.card_coe,five] at h
  omega

lemma square_limit (J : Finset (Fin 21)) (sub : J ⊆ P.F.G)
    (inside : ∀ i ∈ J, square d v i ∈ P.transformed) : J.card ≤ 8 := by
  classical
  let I := J.image P.F.param
  have count : I.card ≤ 4 := by
    by_contra! h
    obtain ⟨S,st,five⟩ := exists_subset_card_eq (show 5 ≤ I.card from h)
    choose j hj he using fun i : S => mem_image.mp (st i.property)
    exact P.no_five S five j (fun i => sub (hj i)) he (fun i => inside _ (hj i))
  let fiber (t : ℂ) := J.filter (fun i => P.F.param i = t)
  have le (t) (ht : t ∈ I) : (fiber t).card ≤ 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    apply (Narrow.every d).2.1 _ (P.F.R.nonzero i)
    intro j hj z
    obtain ⟨h,he⟩ := mem_filter.mp hj
    exact Submodule.mem_span_singleton_trans (P.fixed _ (sub h) z)
      ((P.F.parameter_iff (sub hi) (sub h)).mp he.symm)
  have cover : J ⊆ I.biUnion fiber := fun i hi => mem_biUnion.mpr
    ⟨P.F.param i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum le))
  rw [sum_const,smul_eq_mul] at h
  omega

lemma separate_squares :
    ∃ L : Mat ℂ →ₗ[ℂ] ℂ, (∀ C ∈ E d v, L (C * P.Q.A) = 0) ∧
      ∀ i, L (square d v i) = 0 → square d v i ∈ P.transformed := by
  classical
  let A := P.transformed.dualAnnihilator
  let f (i : Fin 21) : ↥A →ₗ[ℂ] ℂ :=
    { toFun := fun t => t.val (square d v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J := {i // (f i).ker ≠ ⊤}
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : J => (f i.val).ker) (fun i => i.property)
  refine ⟨t.val,fun C hC => (Submodule.mem_dualAnnihilator _).mp t.property _ ⟨C,hC,rfl⟩,
    fun i hi => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_⟩
  intro s hs
  have eq : (f i).ker = ⊤ := by_contra fun hn => ht ⟨i,hn⟩ hi
  exact (show (⟨s,hs⟩ : ↥A) ∈ (f i).ker by rw [eq]; exact Submodule.mem_top)

end
end MatrixAlgebras.R017773.FixedCase.Setup
