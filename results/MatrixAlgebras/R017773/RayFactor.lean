import MatrixAlgebras.R017773.RayObstruction

/-! A nonzero quadratic vanishing on an entire projective line
is the product of two nonzero linear forms. -/
namespace MatrixAlgebras.R017773.RayDimension
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
variable {F : Mat K} {p q l : Vec 3 K}

omit [CharZero K] in
lemma quad_sum (F : Mat K) (x y : Vec 3 K) (a b : K) :
    quad F (a • x + b • y) = a*a*quad F x +
      a*b*(x ⬝ᵥ (F *ᵥ y) + y ⬝ᵥ (F *ᵥ x)) + b*b*quad F y := by
  simp only [quad,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

lemma entire_span (he : Entire F p q) (a b : K) : quad F (a • p + b • q) = 0 := by
  have h0 : quad F p = 0 := by simpa using he 0
  have h1 := quad_sum F p q 1 1
  have h2 := quad_sum F p q 1 (-1)
  rw [one_smul,he,h0] at h1 h2
  have hc : quad F q = 0 := by linear_combination (-1/2)*h1 + (-1/2)*h2
  have hc' : p ⬝ᵥ (F *ᵥ q) + q ⬝ᵥ (F *ᵥ p) = 0 := by
    rw [hc] at h1
    simpa using h1.symm
  rw [quad_sum,h0,hc,hc']
  ring

lemma quad_not_zero (hn : F ≠ 0) (sym : Fᵀ = F) : ¬ ∀ x : Vec 3 K, quad F x = 0 := by
  intro h
  apply hn
  ext a b
  have ht := quad_sum F (Pi.single a 1) (Pi.single b 1) 1 1
  have hs : F b a = F a b := congrArg (fun M : Mat K => M a b) sym
  simp [h,single_dotProduct,hs] at ht
  exact (mul_eq_zero.mp ((two_mul (F a b)).trans ht.symm)).resolve_left (by norm_num)

omit [CharZero K] in
lemma unit (hl : l ≠ 0) : ∃ w, l ⬝ᵥ w = 1 := by
  obtain ⟨a,ha⟩ := nonzero_coord hl
  exact ⟨(l a)⁻¹ • Pi.single a 1,by simp [dotProduct_smul,dotProduct_single,ha]⟩

lemma factor (hn : F ≠ 0) (sym : Fᵀ = F) (he : Entire F p q)
    (hp : p ≠ 0) (hq : q ∉ K ∙ p) :
    ∃ l r : Vec 3 K, l ≠ 0 ∧ r ≠ 0 ∧ (∀ x, quad F x = (l ⬝ᵥ x) * (r ⬝ᵥ x)) ∧
      l ⬝ᵥ p = 0 ∧ l ⬝ᵥ q = 0 := by
  obtain ⟨l,hl,lp,lq⟩ := common_kernel (row p) (row q)
  rw [Placement.row_apply,dotProduct_comm] at lp lq
  obtain ⟨w,hw⟩ := unit hl
  let r := F *ᵥ w + w ᵥ* F - quad F w • l
  have vanish (x) (hx : l ⬝ᵥ x = 0) : quad F x = 0 := by
    obtain ⟨u,v,t,rfl⟩ := Internal.basis (show l ⬝ᵥ w ≠ 0 by rw [hw]; exact one_ne_zero)
      lp lq hp hq x
    have hu : u = 0 := by simpa [dotProduct_add,dotProduct_smul,hw,lp,lq] using hx
    rw [hu,zero_smul,zero_add,entire_span he]
  have equation (x : Vec 3 K) : quad F x = (l ⬝ᵥ x) * (r ⬝ᵥ x) := by
    have h := quad_sum F x w 1 (-(l ⬝ᵥ x))
    rw [one_smul,vanish _ (by simp [dotProduct_add,dotProduct_smul,hw])] at h
    unfold r
    rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (F *ᵥ w),
      ← dotProduct_mulVec]
    linear_combination -h
  refine ⟨l,r,hl,?_,equation,lp,lq⟩
  intro hr
  exact quad_not_zero hn sym (by intro x; rw [equation,hr,zero_dotProduct,mul_zero])

end
end MatrixAlgebras.R017773.RayDimension
