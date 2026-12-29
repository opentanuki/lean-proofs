import MatrixAlgebras.R017773.PlaneRelations

/-! A pure product in the span of the first two factors may replace
any product with nonzero coordinate. Only third factors elsewhere in
the expansion change. -/
namespace MatrixAlgebras.R017773.PlaneFirst
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.Joint
open MatrixAlgebras.R017773.External MatrixAlgebras.R017773.Internal
set_option Elab.async false
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
variable {d : SquareAlgorithm K r}

def flatten (M : Mat K) : Vec (3*3) K := fun x =>
  M (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

lemma replace_pair (A L : Mat K) (f : Fin r → K) (j : Fin r) (nz : f j ≠ 0)
    (he : ∀ a b c e, A a b * L c e = ∑ i, U d i a b * V d i c e * f i) :
    ∃ d' : SquareAlgorithm K r, U d' j = A ∧ ∀ i, i ≠ j → U d' i = U d i := by
  let t := (f j)⁻¹ • d.c j
  let a := fun i => if i = j then flatten A else d.a i
  let b := fun i => if i = j then flatten L else d.b i
  let c := fun i => if i = j then t else d.c i - f i • t
  have coeff (x y z) : (Tensor.matMul (R := K) 3 3 3) x y z =
      ∑ i, a i x * b i y * c i z := by
    have xy : flatten A x * flatten L y = ∑ i, d.a i x * d.b i y * f i := by
      obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨c,e⟩,rfl⟩ := finProdFinEquiv.surjective y
      simpa [flatten,U,V] using he a b c e
    have eq (i) : a i x * b i y * c i z =
        d.a i x * d.b i y * d.c i z - d.a i x * d.b i y * f i * t z +
          (if i = j then flatten A x * flatten L y * t z else 0) := by
      by_cases ij : i = j
      · subst i
        simp only [a,b,c,ite_true]
        rw [show d.a j x * d.b j y * f j * t z = d.a j x * d.b j y * d.c j z by
          unfold t; rw [mul_assoc,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ nz],
          sub_self,zero_add]
      simp only [a,b,c,ij,ite_false,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← xy]
    simp [d.coefficients]
  refine ⟨⟨a,b,c,coeff⟩,?_,?_⟩
  · ext x y
    simp [U,flatten,a]
  intro i hi
  ext x y
  simp [U,a,hi]

section
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable (P : Setup d v) (p q : Vec 3 K)

def off_weight (i : Fin 21) : K := by
  classical
  exact if b d q i v = 0 then 0 else gamma d i (T P p)

lemma component {a : Vec 3 K} (u z : Vec 3 K) (B : Mat K)
    (h : ∀ y, P.l ⬝ᵥ y = 0 → q ⬝ᵥ y = 0 → y ∈ K ∙ a)
    (eq : p ᵥ* T P q = 0)
    (j) (hj : j ∈ P.G) (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    (ua : u ⬝ᵥ a = 0) :
    (∑ i, b d u i z * beta d B i * off_weight P p q i) = 0 := by
  classical
  have on (y : Vec 3 K) (hy : y ∈ K ∙ a) : u ⬝ᵥ y = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [dotProduct_smul,ua,smul_zero]
  have all : Supported d univ (T P p) := fun _ hi => (hi (mem_univ _)).elim
  have kill : u ⬝ᵥ (T P p *ᵥ (B *ᵥ z)) = 0 := by
    apply on
    apply h _ (Internal.image (supp P p) P.sub _)
    rw [dotProduct_mulVec,exchange P,eq,zero_dotProduct]
  rw [← kill,← Internal.pair all]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P.G
  · by_cases qi : b d q i v = 0
    · have ui : b d u i z = 0 := on _ (root_image eq hj pj qj h i hi qi z)
      rw [ui,zero_mul,zero_mul,zero_mul]
    rw [off_weight,ite_eq_right qi]
  simp [off_weight,supp P p i hi]

lemma collapse (z : Vec 3 K) (B : Mat K)
    (eq : p ᵥ* T P q = 0)
    (j) (hj : j ∈ P.G) (qj : b d q j v ≠ 0) :
    b d p j v * (∑ i, b d p i z * beta d B i * off_weight P p q i) =
      b d p j z * (∑ i, b d p i v * beta d B i * off_weight P p q i) := by
  classical
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P.G
  · by_cases qi : b d q i v = 0
    · simp [off_weight,qi]
    rw [← mul_assoc,← mul_assoc,← mul_assoc (b d p j z),← mul_assoc (b d p j z),
      scaled eq hj z i hi qi qj]
  simp [off_weight,supp P p i hi]

end

section
variable {d : SquareAlgorithm K 21} {v : Vec 3 K}
variable {P : Setup d v} {p q a : Vec 3 K}

lemma coefficient (eq : p ᵥ* T P q = 0)
    (j) (hj : j ∈ P.G) (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    (h : ∀ y, P.l ⬝ᵥ y = 0 → q ⬝ᵥ y = 0 → y ∈ K ∙ a)
    (pa : p ⬝ᵥ a = 1)
    (u z : Vec 3 K) (B : Mat K) :
    ((u ⬝ᵥ a) * (b d p j z / b d p j v)) *
      (∑ i, b d p i v * beta d B i * off_weight P p q i) =
      ∑ i, b d u i z * beta d B i * off_weight P p q i := by
  have ha : (u - (u ⬝ᵥ a) • p) ⬝ᵥ a = 0 := by
    rw [sub_dotProduct,smul_dotProduct,pa,smul_eq_mul,mul_one,sub_self]
  have he := component P p q _ z B h eq j hj pj qj ha
  have lin (i) : b d (u - (u ⬝ᵥ a) • p) i z = b d u i z - (u ⬝ᵥ a) * b d p i z := by
    rw [b,b,b,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  simp_rw [lin,sub_mul,sum_sub_distrib] at he
  rw [sub_eq_zero.mp he]
  have hc := collapse P p q z B eq j hj qj
  rw [mul_assoc,div_mul_eq_mul_div,← hc,mul_div_cancel_left₀ _ pj,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem change (eq : p ᵥ* T P q = 0)
    (j) (hj : j ∈ P.G) (pj : b d p j v ≠ 0) (qj : b d q j v ≠ 0)
    (h : ∀ y, P.l ⬝ᵥ y = 0 → q ⬝ᵥ y = 0 → y ∈ K ∙ a)
    (pa : p ⬝ᵥ a = 1) :
    ∃ d' : SquareAlgorithm K 21, (∀ z, U d' j *ᵥ z ∈ K ∙ a) ∧
       ∀ i, i ≠ j → U d' i = U d i := by
  classical
  let t : Vec 3 K := fun b' => b d p j (Pi.single b' 1) / b d p j v
  let L : Mat K := of fun c e => ∑ i,
    b d p i v * V d i c e * off_weight P p q i
  have nz : off_weight P p q j ≠ 0 := by
    rw [off_weight,ite_eq_right qj]
    exact (eval P p hj).not.mpr pj
  have he (s t' c e) : vecMulVec a t s t' * L c e =
      ∑ i, U d i s t' * V d i c e * off_weight P p q i := by
    have hz (i) : beta d (vecMulVec (Pi.single e 1) (Pi.single c 1)) i = V d i c e := by
      rw [Frame.eval_row,dotProduct_single_one,single_one_vecMul]
      rfl
    have hb (i) : b d (Pi.single s 1) i (Pi.single t' 1) = U d i s t' := by
      rw [b,single_dotProduct,one_mul,mulVec_single_one]; rfl
    have hc := coefficient eq j hj pj qj h pa (Pi.single s 1) (Pi.single t' 1)
      (vecMulVec (Pi.single e 1) (Pi.single c 1))
    simp only [hz,hb,single_dotProduct,one_mul] at hc
    exact hc
  obtain ⟨d',hd,other⟩ := replace_pair _ _ _ _ nz he
  refine ⟨d',fun z => ?_,other⟩
  rw [hd,Frame.outer_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)

end

end
end MatrixAlgebras.R017773.PlaneFirst

