import MatrixAlgebras.R017773.LocalRank
import MatrixAlgebras.R017773.Twenty

/-!
A generic second-conductor support lies on no conic. Use local
maximality of all quadratic evaluation ranks and an explicit
first-order difference quotient. -/
namespace MatrixAlgebras.R017773.Quadrics
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] {r : ℕ}
variable (d : SquareAlgorithm K r) (v : Vec 3 K)

def form (T : Mat K) (x y : Vec 3 K) := x ⬝ᵥ (T *ᵥ y)

def values (I : Support r) (v : Vec 3 K) : Mat K →ₗ[K] (Fin r → K) where
  toFun T i := if i ∈ I then form T (point d v i) (point d v i) else 0
  map_add' T L := by
    funext i
    simp [form,add_mulVec,dotProduct_add,ite_add_ite]
  map_smul' c T := by
    funext i
    simp [form,smul_mulVec,dotProduct_smul,mul_ite]

omit [CompleteSpace K] in
lemma continuous_values (I : Support r) (T : Mat K) : Continuous (fun v => values d I v T) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ I
  · simp only [values,LinearMap.coe_mk,AddHom.coe_mk,hi,ite_true,form,point,mulVec,dotProduct]
    fun_prop
  · simp [values,hi]; exact continuous_const

def Stable : Prop := ∀ I, ∀ᶠ w in 𝓝 v,
  Module.finrank K (values d I w).range ≤ Module.finrank K (values d I v).range

theorem choose {ι : Type*} [Finite ι] (p : ι → Submodule K (Vec 3 K)) :
    ∃ v, Stable d v ∧ ∀ i, v ∈ p i → p i = ⊤ := by
  classical
  let J := {i // p i ≠ ⊤}
  let U : Set (Vec 3 K) := ⋂ i : J, (↑(p i.val) : Set (Vec 3 K))ᶜ
  have op : IsOpen U := isOpen_iInter_of_finite fun i => (p i.val).closed_of_finiteDimensional.isOpen_compl
  have ne : U.Nonempty := by
    obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun i : J => p i.val) (fun i => i.property)
    exact ⟨v,Set.mem_iInter.mpr hv⟩
  obtain ⟨v,hv,hs⟩ := LocalRank.stable (values d) (continuous_values d) U op ne
  exact ⟨v,hs,fun i hi => by_contra fun hn => Set.mem_iInter.mp hv ⟨i,hn⟩ hi⟩

theorem exists_stable (d : SquareAlgorithm K r) : ∃ v, Generic d v ∧ Covers d v ∧ Regular d v ∧ Stable d v := by
  let p : Option (Fin r ⊕ Support r × Fin r) → Submodule K (Vec 3 K)
    | none => ⊥
    | some (.inl i) => (U d i).mulVecLin.ker
    | some (.inr (I,i)) => (columnSpace d I).comap (U d i).mulVecLin
  obtain ⟨w,hs,ha⟩ := choose d (Sum.elim p (Sum.elim (bad d) (fun i => (V d i).mulVecLin.range)))
  have hw : ∀ i, w ∈ p i → p i = ⊤ := fun i => ha (.inl i)
  refine ⟨w,⟨?_,?_,?_⟩,covers d w (fun J => ha (.inr (.inl J))),
    fun i hi => LinearMap.injective_iff_surjective.mpr
      (LinearMap.range_eq_top.mp (ha (.inr (.inr i)) hi)),hs⟩
  · intro e
    have zero : (⊥ : Submodule K (Vec 3 K)) = ⊤ := hw none (by rw [e]; exact Submodule.zero_mem _)
    exact bot_ne_top zero
  · intro i hi
    have he : (U d i).mulVecLin.ker = ⊤ := hw (some (.inl i)) hi
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec]
    exact (show Pi.single j 1 ∈ (U d i).mulVecLin.ker by rw [he]; exact Submodule.mem_top)
  · intro I i hi z
    have he : (columnSpace d I).comap (U d i).mulVecLin = ⊤ := hw (some (.inr (I,i))) hi
    exact (show z ∈ (columnSpace d I).comap (U d i).mulVecLin by rw [he]; exact Submodule.mem_top)


omit [CompleteSpace K] in
lemma expansion (T : Mat K) (x y : Vec 3 K) (h : form T x x = 0) (t : K) :
    form T (x + t • y) (x + t • y) =
      t * (form T x y + form T y x + t * form T y y) := by
  unfold form at *
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,h,dotProduct_smul,smul_dotProduct,
    dotProduct_add,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem variation (hs : Stable d v) (I : Support r) (T : Mat K)
    (h : ∀ i ∈ I, form T (point d v i) (point d v i) = 0) (w : Vec 3 K) :
    ∃ L : Mat K, ∀ i ∈ I, form L (point d v i) (point d v i) =
      form T (point d v i) (point d w i) + form T (point d w i) (point d v i) := by
  let g (t : K) (i : Fin r) := if i ∈ I then form T (point d v i) (point d w i) +
    form T (point d w i) (point d v i) + t * form T (point d w i) (point d w i) else 0
  let A := fun t : K => values d I (v + t • w)
  have path : Continuous fun t : K => v + t • w := by fun_prop
  have cont (L) : Continuous (fun t => A t L) := (continuous_values d I L).comp path
  have max : ∀ᶠ t in 𝓝 (0 : K), Module.finrank K (A t).range ≤ Module.finrank K (A 0).range := by
    have he := path.tendsto 0
    simp only [zero_smul,add_zero] at he
    rw [show A 0 = values d I v by simp [A]]
    exact he.eventually (hs I)
  have cg : Continuous g := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ I
    · simp only [g,hi,ite_true]
      fun_prop
    · simp only [g,hi,ite_false]
      exact continuous_const
  have eq (t) : A t T = t • g t := by
    funext i
    by_cases hi : i ∈ I
    · simp only [A,values,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,g,hi,ite_true,
        smul_eq_mul,point,mulVec_add,mulVec_smul]
      exact expansion T _ _ (h i hi) t
    · simp [A,values,g,hi]
  obtain ⟨L,hL⟩ := LocalRank.tangent A cont max g cg T eq
  refine ⟨L,fun i hi => ?_⟩
  simpa [A,values,g,hi] using congrFun hL i

section
omit [CompleteSpace K]
variable (B : ↥(Z d v))

def column (T : Mat K) (k : Fin 3) : Vec 3 K := fun a => T a k

lemma sum_form (T : Mat K) (p q : Vec 3 K) : form T p q = ∑ k, q k * (column T k ⬝ᵥ p) := by
  simp only [form,column,mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma weighted (T C : Mat K) (w : Vec 3 K) :
    (∑ i, B.val.2 i * form T (point d v i) (point d w i) * gamma d i C) =
      ∑ k, (C *ᵥ ((second_product d v (column T k) B).val *ᵥ w)) k := by
  simp_rw [sum_form]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  let u : Vec 3 K := Pi.single k 1
  have hp := Internal.pair (d := d) (I := univ) (C := C)
    (fun i h => (h (mem_univ _)).elim) u w (second_product d v (column T k) B).val
  have key (i) : beta d (second_product d v (column T k) B).val i =
      B.val.2 i * (column T k ⬝ᵥ point d v i) := second_eval d v _ i B
  simp only [External.b,u,single_dotProduct,one_mul,key] at hp
  rw [← hp]
  exact sum_congr rfl fun _ _ => by unfold point; ring

lemma zero (T C : Mat K) :
    (∑ i, B.val.2 i * form T (point d v i) (point d v i) * gamma d i C) = 0 := by
  rw [weighted]
  apply sum_eq_zero
  intro k _
  have hz : (second_product d v (column T k) B).val *ᵥ v = 0 :=
    (second_product d v (column T k) B).property
  rw [hz,mulVec_zero]
  rfl

lemma sum_transpose (T : Mat K) (p q : Vec 3 K) :
    form T p q + form T q p = form (T + Tᵀ) p q := by
  unfold form
  rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm p (q ᵥ* T),
    ← dotProduct_mulVec]
end

/-- The quadratic evaluation at a nonzero second-conductor word has
trivial kernel on symmetric forms in characteristic zero. More generally
its kernel in the full matrix space consists of alternating forms. -/
theorem no_conic (hs : Stable d v) (hp : ∀ i, point d v i ≠ 0) (cov : Covers d v)
    (B : ↥(Z d v)) (hne : B ≠ 0) (T : Mat K)
    (zeroes : ∀ i, B.val.2 i ≠ 0 → form T (point d v i) (point d v i) = 0) :
    ∀ a k, T a k + T k a = 0 := by
  classical
  let I := univ.filter (fun i => B.val.2 i ≠ 0)
  have h (i) : i ∈ I ↔ B.val.2 i ≠ 0 := by simp [I]
  let R := T + Tᵀ
  have he (C : Mat K) (w : Vec 3 K) :
      (∑ k, (C *ᵥ ((second_product d v (column R k) B).val *ᵥ w)) k) = 0 := by
    obtain ⟨L,hL⟩ := variation d v hs I T (fun i hi => zeroes i ((h i).mp hi)) w
    rw [← weighted,← zero d v B L C]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · rw [hL i hi,sum_transpose]
    · rw [not_ne_iff.mp (fun hn => hi ((h i).mpr hn)),zero_mul,zero_mul,zero_mul,zero_mul]
  have vanish (k : Fin 3) : (second_product d v (column R k) B).val = 0 := by
    ext e c
    let C := vecMulVec (Pi.single k (1 : K)) (Pi.single e 1)
    have hh := he C (Pi.single c 1)
    simpa [C,Frame.outer_mulVec,single_dotProduct,Pi.single_apply] using hh
  intro a k
  have hr : column R k = 0 := by
    by_contra hz
    apply hne
    apply second_zero d v cov hp hz
    intro i
    rw [← second_eval]
    change External.betaForm d i (second_product d v (column R k) B).val = 0
    rw [vanish,map_zero]
  exact congrFun hr a

end
end MatrixAlgebras.R017773.Quadrics

