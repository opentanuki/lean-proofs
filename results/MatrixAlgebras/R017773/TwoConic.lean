import MatrixAlgebras.R017773.CubicDynamics

/-! Five fixed levels would keep the conic fixed under every nearby
projection. Its inverse image on a moving line would then be the entire
line, incompatible with the nonsingular parametrization. -/
namespace MatrixAlgebras.R017773.TwoImage
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.FirstSupport MatrixAlgebras.R017773.Physical MatrixAlgebras.R017773.ProductGrowth
open MatrixAlgebras.R017773.Joint MatrixAlgebras.R017773.Family MatrixAlgebras.R017773.Frontier
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {v : Vec 3 K} {A B : Mat K} {s k u q : Vec 3 K}

open MatrixAlgebras.R017773.CubicCode MatrixAlgebras.R017773.Lifting
variable [IsAlgClosed K] (F : Pair d v) (I : Support 21)
open Classical Quadrics Polynomial

lemma quartic (H : F.Chain) (T : Mat K) :
    ∃ P : K[X], P.natDegree ≤ 4 ∧ ∀ i ∈ F.G,
      form T (point d v i) (point d v i) =
        (H.a ⬝ᵥ point d v i)^2 * P.eval (F.param i) := by
  choose z hz using fun i : Fin 3 => H.bijective.2 (Pi.single i 1)
  let P : K[X] := ∑ a : Fin 3, ∑ b : Fin 3, C (form T (z b) (z a)) * Polynomial.X^(a.val+b.val)
  refine ⟨P,?_,fun i hi => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro a _
    apply natDegree_sum_le_of_forall_le
    intro b _
    exact (natDegree_C_mul_X_pow_le (form T (z b) (z a)) (a.val+b.val)).trans (by omega)
  let x := point d v i
  have he : x = (H.a ⬝ᵥ x) • ∑ j : Fin 3, F.param i ^ j.val • z j := by
    apply H.bijective.1
    rw [map_smul,map_sum]
    simp only [map_smul,hz]
    unfold x
    rw [H.value _ hi]
    congr 1
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
    fin_cases j <;> simp
  change form T x x = _
  have hh (t : K) (y : Vec 3 K) : form T (t • y) (t • y) = t^2 * form T y y := by
    rw [form,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,sq,form]
  conv_lhs => rw [he,hh]
  congr 1
  unfold P
  simp only [form,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mulVec_sum,mulVec_smul,
    sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,smul_eq_mul,mul_sum,pow_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


omit [IsAlgClosed K] in
lemma ker_q {w : Vec 3 K} {T : Mat K} :
    T ∈ (values d I w).ker ↔
    ∀ i ∈ I, form T (point d w i) (point d w i) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i hi
    simpa only [values,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hi,Pi.zero_apply] using congrFun h i
  intro h
  funext i
  by_cases hi : i ∈ I
  · simpa only [values,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hi,Pi.zero_apply] using h i hi
  simp only [values,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hi,Pi.zero_apply]

lemma on_still (big : 5 ≤ (F.still.image F.param).card) :
    (values d F.still v).ker ≤ (values d F.G v).ker := by
  intro T ht
  obtain ⟨H⟩ := F.chain
  obtain ⟨P,hP,eq⟩ := quartic F H T
  have hzero : P = 0 := by
    let J := F.still.image F.param
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (Subtype.val_injective (p := (· ∈ J)))
    · rintro ⟨t,ht'⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
      have ev := (ker_q _).mp ht i hi
      have hi' := ((F.mem_still _).mp hi).1
      rw [eq i hi'] at ev
      exact (mul_eq_zero.mp ev).resolve_left (pow_ne_zero _ (H.weight_ne _ hi'))
    rw [Fintype.card_coe]
    exact Nat.lt_of_le_of_lt hP big
  exact (ker_q _).mpr (fun i hi => by rw [eq i hi,hzero,eval_zero,mul_zero])

open Filter Topology

lemma nearby [CompleteSpace K] (big : 5 ≤ (F.still.image F.param).card) :
    ∀ᶠ w in 𝓝 v, (values d F.still w).ker ≤ (values d F.G w).ker := by
  filter_upwards [LocalRank.lower (values d F.still) (continuous_values d F.still) v,
    F.R.stable F.G] with w hw hg
  have h := Submodule.finrank_mono (on_still F big)
  have h₁ := (values d F.still w).finrank_range_add_finrank_ker
  have h₂ := (values d F.still v).finrank_range_add_finrank_ker
  have h₃ := (values d F.G w).finrank_range_add_finrank_ker
  have h₄ := (values d F.G v).finrank_range_add_finrank_ker
  have sub : (values d F.G w).ker ≤ (values d F.still w).ker := by
    intro T ht
    exact (ker_q _).mpr (fun i hi => (ker_q _).mp ht i ((F.mem_still _).mp hi).1)
  exact (Submodule.eq_of_le_of_finrank_le sub (by omega)).ge


variable [CompleteSpace K] [CharZero K]

lemma conic_near (big : 5 ≤ (F.still.image F.param).card) (H : F.Chain)
    {i} (hi : i ∈ F.G) :
    ∀ᶠ w in 𝓝 v, form H.conic (point d w i) (point d w i) = 0 := by
  filter_upwards [nearby F big] with w hw
  apply (ker_q F.G).mp (hw ((ker_q F.still).mpr ?_)) i hi
  intro j hj
  obtain ⟨hg,fix⟩ := (F.mem_still j).mp hj
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (fix w)
  have ev := H.on_conic hg
  unfold form at *
  rw [← hc,mulVec_smul,dotProduct_smul,smul_dotProduct,ev,smul_zero,smul_zero]

lemma collapsed (big : 5 ≤ (F.still.image F.param).card) (H : F.Chain)
    {i} (hi : i ∈ F.G) (z : Vec 3 K) (hz : H.a ⬝ᵥ point d z i = 0) :
    point d z i = 0 := by
  let x := point d v i
  let y := point d z i
  let T := H.conic
  have ev : ∀ᶠ t in 𝓝[≠] (0 : K), form T x y + form T y x + t * form T y y = 0 := by
    have path : Continuous (fun t : K => v + t • z) := by fun_prop
    have tend := path.tendsto 0
    simp only [zero_smul,add_zero] at tend
    filter_upwards [(tend.eventually (conic_near F big H hi)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht nt
    simp only [point,mulVec_add,mulVec_smul] at ht
    change form T (x + t • y) (x + t • y) = 0 at ht
    rw [expansion T x y (H.on_conic hi) t] at ht
    exact (mul_eq_zero.mp ht).resolve_left nt
  obtain ⟨t,ht,nt⟩ := (ev.and (show ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 from self_mem_nhdsWithin)).exists
  have miss : ∀ᶠ r in 𝓝[≠] (0 : K), r ≠ t :=
    (eventually_ne_nhds nt.symm).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,nr⟩ := (ev.and miss).exists
  have eq : form T y y = 0 := by
    apply (mul_eq_zero.mp (show (r - t) * form T y y = 0 from by
      linear_combination hr - ht)).resolve_left (sub_ne_zero.mpr nr)
  have byz : H.b ⬝ᵥ y = 0 := by
    rw [H.value_conic,show H.a ⬝ᵥ y = 0 from hz,mul_zero,zero_sub,neg_eq_zero] at eq
    exact sq_eq_zero_iff.mp eq
  have sum : form T (x + (1 : K) • y) (x + (1 : K) • y) = 0 := by
    rw [expansion _ _ _ (H.on_conic hi),eq]
    simpa [eq] using ht
  rw [one_smul,H.value_conic,dotProduct_add,dotProduct_add,dotProduct_add,
    show H.a ⬝ᵥ y = 0 from hz,byz,add_zero,add_zero] at sum
  have base := H.on_conic hi
  rw [H.value_conic] at base
  apply H.full hz byz
  apply (mul_eq_zero.mp (show (H.c ⬝ᵥ point d z i) * (H.a ⬝ᵥ point d v i) = 0 from by
    unfold x y at sum
    linear_combination sum - base)).resolve_right (H.weight_ne _ hi)

lemma le_four (move : F.moving.Nonempty) : (F.still.image F.param).card ≤ 4 := by
  by_contra! big
  obtain ⟨i,hi⟩ := move
  obtain ⟨hg,hf⟩ := (F.mem_moving i).mp hi
  obtain ⟨H⟩ := F.chain
  apply hf
  intro z
  let c := (H.a ⬝ᵥ point d z i) / (H.a ⬝ᵥ point d v i)
  have eq : H.a ⬝ᵥ point d (z - c • v) i = 0 := by
    unfold c point
    rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      div_mul_cancel₀ _ (show H.a ⬝ᵥ (U d i *ᵥ v) ≠ 0 from H.weight_ne i hg),sub_self]
  have h := collapsed F big H hg _ eq
  unfold point at h
  rw [mulVec_sub,mulVec_smul,sub_eq_zero] at h
  exact Submodule.mem_span_singleton.mpr ⟨c,h.symm⟩

end
end MatrixAlgebras.R017773.TwoImage

