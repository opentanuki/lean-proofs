import MatrixAlgebras.R017773.FlagRank
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

def weighted (d : SquareAlgorithm K 21) (v u : Vec 3 K) :
    ↥(evaluate v).ker →ₗ[K] (Fin 21 → K) where
  toFun B i := (u ⬝ᵥ point d v i) * sample d v i B
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp [mul_left_comm]

lemma six_bound (D : Direction d v) (H : Axis v f z)
    {u : Vec 3 K} (nu : u ≠ 0) (kill : Kills d v z u) :
    Module.finrank K (pair d v f).range ≤ 6 := by
  obtain ⟨w,hw⟩ := normalize H.nf
  have fw : f ⬝ᵥ w = 1 := (dotProduct_comm _ _).trans hw
  have incl : (pair d v f).range ≤ (weighted d v u).range := by
    rintro _ ⟨T,rfl⟩
    choose B hb using fun a => (output_iso D H kill nu fw).2 (T a)
    have he (a i) : T a ⬝ᵥ point (rev d) f i = (B a).val.2 i * (u ⬝ᵥ point d v i) := by
      rw [← second_eval]
      change _ = beta d (second_product d v u (B a)).val i
      rw [row_only D H kill fw,hb,Conductor.eval_outer,dotProduct_comm]
      simp only [point,first_rev,mulVec_transpose]
    refine ⟨∑ a, second_product d v (Pi.single a 1) (B a),?_⟩
    funext i
    change (u ⬝ᵥ point d v i) * sample d v i _ =
      ∑ a, point d v i a * (T a ⬝ᵥ point (rev d) f i)
    rw [map_sum,mul_sum]
    exact sum_congr rfl fun a _ => by rw [he,second_eval,single_dotProduct]; ring
  exact (Submodule.finrank_mono incl).trans
    ((weighted d v u).finrank_range_le.trans (six v D.nv).le)

variable [IsAlgClosed K]
lemma detects (D : Direction d v) (E : Direction (rev d) f) (H : Flag v f z g)
    {u : Vec 3 K} (hu : Kills d v z u) : u = 0 := by
  by_contra nu
  exact (by decide : ¬ (7 ≤ 6 : Prop)) ((seven D E H nu hu).trans
    (six_bound D H.toAxis nu hu))

lemma rows (D : Direction d v) (E : Direction (rev d) f) (H : Flag v f z g)
    {T : Mat K} (ht : pair d v f T = 0) (a) :
    Kills (rev d) f g (T a) := by
  intro C
  funext k
  let y := (Left.lift (rev d) f C g) k
  have eq : T *ᵥ y = 0 := by
    apply detects D E H
    intro B
    funext j
    have h := congrFun (kills_right D H ht B j C) k
    rw [← Left.applied] at h ⊢
    change (Left.lift d v B z) j ⬝ᵥ (T *ᵥ y) = 0
    rw [dotProduct_mulVec,dotProduct_comm]
    exact h
  rw [← Left.applied]
  change y ⬝ᵥ T a = 0
  rw [dotProduct_comm]
  exact congrFun eq a

theorem nine (D : Direction d v) (E : Direction (rev d) f) (H : Flag v f z g) :
    Module.finrank K (pair d v f).range = 9 := by
  have zero : (pair d v f).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro T ht
    by_contra nt
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (show (fun a => T a) ≠ (fun _ => (0 : Vec 3 K)) from nt)
    have h (l) : T l ∈ K ∙ T a := one E (H.back D.nv)
      (rows D E H ht a) (rows D E H ht l) ha
    choose u hu using fun l => Submodule.mem_span_singleton.mp (h l)
    have eq : T = vecMulVec u (T a) := Matrix.ext fun l j => congrFun (hu l).symm j
    have nu : u ≠ 0 := by
      intro h
      rw [h] at eq
      exact nt (by simpa using eq)
    exact ha (pair_simple D E.nv nu (eq ▸ ht))
  have r := (pair d v f).finrank_range_add_finrank_ker
  rw [zero,finrank_bot,add_zero] at r
  simpa [Mat,Module.finrank_matrix] using r

end
end MatrixAlgebras.R017773.Flags
