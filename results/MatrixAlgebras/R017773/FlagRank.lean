import MatrixAlgebras.R017773.FlagWord
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

lemma kills_right (D : Direction d v) (H : Flag v f z g)
    {T : Mat K} (ht : pair d v f T = 0) (B : ↥(Z d v)) (j : Fin 3) :
    Kills (rev d) f g ((Left.lift d v B z) j ᵥ* T) := by
  intro C
  funext k
  have h (a : Fin 3) := product H D.nv B C (Pi.single a 1) (T a) j k
  simp only [single_dotProduct,one_mul,← Left.applied,Matrix.mulVec_single_one] at h
  have e (i) : point d v i ⬝ᵥ (T *ᵥ point (rev d) f i) = 0 := congrFun ht i
  rw [← Left.applied]
  change (∑ l, Left.lift (rev d) f C g k l * ∑ a, Left.lift d v B z j a * T a l) = 0
  calc
    _ = ∑ a, (Left.lift d v B z).col a j * (Left.lift (rev d) f C g *ᵥ T a) k := by
      simp only [mulVec,dotProduct,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun l _ => by simp only [col,transpose_apply]; ring
    _ = ∑ i, W d i j k * B.val.2 i * C.val.2 i *
        (point d v i ⬝ᵥ (T *ᵥ point (rev d) f i)) := by
      simp_rw [← h]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      change _ = _ * ∑ a, point d v i a * (T a ⬝ᵥ point (rev d) f i)
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    _ = 0 := sum_eq_zero fun i _ => by rw [e,mul_zero]

lemma by_columns (D : Direction d v) (nf : f ≠ 0)
    {T : Mat K} (ht : pair d v f T = 0) {u : Vec 3 K} (nu : u ≠ 0)
    (h : ∀ j, T.col j ∈ K ∙ u) : T = 0 := by
  choose t eq using fun j => Submodule.mem_span_singleton.mp (h j)
  have E : T = vecMulVec u t := by
    ext j k
    exact (congrFun (eq k).symm j).trans (mul_comm _ _)
  rw [E] at ht ⊢
  rw [pair_simple D nf nu ht]
  simp

variable [IsAlgClosed K]

lemma pivot (D : Direction d v) (H : Axis v f z) :
    ∃ k : Fin 3, ∀ u, Kills d v z u → u k = 0 → u = 0 := by
  by_cases ex : ∃ u, Kills d v z u ∧ u ≠ 0
  · obtain ⟨u,hu,nu⟩ := ex
    obtain ⟨k,hk⟩ := nonzero_coord nu
    refine ⟨k, fun t ht h => ?_⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (one D H hu ht nu)
    rw [← ha,Pi.smul_apply,smul_eq_mul] at h
    rw [← ha,(mul_eq_zero.mp h).resolve_right hk,zero_smul]
  exact ⟨0,fun u hu _ => by_contra fun h => ex ⟨u,hu,h⟩⟩

omit [IsAlgClosed K] in
lemma col_kills (D : Direction d v) (H : Flag v f z g)
    {T : Mat K} (ht : pair d v f T = 0) {k : Fin 3}
    (test : ∀ u, Kills (rev d) f g u → u k = 0 → u = 0)
    (hk : Kills d v z (T.col k)) (l) : Kills d v z (T.col l) := by
  intro B
  funext j
  have h := test _ (kills_right D H ht B j) (by
    have h := congrFun (hk B) j
    rw [← Left.applied] at h
    exact h)
  rw [← Left.applied]
  exact congrFun h l

lemma seven (D : Direction d v) (E : Direction (rev d) f) (H : Flag v f z g)
    {u : Vec 3 K} (nu : u ≠ 0) (hu : Kills d v z u) :
    7 ≤ Module.finrank K (pair d v f).range := by
  obtain ⟨k,hk⟩ := pivot E (H.back D.nv)
  by_contra! small
  have n := (pair d v f).finrank_range_add_finrank_ker
  rw [show Module.finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at n
  let A : ↥(pair d v f).ker →ₗ[K] Vec 3 K := {
    toFun T := T.val.col k
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have zero (T) (h : A T = 0) : T = 0 := by
    have empty : Kills d v z (T.val.col k) := by
      change T.val.col k = 0 at h
      intro B
      rw [h,← Left.applied,mulVec_zero]
    apply Subtype.ext
    exact by_columns D H.nf T.property nu fun l =>
      one D H.toAxis hu (col_kills D H T.property hk empty l) nu
  obtain ⟨T,ht⟩ := (onto A (by omega) zero).2 u
  have empty : Kills d v z (T.val.col k) := by
    change T.val.col k = u at ht
    rwa [ht]
  have eq := by_columns D H.nf T.property nu fun l =>
    one D H.toAxis hu (col_kills D H T.property hk empty l) nu
  exact nu (ht.symm.trans (congrArg (fun M : Mat K => M.col k) eq))

end
end MatrixAlgebras.R017773.Flags
