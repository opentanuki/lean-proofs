import MatrixAlgebras.R017773.AtomRelations

/-! The rank bound for a two-dimensional pencil of products. -/
namespace MatrixAlgebras.R017773.AtomProjection
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.Line MatrixAlgebras.R017773.Placement MatrixAlgebras.R017773.ProjectedStationary MatrixAlgebras.R017773.External
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProjectedWitness
open MatrixAlgebras.R017773.RayDimension Filter Topology
noncomputable section
variable {K : Type*} [NontriviallyNormedField K] {d : SquareAlgorithm K 21}
variable {s : Vec 3 K} (P Q : Setup d s)
set_option synthInstance.maxSize 512
variable (Z W : ↥P.Z)

lemma root_second [CharZero K] (esc : Escapes P) (gen : P.Strong)
    (ind : Independent P Z W) (high : 2 ≤ Module.finrank K (Rel P Z W))
    {x : Vec 3 K} (h : ∀ Y Y', (syn P Z W Y Y' + (syn P Z W Y Y')ᵀ) *ᵥ x = 0)
    (Y : ↥(Rel P Z W)) : Y.val.2 ⬝ᵥ x = 0 := by
  by_contra n
  obtain ⟨U,nU,hu⟩ := orthogonal P Z W high (right P Z W) x
  change U.val.2 ⬝ᵥ x = 0 at hu
  have eq := root_eq P Z W Y U (h Y U)
  rw [hu,root_first P Z W esc gen ind high h Y,root_first P Z W esc gen ind high h U,
    zero_smul,zero_smul,zero_smul,sub_zero,add_zero,zero_sub,neg_eq_zero] at eq
  exact (rel_first P Z W esc gen ind.second U nU) ((smul_eq_zero.mp eq).resolve_left n)

theorem at_most_one [CompleteSpace K] [CharZero K] [IsAlgClosed K]
    (esc : Escapes P) (gen : P.Strong) (st : Stable P Q) (hn : Q.v ∉ K ∙ P.v)
    (ind : Independent P Z W) : Module.finrank K (Rel P Z W) ≤ 1 := by
  by_contra! high
  obtain ⟨x,nx,hx⟩ := singular P Q st esc hn Z ind.first
  have h (Y U) := hx _ (syn_zero P Z W Y U)
  let A := (left P Z W).codRestrict (row x).ker (fun Y =>
    (dotProduct_comm x Y.val.1).trans (root_first P Z W esc gen ind high h Y))
  let B := (right P Z W).codRestrict (row x).ker (fun Y =>
    (dotProduct_comm x Y.val.2).trans (root_second P Z W esc gen ind high h Y))
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun Y hY => by_contra fun ne => rel_first P Z W esc gen ind.second Y ne
      (congrArg Subtype.val hY)
  obtain ⟨Y,nY,k,hk⟩ := Cubic.pencil A B high (Cubic.row_dim nx) inj
  exact rel_first P Z W esc gen ind.second Y nY
    (rel_prop P Z W esc gen ind (rel_eq P Z W Y) (t := k) (congrArg Subtype.val hk))

variable {X : Support 21} {B : Mat K} (A : AtomData d B X) (P Q : Setup d A.y)

lemma b_five (hx : X ∈ parts d 1) (hs : IsSupport d B X) :
    Module.finrank K P.B = 5 := by
  have hk : P.restrict.ker ≠ ⊥ := by
    intro he
    let M : ↥(evaluate P.v).ker := ⟨B,by
      change B *ᵥ P.v = 0
      exact (congrArg (fun T : Mat K => T *ᵥ P.v) A.test).trans
        (by rw [Frame.outer_mulVec,P.sv,zero_smul])⟩
    have zero : P.restrict M = 0 := by
      funext i
      have hi : i.val ∉ X := mem_compl.mp ((complement A P hx) ▸ i.property : i.val ∈ Xᶜ)
      exact not_ne_iff.mp (mt (hs _).mpr hi)
    have h : B = 0 := congrArg Subtype.val (LinearMap.ker_eq_bot.mp he
      (zero.trans (map_zero _).symm))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by rw [parts_triple d 1 _ hx]; decide)
    exact (hs _).mp hi (by rw [h]; simp [beta])
  have nk : Module.finrank K P.restrict.ker ≠ 0 := fun h => hk (Submodule.finrank_eq_zero.mp h)
  have f := P.restrict.finrank_range_add_finrank_ker
  have y := P.b_large
  have v := P.cost
  rw [show P.Jᶜ.card = 3 by rw [complement A P hx,compl_compl,parts_triple d 1 _ hx]] at v
  rw [ProductGrowth.six P.v P.nv] at f
  unfold Setup.B at y ⊢
  omega

variable (Z W : ↥P.Z)

theorem pencil [CompleteSpace K] [CharZero K] [IsAlgClosed K]
    (hx : X ∈ parts d 1) (hs : IsSupport d B X) (hp : Rich A P)
    (gen : P.Strong) (st : Stable P Q) (hn : Q.v ∉ K ∙ P.v)
    (ind : Independent P Z W) : Function.Surjective (pair P Z W) ∧
      Module.finrank K (Rel P Z W) = 1 := by
  have e : Escapes P := fun z => escapes P z (ysmall A P hs (complement A P hx)) hp.1 hp.2
  have h := at_most_one P Q Z W e gen st hn ind
  have he := (pair P Z W).finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (pair P Z W).range
  rw [b_five A P hx hs] at le
  rw [show Module.finrank K (Vec 3 K × Vec 3 K) = 6 by simp [Vec,Module.finrank_prod]] at he
  unfold Rel at h ⊢
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_),by omega⟩
  rw [b_five A P hx hs]
  omega

end
end MatrixAlgebras.R017773.AtomProjection
