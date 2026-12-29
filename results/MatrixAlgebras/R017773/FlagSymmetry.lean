import MatrixAlgebras.R017773.FlagWedge
namespace MatrixAlgebras.R017773.Flags
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
open MatrixAlgebras.R017773.TwoConductors MatrixAlgebras.R017773.ProductGrowth MatrixAlgebras.R017773.Joint
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}
variable {v f z g : Vec 3 K}

open MatrixAlgebras.R017773.Quadrics MatrixAlgebras.R017773.SecondRelation
structure Exchange (d : SquareAlgorithm K 21) (v : Vec 3 K) where
  B : Three d v
  sym : ∀ a b, (B a).val.1 b = (B b).val.1 a
  j : Fin 3
  nonzero : B j ≠ 0

namespace Exchange
variable (Y : Exchange d v)
def word (u : Vec 3 K) : ↥(Z d v) := ∑ a, u a • Y.B a

lemma coeff (x : Vec 3 K) (i : Fin 21) (a : Fin 3) :
    (Y.word x).val.2 i * point d v i a = (Y.B a).val.2 i * (x ⬝ᵥ point d v i) := by
  have eq (b c) : (Y.B b).val.2 i * point d v i c =
      (Y.B c).val.2 i * point d v i b := by
    have h (p q) : sample d v i ((Y.B p).val.1 q) =
        (Y.B p).val.2 i * point d v i q := (second_iff d v _).mp (Y.B p).property i q
    rw [← h,← h c b,Y.sym]
  let ev : ↥(Z d v) →ₗ[K] K := ⟨⟨fun B => B.val.2 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ a, x a • Y.B a) * point d v i a = _
  rw [map_sum,sum_mul,dotProduct,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul,smul_eq_mul,mul_assoc]
  change x b * ((Y.B b).val.2 i * point d v i a) = _
  rw [eq]
  ring

lemma swap (u t : Vec 3 K) :
    second_product d v u (Y.word t) = second_product d v t (Y.word u) := by
  have eq (u t : Vec 3 K) : second_product d v u (Y.word t) =
      ∑ a, ∑ b, t a • u b • (Y.B a).val.1 b := by
    unfold word
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul]
    change t a • (∑ b, u b • (Y.B a).val.1 b) = _
    rw [smul_sum]
  rw [eq,eq,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Y.sym,smul_comm]

lemma swap_X (u t w : Vec 3 K) : X d v u (Y.word t) w = X d v t (Y.word u) w := by
  unfold X
  rw [Y.swap]

end Exchange
def Rel (d : SquareAlgorithm K 21) (v z w a b : Vec 3 K) : Prop :=
  ∀ B, X d v a B z + X d v b B w = 0

lemma minor_zero (D : Direction d v) (Y : Exchange d v)
    (R : Relation d v) {a b : Vec 3 K} (r : Rel d v R.z R.w a b) :
    second_product d v R.x (Y.word b) - second_product d v a (Y.word R.y) = 0 := by
  let L := second_product d v R.x (Y.word b) - second_product d v a (Y.word R.y)
  have hz : L.val *ᵥ R.z = 0 := by
    unfold L
    rw [Submodule.coe_sub,sub_mulVec,sub_eq_zero]
    change X d v R.x (Y.word b) R.z = X d v a (Y.word R.y) R.z
    rw [eq_neg_of_add_eq_zero_left (R.eq _),eq_neg_of_add_eq_zero_left (r _),Y.swap_X R.y b]
  have hw : L.val *ᵥ R.w = 0 := by
    unfold L
    rw [Submodule.coe_sub,sub_mulVec,sub_eq_zero]
    change X d v R.x (Y.word b) R.w = X d v a (Y.word R.y) R.w
    rw [Y.swap_X R.x b,Y.swap_X a R.y,eq_neg_of_add_eq_zero_right (r _),
      eq_neg_of_add_eq_zero_right (R.eq _),Y.swap_X a R.x]
  exact Subtype.ext (Family.matrix_zero R.hz R.lv R.lw D.nv R.nw hz L.property hw)

end
end MatrixAlgebras.R017773.Flags
