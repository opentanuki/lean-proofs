import Catalogue.MetacyclicGroupAlgebras
import Catalogue.FrobeniusGroupsOfOrderPd
import Catalogue.Properties.Support.GroupFamiliesAffine
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! The relationship `algebra-of` of the metacyclic group algebras of record O000762 with the
Frobenius groups `C_p ⋊ C_d` of record O000716. For a prime `p` and an integer `r` of multiplicative
order `d` modulo `p`, the metacyclic group with `m = p`, `n = d`, `r`, and `t = 0` is isomorphic to
`C_p ⋊ C_d`, the group of the maps `x ↦ αx + β` of `𝔽_p` with `α^d = 1`, through
`a^i b^j ↦ (x ↦ r^j x + i)` (`toFrob`): the product `a^i b^j · a^{i'} b^{j'} = a^{i + r^j i'} b^{j + j'}`
is the composition of the maps, the map is injective since `r` has order `d`, and it is surjective
since every `α` with `α^d = 1` is a power of `r`. -/

namespace Catalogue.Properties.MetacyclicFrobenius

open Catalogue OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
  Catalogue.Properties.GroupFamiliesAffine Matrix

variable (p d r : ℕ) [hp : Fact p.Prime] [NeZero d] [hr : Fact ((r : ZMod p) ^ d = 1)]

/-- The modulus `p` is not zero. -/
instance instNeZero : NeZero p := ⟨hp.out.ne_zero⟩

/-- The congruence `0 · r ≡ 0 (mod p)` of the metacyclic groups with `t = 0`. -/
instance instFactZero : Fact (((0 : ℕ) : ZMod p) * r = ((0 : ℕ) : ZMod p)) := ⟨by simp⟩

/-- The unit `r` of `ZMod p`, a root of `X^d - 1`. -/
def u : (ZMod p)ˣ := Units.ofPowEqOne _ d hr.out (NeZero.ne d)

/-- The value of the unit `u` is `r`. -/
theorem u_val : ((u p d r : (ZMod p)ˣ) : ZMod p) = r := rfl

/-- The unit `u` satisfies `u^d = 1`. -/
theorem u_pow_d : u p d r ^ d = 1 := Units.pow_ofPowEqOne _ _

/-- The scalar matrix of `u^j` lies in the subgroup of the scalars `α` with `α^d = 1`. -/
theorem u_pow_mem (j : ℕ) : scalarGL (K := ZMod p) (u p d r ^ j) ∈ FrobeniusGroupsOfOrderPd.rootsMatrices p d :=
  ⟨u p d r ^ j, (mem_rootsOfUnity d _).2 (by rw [← pow_mul, mul_comm, pow_mul, u_pow_d, one_pow]),
    rfl⟩

/-- The map `x ↦ r^j x + i` of `𝔽_p`, the image of `a^i b^j`. -/
def toFrobFun (x : MetacyclicGroups p d r 0) : FrobeniusGroupsOfOrderPd p d :=
  trans _ (fun _ => x.i) * dil _ (scalarGL (K := ZMod p) (u p d r ^ (x.j : ℕ))) (u_pow_mem p d r _)

/-- The matrix of the image of `a^i b^j` is `[[r^j, i], [0, 1]]`. -/
theorem toFrobFun_val (x : MetacyclicGroups p d r 0) :
    (toFrobFun p d r x).1.val =
      affineMatrix (scalarGL (K := ZMod p) (u p d r ^ (x.j : ℕ))).val (fun _ => x.i) := by
  simp [toFrobFun, affineMatrix_mul]

/-- The scalar matrix of `u^k` in terms of `r^k`. -/
theorem scalarGL_u_pow_val (k : ℕ) :
    (scalarGL (K := ZMod p) (u p d r ^ k)).val = Matrix.scalar (Fin 1) ((r : ZMod p) ^ k) := by
  show Matrix.scalar (Fin 1) (((u p d r ^ k : (ZMod p)ˣ) : ZMod p)) = _
  rw [Units.val_pow_eq_pow_val, u_val]

/-- The homomorphism `a^i b^j ↦ (x ↦ r^j x + i)` from the metacyclic group with `t = 0` to `C_p ⋊ C_d`. -/
def toFrob : MetacyclicGroups p d r 0 →* FrobeniusGroupsOfOrderPd p d where
  toFun := toFrobFun p d r
  map_one' := by
    apply Subtype.ext; apply Units.ext
    rw [toFrobFun_val, scalarGL_u_pow_val]
    simp only [MetacyclicGroups.one_def, Fin.val_zero, pow_zero, map_one]
    exact affineMatrix_one
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, toFrobFun_val, toFrobFun_val, toFrobFun_val,
      scalarGL_u_pow_val, scalarGL_u_pow_val, scalarGL_u_pow_val, affineMatrix_mul]
    have hpow : (r : ZMod p) ^ (((x * y).j : Fin d) : ℕ) =
        (r : ZMod p) ^ (x.j : ℕ) * (r : ZMod p) ^ (y.j : ℕ) := by
      rw [MetacyclicGroups.mul_j, Fin.val_add, ← pow_eq_pow_mod _ hr.out, pow_add]
    have hi : (x * y).i = x.i + (r : ZMod p) ^ (x.j : ℕ) * y.i := by
      rw [MetacyclicGroups.mul_i]
      simp [MetacyclicGroups.carry]
    congr 1
    · rw [hpow, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
    · funext k
      simp [hi, add_comm]

/-- Let `r` have multiplicative order `d` modulo the prime `p`. Then `a^i b^j ↦ (x ↦ r^j x + i)` is
bijective. -/
theorem toFrob_bijective (hord : orderOf (r : ZMod p) = d) : Function.Bijective (toFrob p d r) := by
  have hprim : IsPrimitiveRoot (r : ZMod p) d := hord ▸ IsPrimitiveRoot.orderOf _
  constructor
  · intro x y h
    have hm := congrArg (fun g : FrobeniusGroupsOfOrderPd p d => g.1.val) h
    simp only [toFrob, MonoidHom.coe_mk, OneHom.coe_mk, toFrobFun_val, scalarGL_u_pow_val] at hm
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) (Fin.last 1)
    simp [affineMatrix] at h00 h01
    have hj : (x.j : ℕ) = y.j := hprim.pow_inj x.j.isLt y.j.isLt h00
    exact MetacyclicGroups.ext h01 (Fin.ext hj)
  · rintro ⟨g, h, hh, v, hv⟩
    obtain ⟨α, hα, rfl⟩ := hh
    have hαd : (α : ZMod p) ^ d = 1 := by
      have := (mem_rootsOfUnity d α).1 hα
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    obtain ⟨j, hj, hrj⟩ := hprim.eq_pow_of_pow_eq_one hαd
    refine ⟨⟨v 0, ⟨j, hj⟩⟩, Subtype.ext (Units.ext ?_)⟩
    simp only [toFrob, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [toFrobFun_val, scalarGL_u_pow_val, hv]
    congr 1
    · simp [hrj]
    · funext k
      rw [Subsingleton.elim k 0]

/-- Let `p` be a prime, let `r` have multiplicative order `d` modulo `p`, and let `R` be a commutative
ring. Then the metacyclic group algebra of record O000762 with `m = p`, `n = d`, `r`, and `t = 0` is the
group algebra of the Frobenius group `C_p ⋊ C_d` of record O000716. -/
theorem metacyclicGroupAlgebras_algebraOf_frobenius (hord : orderOf (r : ZMod p) = d)
    (R : Type*) [CommRing R] :
    Nonempty (MetacyclicGroupAlgebras p d r 0 R ≃ₐ[R] MonoidAlgebra R (FrobeniusGroupsOfOrderPd p d)) :=
  ⟨MonoidAlgebra.domCongr R R (MulEquiv.ofBijective (toFrob p d r) (toFrob_bijective p d r hord))⟩

end Catalogue.Properties.MetacyclicFrobenius
