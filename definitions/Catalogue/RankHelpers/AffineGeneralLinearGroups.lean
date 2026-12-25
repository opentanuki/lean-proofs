import Catalogue.AffineGeneralLinearGroupsOverFiniteFields
import Catalogue.RankHelpers.FiniteLinearGroups
/-! The order of the affine general linear group `AGL_n(q)` over a finite field `K` with `q`
elements. Its elements are the matrices `[[h, v], [0, 1]]` with `h ∈ GL_n(q)` and `v ∈ K^n`, each
pair `(h, v)` giving exactly one of them, so `|AGL_n(q)| = q^n |GL_n(q)|`, which is
`q^{n(n+1)/2} ∏_{i=1}^{n} (q^i - 1)`. -/

namespace Catalogue.AffineGeneralLinearGroupsOverFiniteFields

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix Finset

/-- The invertible matrix `[[h, v], [0, 1]]` of degree `n + 1`, with inverse
`[[h⁻¹, -h⁻¹ v], [0, 1]]`. -/
noncomputable def affineUnit {n : ℕ} {K : Type} [Field K] (h : GL (Fin n) K) (v : Fin n → K) :
    GL (Fin (n + 1)) K where
  val := affineMatrix h.val v
  inv := affineMatrix (h⁻¹).val (-((h⁻¹).val *ᵥ v))
  val_inv := by
    rw [affineMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mulVec_neg, mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, neg_add_cancel, affineMatrix_one]
  inv_val := by
    rw [affineMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_neg_cancel,
      affineMatrix_one]

/-- Let `K` be a finite field with `q` elements. Then `AGL_n(q)` has `q^n |GL_n(q)|` elements. -/
theorem natCard_eq_mul (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q) :
    Nat.card (AffineGeneralLinearGroupsOverFiniteFields n K) = Nat.card (GL (Fin n) K) * q ^ n := by
  classical
  have hmem : ∀ (h : GL (Fin n) K) (v : Fin n → K),
      affineUnit h v ∈ (MatrixAlgGroup.generalLinear K n).affine.points K := by
    intro h v
    rw [MatrixAlgGroup.points_affine, MatrixAlgGroup.points_generalLinear]
    exact ⟨h, Subgroup.mem_top h, v, rfl⟩
  let ψ : GL (Fin n) K × (Fin n → K) → AffineGeneralLinearGroupsOverFiniteFields n K :=
    fun x => ⟨affineUnit x.1 x.2, hmem x.1 x.2⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨h, v⟩ ⟨h', v'⟩ hx
      have hval : affineMatrix h.val v = affineMatrix h'.val v' := by
        have := congrArg (fun g : AffineGeneralLinearGroupsOverFiniteFields n K =>
          ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) hx
        exact this
      refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (funext fun i => ?_)
      · simpa using congrFun (congrFun hval i.castSucc) j.castSucc
      · simpa using congrFun (congrFun hval i.castSucc) (Fin.last n)
    · rintro ⟨g, hg⟩
      rw [MatrixAlgGroup.points_affine] at hg
      obtain ⟨h, -, v, hv⟩ := hg
      exact ⟨(h, v), Subtype.ext (Units.ext hv.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective ψ hψ), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := K), hq]

/-- Let `K` be a finite field with `q` elements. Then the affine general linear group `AGL_n(q)`
has `q^{n(n+1)/2} ∏_{i=1}^{n} (q^i - 1)` elements. -/
theorem natCard_eq (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (AffineGeneralLinearGroupsOverFiniteFields n K) =
      q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 1 n, (q ^ i - 1) := by
  have hGL := GeneralLinearGroupsOverFiniteFields.natCard_eq n K hq
  rw [GeneralLinearGroupsOverFiniteFields] at hGL
  have hexp : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    have h2 : n * (n + 1) = n * (n - 1) + n * 2 := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [h2, Nat.add_mul_div_right _ _ (by norm_num)]
  rw [natCard_eq_mul n K hq, hGL, hexp, pow_add]
  ring

end Catalogue.AffineGeneralLinearGroupsOverFiniteFields
