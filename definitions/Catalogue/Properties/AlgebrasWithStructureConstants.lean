import Catalogue.AlgebrasWithStructureConstants
import Catalogue.Properties.Support.Nonassociative

/-! Basic properties of the algebras `(R^d, c)` with given structure constants (record O000128),
over every commutative ring `R`. Each property holds exactly when the structure constants satisfy
equations, so each comes as a pair of claims.

* `(R^d, c)` is commutative when `c_ijk = c_jik` for all `i`, `j`, `k` (`isCommutative`), and not
  commutative otherwise (`not_isCommutative`).
* `(R^d, c)` is associative when `∑ m, c_ijm c_mkl = ∑ m, c_jkm c_iml` for all `i`, `j`, `k`, `l`
  (`isAssociative`), and not associative otherwise (`not_isAssociative`).
* `(R^d, c)` is unital when some `u ∈ R^d` satisfies `∑ i, u_i c_ijk = ∑ i, u_i c_jik = δ_jk` for
  all `j` and `k` (`isUnital`), and not unital otherwise (`not_isUnital`), since the coordinates
  `u` of an identity satisfy these equations. -/

namespace Catalogue.AlgebrasWithStructureConstants

open Properties Nonassoc

variable {d : ℕ} {R : Type*} [CommRing R] {c : Fin d → Fin d → Fin d → R}

/-- For every commutative ring `R` and all structure constants `c` with `c_ijk = c_jik` for all
`i`, `j`, and `k`, the algebra `(R^d, c)` is commutative. -/
theorem isCommutative (h : ∀ i j k, c i j k = c j i k) :
    IsCommutative (AlgebrasWithStructureConstants d R c) :=
  StructAlg.isCommutative_iff_tensor.2 h

/-- For every commutative ring `R` and all structure constants `c` with `c_ijk ≠ c_jik` for some
`i`, `j`, and `k`, the algebra `(R^d, c)` is not commutative. -/
theorem not_isCommutative (h : ∃ i j k, c i j k ≠ c j i k) :
    ¬IsCommutative (AlgebrasWithStructureConstants d R c) := by
  obtain ⟨i, j, k, hijk⟩ := h
  exact not_isCommutative_of_tensor i j k hijk

/-- For every commutative ring `R` and all structure constants `c` that satisfy the associativity
equations `∑ m, c_ijm c_mkl = ∑ m, c_jkm c_iml` for all `i`, `j`, `k`, and `l`, the algebra
`(R^d, c)` is associative. -/
theorem isAssociative (h : ∀ i j k l, ∑ m, c i j m * c m k l = ∑ m, c j k m * c i m l) :
    IsAssociative (AlgebrasWithStructureConstants d R c) :=
  StructAlg.isAssociative_iff_tensor.2 h

/-- For every commutative ring `R` and all structure constants `c` for which an associativity
equation `∑ m, c_ijm c_mkl = ∑ m, c_jkm c_iml` fails, the algebra `(R^d, c)` is not
associative. -/
theorem not_isAssociative (h : ∃ i j k l, ∑ m, c i j m * c m k l ≠ ∑ m, c j k m * c i m l) :
    ¬IsAssociative (AlgebrasWithStructureConstants d R c) := by
  obtain ⟨i, j, k, l, hijkl⟩ := h
  exact not_isAssociative_of_tensor i j k l hijkl

/-- For every commutative ring `R` and all structure constants `c` for which some `u ∈ R^d`
satisfies `∑ i, u_i c_ijk = ∑ i, u_i c_jik = δ_jk` for all `j` and `k`, the algebra `(R^d, c)` is
unital, with identity `∑ i, u_i e_i`. -/
theorem isUnital (h : ∃ u : Fin d → R, ∀ j k, ∑ i, u i * c i j k = (if j = k then 1 else 0) ∧
    ∑ i, u i * c j i k = (if j = k then 1 else 0)) :
    Properties.IsUnital (AlgebrasWithStructureConstants d R c) := by
  obtain ⟨u, hu⟩ := h
  exact isUnital_of_tensor_sum u (fun j k => (hu j k).1) (fun j k => (hu j k).2)

/-- For every commutative ring `R` and all structure constants `c` for which no `u ∈ R^d`
satisfies `∑ i, u_i c_ijk = ∑ i, u_i c_jik = δ_jk` for all `j` and `k`, the algebra `(R^d, c)` is
not unital. -/
theorem not_isUnital (h : ¬∃ u : Fin d → R, ∀ j k, ∑ i, u i * c i j k = (if j = k then 1 else 0) ∧
    ∑ i, u i * c j i k = (if j = k then 1 else 0)) :
    ¬Properties.IsUnital (AlgebrasWithStructureConstants d R c) := by
  rintro ⟨⟨e, he⟩⟩
  refine h ⟨e, fun j k => ⟨?_, ?_⟩⟩
  · have := congrArg (fun v : AlgebrasWithStructureConstants d R c => v k)
      (he (StructAlg.basis j)).1
    simp only [StructAlg.mul_apply, StructAlg.basis_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), ite_eq_left rfl, mul_one, mul_comm]
  · have := congrArg (fun v : AlgebrasWithStructureConstants d R c => v k)
      (he (StructAlg.basis j)).2
    rw [basis_mul_apply, StructAlg.basis_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Catalogue.AlgebrasWithStructureConstants
