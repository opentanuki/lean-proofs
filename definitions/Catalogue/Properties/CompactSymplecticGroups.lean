import Catalogue.CompactSymplecticGroups
import Catalogue.Properties.SpecialUnitaryGroupSu2

/-! The properties of the compact symplectic groups `Sp(n)` that the record O000864 asserts. The
group `Sp(n)` is the real algebraic group `CompactSymplecticGroups n` of degree `4n` whose points
over a commutative `ℝ`-algebra `S` are the real `4n × 4n` matrices `g` over `S` with `gᵀg = 1` that
commute with the right multiplications by `i` and `j` in each block of size four; its real points
are the real forms of the quaternionic `n × n` matrices `Q` with `Q* Q = 1`.

* `Sp(n)` is not abelian for `n ≥ 1` (`not_isAbelianAlgGroup`): the real forms of the scalar
  quaternionic matrices `iI` and `jI` do not commute.
* `Sp(n)` is compact (`isCompactAlgGroup`).

The record's claims that `Sp(n)` is connected and reductive are not proved here. -/

namespace Catalogue.CompactSymplecticGroups

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue.Properties Matrix Quaternion

/-- Let `q` be a unit quaternion. Then the scalar quaternionic matrix `qI` of degree `n` satisfies
`(qI)* (qI) = 1`. -/
theorem star_scalar_mul_scalar (n : ℕ) {q : ℍ[ℝ]} (hq : q ∈ _root_.unitary ℍ[ℝ]) :
    star (Matrix.diagonal fun _ : Fin n => q) * Matrix.diagonal (fun _ : Fin n => q) = 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext k
  exact Unitary.star_mul_self_of_mem hq

/-- Let `n ≥ 1`. Then the compact symplectic group `Sp(n)`, as a real algebraic group, is not
abelian: the real forms of the scalar quaternionic matrices `iI` and `jI` are real points that do
not commute, since `ij = k` and `ji = -k`. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAbelianAlgGroup (CompactSymplecticGroups.{0} n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hI := star_scalar_mul_scalar (m + 1) SpecialUnitaryGroupSu2.quaternionI_mem
  have hJ := star_scalar_mul_scalar (m + 1) SpecialUnitaryGroupSu2.quaternionJ_mem
  refine not_isAbelianAlgGroup_of_mem (S := ℝ) (g := quaternionRealFormUnit _ hI)
    (h := quaternionRealFormUnit _ hJ)
    ((MatrixAlgGroup.mem_points_compactSymplectic_real _).mpr ⟨_, hI, rfl⟩)
    ((MatrixAlgGroup.mem_points_compactSymplectic_real _).mpr ⟨_, hJ, rfl⟩) fun h => ?_
  have h1 := congrArg (fun g : GL (Fin ((m + 1) * 4)) ℝ =>
    (g : Matrix (Fin ((m + 1) * 4)) (Fin ((m + 1) * 4)) ℝ)) h
  simp only [Units.val_mul, quaternionRealFormUnit_val, ← map_mul] at h1
  have h2 := congrArg (fun Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ] => (Q 0 0).imK)
    (MatrixAlgGroup.quaternionRealForm_injective h1)
  simp [SpecialUnitaryGroupSu2.quaternionI,
    SpecialUnitaryGroupSu2.quaternionJ] at h2
  norm_num at h2

/-- The compact symplectic group `Sp(n)`, as a real algebraic group, is compact: its real points
are real orthogonal `4n × 4n` matrices. -/
theorem isCompactAlgGroup (n : ℕ) : IsCompactAlgGroup (CompactSymplecticGroups.{0} n) :=
  isCompactAlgGroup_of_orthogonal _ fun g hg =>
    ((MatrixAlgGroup.mem_points_compactSymplectic ℝ g).mp hg).1

end Catalogue.CompactSymplecticGroups
