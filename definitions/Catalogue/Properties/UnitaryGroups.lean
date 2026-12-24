import Catalogue.UnitaryGroups
import Catalogue.Properties.Families.UnitaryAndSymplecticGroups
import Catalogue.Properties.Support.UnprovedFoundationsUnitary

/-! The properties of the unitary groups `U(n)` that the record O000859 asserts. The group `U(n)`
is the real algebraic group `UnitaryGroups n` of degree `n + n` whose points over a commutative
`ℝ`-algebra `S` are the real `2n × 2n` matrices `g` over `S` with `gᵀg = 1` that commute with the
complex structure `J = [[0, -1], [1, 0]]`; its real points are the real forms `[[A, -B], [B, A]]` of
the complex unitary matrices `A + iB`.

* `U(1)` is abelian (`isAbelianAlgGroup_one`).
* `U(n)` is not abelian for `n ≥ 2` (`not_isAbelianAlgGroup`): the real forms of
  `diag(i, 1, ..., 1)` and of the permutation matrix of the transposition of the first two
  coordinates do not commute.
* `U(n)` is compact (`isCompactAlgGroup`): its real points are orthogonal matrices.
* `U(n)` is reductive (`isReductiveAlgGroup`): over an algebraically closed field its points
  form a group isomorphic to `GL_n`.

The record's claim that `U(n)` is connected is not proved here. -/

namespace Catalogue.UnitaryGroups

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue.Properties Matrix

universe v

/-- The complex structure of degree `1 + 1` is the matrix `[[0, -1], [1, 0]]`. -/
theorem complexStructure_one {S : Type*} [CommRing S] :
    MatrixAlgGroup.complexStructure 1 S = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Let `S` be a commutative ring, and let `g` and `h` be real `2 × 2` matrices over `S` that
commute with `J = [[0, -1], [1, 0]]`. Then `g` and `h` commute, since both have the form
`[[a, -b], [b, a]]`. -/
theorem commute_of_commute_complexStructure {S : Type*} [CommRing S]
    {g h : Matrix (Fin (1 + 1)) (Fin (1 + 1)) S}
    (hg : g * MatrixAlgGroup.complexStructure 1 S = MatrixAlgGroup.complexStructure 1 S * g)
    (hh : h * MatrixAlgGroup.complexStructure 1 S = MatrixAlgGroup.complexStructure 1 S * h) :
    g * h = h * g := by
  rw [complexStructure_one] at hg hh
  have g1 := congrFun (congrFun hg 0) 0
  have g2 := congrFun (congrFun hg 0) 1
  have h1 := congrFun (congrFun hh 0) 0
  have h2 := congrFun (congrFun hh 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at g1 g2 h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals (simp only [g1, g2, h1, h2]; ring)

/-- The unitary group `U(1)` is abelian: its points over every commutative `ℝ`-algebra commute. -/
theorem isAbelianAlgGroup_one : IsAbelianAlgGroup (UnitaryGroups.{v} 1) := by
  intro S _ _
  refine ⟨⟨fun g h => Subtype.ext (Units.ext ?_)⟩⟩
  exact commute_of_commute_complexStructure
    ((MatrixAlgGroup.mem_points_unitary S g.val).mp g.property).2
    ((MatrixAlgGroup.mem_points_unitary S h.val).mp h.property).2

/-- Let `n ≥ 2`. Then the unitary group `U(n)`, as a real algebraic group, is not abelian: the real
forms of the complex unitary matrices `diag(i, 1, ..., 1)` and of the permutation matrix of the
transposition of the first two coordinates are real points that do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) : ¬ IsAbelianAlgGroup (UnitaryGroups.{0} n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hD := diagonal_mem_unitaryGroup (d := fun k : Fin (m + 2) => if k = 0 then Complex.I else 1)
    (fun k => by split_ifs <;> simp)
  have hP := permMatrix_mem_unitaryGroup (Equiv.swap (0 : Fin (m + 2)) 1)
  refine not_isAbelianAlgGroup_of_mem (S := ℝ) (g := complexRealFormUnit _ hD)
    (h := complexRealFormUnit _ hP) ((MatrixAlgGroup.mem_points_unitary_real _).mpr ⟨_, hD, rfl⟩)
    ((MatrixAlgGroup.mem_points_unitary_real _).mpr ⟨_, hP, rfl⟩)
    (complexRealFormUnit_mul_ne hD hP fun h => ?_)
  have := congrFun (congrFun h 1) 0
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, PEquiv.toMatrix_apply, Complex.ext_iff] at this

/-- The unitary group `U(n)`, as a real algebraic group, is compact: its real points are real
orthogonal `2n × 2n` matrices. -/
theorem isCompactAlgGroup (n : ℕ) : IsCompactAlgGroup (UnitaryGroups.{0} n) :=
  isCompactAlgGroup_of_orthogonal _ fun g hg => ((MatrixAlgGroup.mem_points_unitary ℝ g).mp hg).1

/-- Let `n ≥ 0`. Then the unitary group `U(n)`, a real algebraic group, is reductive: over every
algebraically closed field `K` containing `ℝ`, with a square root `ι` of `-1`, the map
`[[A, -B], [B, A]] ↦ A + ιB` is an isomorphism of its points onto `GL_n(K)`, which acts irreducibly
on `Kⁿ`, so by Kolchin's theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup (n : ℕ) : IsReductiveAlgGroup (UnitaryGroups.{0} n) :=
  isReductiveAlgGroup_unitary

end Catalogue.UnitaryGroups
