import Catalogue.UnitriangularGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesMatrices
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-! The properties of the unitriangular groups `UT_n(q)` of the upper unitriangular `n × n` matrices
over `𝔽_q` that the record O000713 asserts: `UT_n(q)` is a `p`-group for the characteristic `p` of
`𝔽_q` (over every field of characteristic `p`), and hence nilpotent, solvable, and supersolvable; it
is abelian exactly when `n ≤ 2`, cyclic when `n = 1` and not when `n ≥ 3`, not simple when `n = 1` or
`n ≥ 3`, and perfect exactly when `n = 1`. In Lean `UT_n(K)` is the group of points of the framework's
unipotent group. An element is `1 + N` with `N` strictly upper triangular, so `N^n = 0` and
`(1 + N)^{p^n} = 1 + N^{p^n} = 1` in characteristic `p`. -/

namespace Catalogue.UnitriangularGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices
  OpenTanuki.AlgebraicGroups Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- An invertible matrix lies in `UT_n(K)` exactly when it is upper triangular with ones on the
diagonal. -/
theorem mem_iff (g : GL (Fin n) K) : g ∈ (MatrixAlgGroup.unipotent K n).points K ↔
    g.val.BlockTriangular id ∧ ∀ i, g.val i i = 1 :=
  MatrixAlgGroup.mem_points_unipotent K K g

/-- The entries of an element `g` of `UT_n(K)` below the diagonal vanish. -/
theorem apply_of_lt (g : UnitriangularGroupsOverFiniteFields n K) {i j : Fin n} (h : j < i) :
    g.1.val i j = 0 :=
  ((mem_iff n K g.1).1 g.2).1 h

/-- The diagonal entries of an element `g` of `UT_n(K)` are `1`. -/
theorem apply_self (g : UnitriangularGroupsOverFiniteFields n K) (i : Fin n) : g.1.val i i = 1 :=
  ((mem_iff n K g.1).1 g.2).2 i

/-- Let `N` be a strictly upper triangular matrix. Then the entry `(i, j)` of `N^k` vanishes when
`j < i + k`. -/
theorem strict_pow_apply_eq_zero {N : Matrix (Fin n) (Fin n) K}
    (hN : ∀ i j : Fin n, (j : ℕ) ≤ i → N i j = 0) (k : ℕ) :
    ∀ i j : Fin n, (j : ℕ) < i + k → (N ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, one_apply_ne]
    exact fun e => by subst e; omega
  | succ k ih =>
    intro i j h
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) < i + k
    · rw [ih i l hl, zero_mul]
    · rw [hN l j (by omega), mul_zero]

/-- Let `N` be a strictly upper triangular `n × n` matrix. Then `N^n = 0`. -/
theorem strict_pow_eq_zero {N : Matrix (Fin n) (Fin n) K}
    (hN : ∀ i j : Fin n, (j : ℕ) ≤ i → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strict_pow_apply_eq_zero n K hN n i j (by omega)

/-- Let `K` be a field of characteristic `p`. Then every element `g` of `UT_n(K)` satisfies
`g^{p^n} = 1`. -/
theorem pow_eq_one (p : ℕ) [Fact p.Prime] [CharP K p] (g : UnitriangularGroupsOverFiniteFields n K) :
    g ^ (p ^ n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN : ∀ i j : Fin n, (j : ℕ) ≤ i → (g.1.val - 1) i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · rw [Matrix.sub_apply, apply_of_lt n K g h, one_apply_ne (fun e => by subst e; omega), sub_zero]
    · obtain rfl : j = i := Fin.ext h
      rw [Matrix.sub_apply, apply_self, one_apply_eq, sub_self]
  have hlt : n < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hA : g.1.val ^ (p ^ n) = 1 := by
    calc g.1.val ^ (p ^ n) = (1 + (g.1.val - 1)) ^ (p ^ n) := by rw [add_sub_cancel]
      _ = 1 ^ (p ^ n) + (g.1.val - 1) ^ (p ^ n) :=
          add_pow_char_pow_of_commute _ _ (Commute.one_left _)
      _ = 1 := by
          rw [one_pow, show p ^ n = n + (p ^ n - n) by omega, pow_add, strict_pow_eq_zero n K hN,
            zero_mul, add_zero]
  apply Subtype.ext
  apply Units.ext
  simp [hA]

/-- Let `K` be a field of characteristic `p` and `n ≥ 1`. Then `UT_n(K)` is a `p`-group. -/
theorem isPGroup (_hn : 1 ≤ n) (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsPGroup p (UnitriangularGroupsOverFiniteFields n K) :=
  fun g => ⟨n, pow_eq_one n K p g⟩

/-- Let `K` be a finite field and `n ≥ 1`. Then `UT_n(K)` is a finite `p`-group for the characteristic `p` of
`K`. -/
theorem exists_isPGroup [Fintype K] (hn : 1 ≤ n) :
    ∃ p, p.Prime ∧ IsPGroup p (UnitriangularGroupsOverFiniteFields n K) := by
  obtain ⟨p, hc, -, hp, -⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, isPGroup n K hn p⟩

/-- Let `K` be a finite field and `n ≥ 1`. Then `UT_n(K)` is nilpotent, since it is a finite `p`-group. -/
theorem isNilpotentGroup [Fintype K] (hn : 1 ≤ n) :
    IsNilpotentGroup (UnitriangularGroupsOverFiniteFields n K) := by
  obtain ⟨p, hp, h⟩ := exists_isPGroup n K hn
  have : Fact p.Prime := ⟨hp⟩
  exact isNilpotentGroup_of_isPGroup h

/-- Let `K` be a finite field and `n ≥ 1`. Then `UT_n(K)` is solvable. -/
theorem isSolvableGroup [Fintype K] (hn : 1 ≤ n) :
    IsSolvableGroup (UnitriangularGroupsOverFiniteFields n K) :=
  IsNilpotentGroup.isSolvableGroup (isNilpotentGroup n K hn)

/-- Let `K` be a finite field and `n ≥ 1`. Then `UT_n(K)` is supersolvable, since it is a finite `p`-group. -/
theorem isSupersolvableGroup [Fintype K] (hn : 1 ≤ n) :
    IsSupersolvableGroup (UnitriangularGroupsOverFiniteFields n K) := by
  obtain ⟨p, hp, h⟩ := exists_isPGroup n K hn
  have : Fact p.Prime := ⟨hp⟩
  exact isSupersolvableGroup_of_isPGroup h

/-- Let `1 ≤ n ≤ 2`. Then `UT_n(K)` is abelian: it is trivial for `n = 1`, and for `n = 2` the products
of `[[1, a], [0, 1]]` and `[[1, b], [0, 1]]` in both orders are `[[1, a + b], [0, 1]]`. -/
theorem isCommutative (hn1 : 1 ≤ n) (hn : n ≤ 2) :
    IsCommutative (UnitriangularGroupsOverFiniteFields n K) := by
  refine isCommutative_of_comm fun g h => ?_
  apply Subtype.ext
  apply Units.ext
  show g.1.val * h.1.val = h.1.val * g.1.val
  ext i j
  simp only [mul_apply]
  interval_cases n
  · fin_cases i; fin_cases j; simp [mul_comm]
  · have g10 := apply_of_lt 2 K g (i := 1) (j := 0) (by decide)
    have h10 := apply_of_lt 2 K h (i := 1) (j := 0) (by decide)
    have g0 := apply_self 2 K g 0
    have g1 := apply_self 2 K g 1
    have h0 := apply_self 2 K h 0
    have h1 := apply_self 2 K h 1
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, g10, h10, g0, g1, h0, h1, add_comm]

/-- Let `i < j`. Then the transvection `1 + c e_{ij}` lies in `UT_n(K)`. -/
theorem transvectionGL_mem {i j : Fin n} (hij : i < j) (c : K) :
    transvectionGL i j hij.ne c ∈ (MatrixAlgGroup.unipotent K n).points K := by
  rw [mem_iff]
  refine ⟨fun r s hrs => ?_, fun r => ?_⟩
  · have hrs' : s < r := hrs
    have h1 : r ≠ s := ne_of_gt hrs'
    have h2 : ¬ (i = r ∧ j = s) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hrs'
    rw [transvectionGL_val, transvection_apply]
    simp [h1, h2]
  · have h2 : ¬ (i = r ∧ j = r) := by rintro ⟨rfl, h⟩; exact hij.ne h.symm
    rw [transvectionGL_val, transvection_apply]
    simp [h2]

/-- The transvection `1 + e_{ij}` for `i < j` as an element of `UT_n(K)`. -/
def u {i j : Fin n} (hij : i < j) : UnitriangularGroupsOverFiniteFields n K :=
  ⟨transvectionGL i j hij.ne 1, transvectionGL_mem n K hij 1⟩

/-- Let `i, j, k` be distinct. Then the transvections `1 + e_{ij}` and `1 + e_{jk}` do not commute:
the entries `(i, k)` of their products in the two orders are `1` and `0`. -/
theorem transvection_mul_ne' {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    transvection i j (1 : K) * transvection j k 1 ≠ transvection j k 1 * transvection i j 1 := by
  intro e
  simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    single_mul_single_same] at e
  have e' := congrFun (congrFun e i) k
  simp [hik, hjk, hij.symm, hik.symm] at e'

/-- Let `n ≥ 3`. Then `1 + e_{12}` and `1 + e_{23}` do not commute. -/
theorem u_mul_ne (hn : 3 ≤ n) :
    u n K (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.lt_def]) *
      u n K (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.lt_def]) ≠
    u n K (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.lt_def]) *
      u n K (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.lt_def]) := fun e =>
  transvection_mul_ne' n K (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, by omega⟩)
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (congrArg (fun g : UnitriangularGroupsOverFiniteFields n K => g.1.val) e)

/-- Let `n ≥ 3`. Then `UT_n(K)` is not abelian. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (UnitriangularGroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne (u_mul_ne n K hn)

/-- The group `UT_1(K)` is trivial. -/
instance subsingleton_one : Subsingleton (UnitriangularGroupsOverFiniteFields 1 K) := by
  refine ⟨fun g h => ?_⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  rw [apply_self 1 K g, apply_self 1 K h]

/-- The group `UT_1(K)` is cyclic. -/
theorem isCyclicGroup_one : IsCyclicGroup (UnitriangularGroupsOverFiniteFields 1 K) :=
  isCyclic_of_subsingleton

/-- Let `n ≥ 3`. Then `UT_n(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 3 ≤ n) : ¬ IsCyclicGroup (UnitriangularGroupsOverFiniteFields n K) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n K hn)

/-- The trivial group `UT_1(K)` is not simple. -/
theorem not_isSimpleGroup_one : ¬ IsSimpleGroup (UnitriangularGroupsOverFiniteFields 1 K) :=
  not_isSimpleGroup_of_subsingleton

/-- The trivial group `UT_1(K)` is perfect. -/
theorem isPerfectGroup_one : IsPerfectGroup (UnitriangularGroupsOverFiniteFields 1 K) :=
  isPerfectGroup_of_subsingleton

/-- Let `n ≥ 2`. Then the transvection `z ≔ 1 + e_{1n}` is central in `UT_n(K)`: for every element
`g`, `g e_{1n} = e_{1n}` and `e_{1n} g = e_{1n}`, since the first column and the last row of `g` are
those of the identity. -/
theorem u_corner_mem_center (hn : 2 ≤ n) :
    u n K (i := ⟨0, by omega⟩) (j := ⟨n - 1, by omega⟩) (by simp [Fin.lt_def]; omega) ∈
      Subgroup.center (UnitriangularGroupsOverFiniteFields n K) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Units.ext
  show g.1.val * transvection _ _ 1 = transvection _ _ 1 * g.1.val
  set A : Matrix (Fin n) (Fin n) K := g.1.val
  set i0 : Fin n := ⟨0, by omega⟩
  set l : Fin n := ⟨n - 1, by omega⟩
  have hcol : ∀ r, A r i0 = if r = i0 then 1 else 0 := fun r => by
    by_cases hr : r = i0
    · subst hr; simp [A, apply_self]
    · simp only [hr, ite_false]
      exact apply_of_lt n K g (lt_of_le_of_ne (Fin.le_def.2 (Nat.zero_le _)) (Ne.symm hr))
  have hrow : ∀ s, A l s = if s = l then 1 else 0 := fun s => by
    by_cases hs : s = l
    · subst hs; simp [A, apply_self]
    · simp only [hs, ite_false]
      exact apply_of_lt n K g (lt_of_le_of_ne (Fin.le_def.2 (by simp [l]; omega)) hs)
  have h1 : A * single i0 l (1 : K) = single i0 l 1 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [single_apply, mul_ite, mul_one, mul_zero]
    by_cases hs : l = s
    · subst hs; simp [hcol, eq_comm]
    · simp [hs]
  have h2 : single i0 l (1 : K) * A = single i0 l 1 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [single_apply, ite_mul, one_mul, zero_mul]
    by_cases hr : i0 = r
    · subst hr; simp [hrow, eq_comm]
    · simp [hr]
  simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, h1, h2]

/-- Let `n ≥ 3`. Then `UT_n(K)` is not simple: the central transvection `1 + e_{1n} ≠ 1` generates a
proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup (hn : 3 ≤ n) : ¬ IsSimpleGroup (UnitriangularGroupsOverFiniteFields n K) := by
  refine not_isSimpleGroup_of_mem_center (u_corner_mem_center n K (by omega)) (fun h => ?_)
    (not_isCommutative n K hn)
  have e' := congrFun (congrFun (congrArg (fun g : UnitriangularGroupsOverFiniteFields n K => g.1.val) h)
    ⟨0, by omega⟩) ⟨n - 1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  simp [u, transvection_apply, hne] at e'

/-- Let `n ≥ 2` and let `K` be a finite field. Then `UT_n(K)` is not perfect, since it is solvable and
nontrivial. -/
theorem not_isPerfectGroup [Fintype K] (hn : 2 ≤ n) :
    ¬ IsPerfectGroup (UnitriangularGroupsOverFiniteFields n K) := by
  have : Nontrivial (UnitriangularGroupsOverFiniteFields n K) := by
    refine ⟨⟨u n K (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.lt_def]), 1, fun h => ?_⟩⟩
    have e' := congrFun (congrFun (congrArg (fun g : UnitriangularGroupsOverFiniteFields n K => g.1.val) h)
      ⟨0, by omega⟩) ⟨1, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [u, transvection_apply, hne] at e'
  exact not_isPerfectGroup_of_isSolvableGroup (isSolvableGroup n K (by omega))

end Catalogue.UnitriangularGroupsOverFiniteFields
