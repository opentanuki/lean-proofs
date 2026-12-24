import Catalogue.PreprojectiveAlgebrasTypeA
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the preprojective algebras `Π(A_n)` that the record O000266 asserts, and their
commutativity.

A basis class `(t, i, j)` is the class of the paths from `i` to `j` of length `|i - j| + 2t`, and it
exists when `t ≤ i, j ≤ n - 1 - t`. The product of `(t, i, j)` and `(t', j, l)` is the class from
`i` to `l` whose length is the sum of the lengths, when that class exists.

* The partial product of the classes is associative (`isProduct_assoc`): when the class of the
  concatenation `xyz` exists, so do the classes of `xy` and of `yz`, because the excess `t` of a
  concatenation is at least the excess of each part, and exceeds the distance of an inner vertex to
  the boundary whenever a part does. So `Π(A_n)` is associative (`isAssociative`).
* The sum of the trivial paths `(0, i, i)` is an identity (`isUnital`).
* For `n ≥ 2`, `Π(A_n)` is not commutative (`not_isCommutative`): the arrow `a` from `0` to `1`
  satisfies `e_0 a = a` and `a e_0 = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace PreprojectiveAlgebrasTypeA

/-- The distance of two vertices is `b - a` or `a - b`. -/
theorem dist_cases (a b : ℕ) : (a ≤ b ∧ dist a b = b - a) ∨ (b < a ∧ dist a b = a - b) := by
  simp only [dist, Nat.max_def, Nat.min_def]
  split_ifs <;> omega

/-- The bounds of a class: `t ≤ start, finish ≤ n - 1 - t`. -/
theorem index_bounds {n : ℕ} (x : Index n) :
    (x.1 : ℕ) ≤ start x ∧ (x.1 : ℕ) ≤ finish x ∧ start x + x.1 < n ∧ finish x + x.1 < n ∧
      (x.1 : ℕ) < (n + 1) / 2 := by
  have h1 := x.2.1.isLt
  have h2 := x.2.2.isLt
  have h3 := x.1.isLt
  simp only [start, finish]
  omega

/-- The class of the paths from `s` to `f` with excess `t`, for `t ≤ s, f ≤ n - 1 - t`. -/
def mk {n : ℕ} (t s f : ℕ) (hs : t ≤ s) (hf : t ≤ f) (hs' : s + t < n) (hf' : f + t < n) :
    Index n :=
  ⟨⟨t, by omega⟩, (⟨s - t, by simp only; omega⟩, ⟨f - t, by simp only; omega⟩)⟩

theorem mk_fst {n t s f : ℕ} (hs hf hs' hf') : ((mk (n := n) t s f hs hf hs' hf').1 : ℕ) = t := rfl

theorem start_mk {n t s f : ℕ} (hs hf hs' hf') : start (mk (n := n) t s f hs hf hs' hf') = s := by
  simp only [start, mk]; omega

theorem finish_mk {n t s f : ℕ} (hs hf hs' hf') : finish (mk (n := n) t s f hs hf hs' hf') = f := by
  simp only [finish, mk]; omega

/-- A class is determined by its excess, its start, and its end. -/
theorem index_ext {n : ℕ} {x y : Index n} (h1 : (x.1 : ℕ) = y.1) (h2 : start x = start y)
    (h3 : finish x = finish y) : x = y := by
  obtain ⟨t, a, b⟩ := x
  obtain ⟨t', a', b'⟩ := y
  obtain rfl : t = t' := Fin.ext h1
  simp only [start, finish] at h2 h3
  obtain rfl : a = a' := Fin.ext (by omega)
  obtain rfl : b = b' := Fin.ext (by omega)
  rfl

/-- The partial product of the classes is a partial function. -/
theorem isProduct_unique {n : ℕ} (x y z z' : Index n) (h : IsProduct x y z)
    (h' : IsProduct x y z') : z = z' :=
  index_ext (by have := h.2.2.2; have := h'.2.2.2; omega)
    (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)

/-- The distances along `a, b, c` exceed the distance from `a` to `c` by an even number. -/
theorem dist_tri (a b c : ℕ) : ∃ k, dist a b + dist b c = dist a c + 2 * k := by
  refine ⟨(dist a b + dist b c - dist a c) / 2, ?_⟩
  have := dist_cases a b
  have := dist_cases b c
  have := dist_cases a c
  omega

/-- A path from `a` through `b` to `c` exceeds the distance from `a` to `c` by at least twice the
amount by which `b` lies below `a` and `c`. -/
theorem dist_interior (a b c : ℕ) :
    2 * a ≤ 2 * b + dist a b + dist b c - dist a c ∨ 2 * c ≤ 2 * b + dist a b + dist b c - dist a c := by
  have := dist_cases a b
  have := dist_cases b c
  have := dist_cases a c
  omega

/-- A path from `a` through `b` to `c`, all below `n`, exceeds the distance from `a` to `c` by at
least twice the amount by which `b` lies above `a` and `c`. -/
theorem dist_interior' {n : ℕ} (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
    2 * (n - 1 - a) ≤ 2 * (n - 1 - b) + dist a b + dist b c - dist a c ∨
      2 * (n - 1 - c) ≤ 2 * (n - 1 - b) + dist a b + dist b c - dist a c := by
  have := dist_cases a b
  have := dist_cases b c
  have := dist_cases a c
  omega

/-- The partial product of the classes is associative: `(xy)z = l` exactly when `x(yz) = l`. -/
theorem isProduct_assoc {n : ℕ} (x y z l : Index n) :
    (∃ m, IsProduct x y m ∧ IsProduct m z l) ↔ ∃ m, IsProduct y z m ∧ IsProduct x m l := by
  have bx := index_bounds x
  have by' := index_bounds y
  have bz := index_bounds z
  have bl := index_bounds l
  constructor
  · rintro ⟨m, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have hz : start z = finish y := h5.symm.trans h3
    rw [h2, h3] at h8
    rw [hz] at h8 bz
    rw [h1] at h4 bx
    rw [h6, h2, h7] at bl
    obtain ⟨k1, hk1⟩ := dist_tri (start y) (finish y) (finish z)
    obtain ⟨k2, hk2⟩ := dist_tri (start x) (start y) (finish z)
    have hc := dist_interior (start x) (start y) (finish z)
    have hc' := dist_interior' (n := n) (start x) (start y) (finish z) (by omega) (by omega)
      (by omega)
    have hs : (y.1 : ℕ) + z.1 + k1 ≤ start y := by omega
    have hf : (y.1 : ℕ) + z.1 + k1 ≤ finish z := by omega
    have hs' : start y + ((y.1 : ℕ) + z.1 + k1) < n := by omega
    have hf' : finish z + ((y.1 : ℕ) + z.1 + k1) < n := by omega
    refine ⟨mk _ _ _ hs hf hs' hf', ⟨by rw [hz], start_mk .., finish_mk .., ?_⟩,
      ⟨by rw [start_mk, h1], by rw [h6, h2], by rw [finish_mk, h7], ?_⟩⟩
    · (try simp only [mk_fst]); (try rw [hz]); omega
    · (try simp only [mk_fst, start_mk, finish_mk]); (try rw [h1]); omega
  · rintro ⟨m, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have hy : finish x = start y := h5.trans h2
    rw [h2, h3] at h8
    rw [← h1] at h4 bz
    rw [hy] at h8 bx
    rw [h6, h7, h3] at bl
    obtain ⟨k1, hk1⟩ := dist_tri (start x) (start y) (finish y)
    obtain ⟨k2, hk2⟩ := dist_tri (start x) (finish y) (finish z)
    have hc := dist_interior (start x) (finish y) (finish z)
    have hc' := dist_interior' (n := n) (start x) (finish y) (finish z) (by omega) (by omega)
      (by omega)
    have hs : (x.1 : ℕ) + y.1 + k1 ≤ start x := by omega
    have hf : (x.1 : ℕ) + y.1 + k1 ≤ finish y := by omega
    have hs' : start x + ((x.1 : ℕ) + y.1 + k1) < n := by omega
    have hf' : finish y + ((x.1 : ℕ) + y.1 + k1) < n := by omega
    refine ⟨mk _ _ _ hs hf hs' hf', ⟨hy, start_mk .., finish_mk .., ?_⟩,
      ⟨by rw [finish_mk, h1], by rw [h6, start_mk], by rw [h7, h3], ?_⟩⟩
    · (try simp only [mk_fst]); (try rw [hy]); omega
    · (try simp only [mk_fst, start_mk, finish_mk]); (try rw [← h1]); omega

/-- The structure constants of `Π(A_n)` satisfy the associativity equations. -/
theorem tensor_assoc {n : ℕ} {F : Type*} [Field F] : IsAssoc (tensor n F) :=
  numbered_assoc _ (relTensor_assoc _ _ isProduct_unique isProduct_assoc
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))

/-- `Π(A_n)` is associative over every field `F`. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (PreprojectiveAlgebrasTypeA n F) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc tensor_assoc)

/-- The trivial paths are the classes `(0, i, i)`. -/
def IsTrivial {n : ℕ} (x : Index n) : Prop := (x.1 : ℕ) = 0 ∧ start x = finish x

instance {n : ℕ} (x : Index n) : Decidable (IsTrivial x) := by unfold IsTrivial; infer_instance

/-- The coordinates of the sum of the trivial paths. -/
def unitVec (n : ℕ) (F : Type*) [Field F] (x : Index n) : F := if IsTrivial x then 1 else 0

/-- The trivial path at the vertex `i`. -/
def trivialAt {n : ℕ} (i : ℕ) (hi : i < n) : Index n := mk 0 i i (Nat.zero_le _) (Nat.zero_le _)
  (by omega) (by omega)

theorem trivialAt_isTrivial {n i : ℕ} (hi : i < n) : IsTrivial (trivialAt (n := n) i hi) :=
  ⟨rfl, by simp only [trivialAt, start_mk, finish_mk]⟩

/-- A trivial path is the trivial path at its start. -/
theorem eq_trivialAt {n : ℕ} {x : Index n} (hx : IsTrivial x) (hi : start x < n) :
    x = trivialAt (start x) hi :=
  index_ext hx.1 (by simp only [trivialAt, start_mk]) (by simp only [trivialAt, finish_mk, hx.2])

/-- The sum of the trivial paths is a left identity. -/
theorem unit_isLeftUnit {n : ℕ} {F : Type*} [Field F] :
    IsLeftUnit (relTensor (IsProduct (n := n)) fun _ _ => (1 : F)) (unitVec n F) := by
  intro y z
  have b := index_bounds y
  have d := dist_cases (start y) (finish y)
  rw [sum_eq_single (trivialAt (start y) (by omega)) (fun x _ hx => ?_)
    (fun h => absurd (mem_univ _) h)]
  · rw [unitVec, ite_eq_left (trivialAt_isTrivial _), one_mul, relTensor]
    by_cases hyz : y = z
    · subst hyz
      rw [ite_eq_left, ite_eq_left rfl]
      refine ⟨by simp only [trivialAt, finish_mk], by simp only [trivialAt, start_mk], rfl, ?_⟩
      simp only [trivialAt, mk_fst, start_mk, finish_mk]
      have := dist_cases (start y) (start y)
      omega
    · rw [ite_eq_right (fun h => hyz ?_), ite_eq_right hyz]
      have bz := index_bounds z
      have dz := dist_cases (start z) (finish z)
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [trivialAt, mk_fst, start_mk, finish_mk] at h1 h2 h3 h4
      have := dist_cases (start y) (start y)
      exact index_ext (by omega) (by omega) h3.symm
  · rw [unitVec, relTensor]
    by_cases hx' : IsTrivial x
    · rw [ite_eq_left hx', one_mul, ite_eq_right]
      rintro ⟨h1, -, -, -⟩
      have bx := index_bounds x
      exact hx (by rw [eq_trivialAt hx' (by omega)]; simp only [h1, hx'.2])
    · rw [ite_eq_right hx', zero_mul]

/-- The sum of the trivial paths is a right identity. -/
theorem unit_isRightUnit {n : ℕ} {F : Type*} [Field F] :
    IsRightUnit (relTensor (IsProduct (n := n)) fun _ _ => (1 : F)) (unitVec n F) := by
  intro x z
  have b := index_bounds x
  have d := dist_cases (start x) (finish x)
  rw [sum_eq_single (trivialAt (finish x) (by omega)) (fun y _ hy => ?_)
    (fun h => absurd (mem_univ _) h)]
  · rw [unitVec, ite_eq_left (trivialAt_isTrivial _), one_mul, relTensor]
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left, ite_eq_left rfl]
      refine ⟨by simp only [trivialAt, start_mk], rfl, by simp only [trivialAt, finish_mk], ?_⟩
      simp only [trivialAt, mk_fst, start_mk, finish_mk]
      have := dist_cases (finish x) (finish x)
      omega
    · rw [ite_eq_right (fun h => hxz ?_), ite_eq_right hxz]
      have bz := index_bounds z
      have dz := dist_cases (start z) (finish z)
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [trivialAt, mk_fst, start_mk, finish_mk] at h1 h2 h3 h4
      have := dist_cases (finish x) (finish x)
      exact index_ext (by omega) h2.symm (by omega)
  · rw [unitVec, relTensor]
    by_cases hy' : IsTrivial y
    · rw [ite_eq_left hy', one_mul, ite_eq_right]
      rintro ⟨h1, -, -, -⟩
      have by' := index_bounds y
      exact hy (by rw [eq_trivialAt hy' (by omega)]; simp only [h1])
    · rw [ite_eq_right hy', zero_mul]

/-- `Π(A_n)` is unital, with the sum of the trivial paths as identity, over every field `F`. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (PreprojectiveAlgebrasTypeA n F) :=
  ⟨⟨_, fun x => ⟨StructAlg.mul_of_isLeftUnit (numbered_isLeftUnit _ unit_isLeftUnit) x,
    StructAlg.mul_of_isRightUnit (numbered_isRightUnit _ unit_isRightUnit) x⟩⟩⟩

/-- For `n ≥ 2`, `Π(A_n)` is not commutative over any field `F`: the arrow `a` from `0` to `1`
satisfies `e_0 a = a` and `a e_0 = 0`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    ¬IsCommutative (PreprojectiveAlgebrasTypeA n F) := by
  let e0 : Index n := mk 0 0 0 le_rfl le_rfl (by omega) (by omega)
  let a : Index n := mk 0 0 1 le_rfl (Nat.zero_le _) (by omega) (by omega)
  refine not_isCommutative_relTensor _ IsProduct (i := e0) (j := a) (k := a) ?_ ?_
  · refine ⟨?_, ?_, rfl, ?_⟩ <;> simp only [e0, a, start_mk, finish_mk, mk_fst]
    simp [dist]
  · rintro ⟨h1, -, -, -⟩
    simp only [e0, a, start_mk, finish_mk] at h1
    exact absurd h1 one_ne_zero

end PreprojectiveAlgebrasTypeA

end Catalogue
