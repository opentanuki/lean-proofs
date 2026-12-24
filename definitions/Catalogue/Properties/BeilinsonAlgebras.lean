import Catalogue.BeilinsonAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Beilinson algebras `B(ℓ, m)` that the record O000267 asserts, and their
commutativity.

A basis path `(i, k, r)` is the `r`-th monomial of degree `k` in `m` commuting variables, as a path
from `i` to `i + k`; the monomials of degree `k` are listed without repetition, each exponent vector
with sum `k` exactly once (`exists_index`, `index_unique`).

* The partial product of the paths is associative (`isProduct_assoc`): the concatenation of three
  paths exists exactly when each of the two partial concatenations does, with the same exponent
  vector `e + e' + e''`. So `B(ℓ, m)` is associative (`isAssociative`).
* The sum of the trivial paths `(i, 0, 0)` is an identity (`isUnital`).
* For `ℓ ≥ 1` and `m ≥ 1`, `B(ℓ, m)` is not commutative (`not_isCommutative`): an arrow `x` from
  `0` to `1` satisfies `e_0 x = x` and `x e_0 = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace BeilinsonAlgebras

/-- An entry of a list within its length is its element. -/
theorem getD_of_lt {α : Type*} (l : List α) {n : ℕ} (h : n < l.length) (d : α) :
    l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Every exponent vector with sum `k` is a listed monomial of degree `k`. -/
theorem exists_index (m k : ℕ) (e : Fin m → ℕ) (he : ∑ i, e i = k) :
    ∃ r : Fin ((m + k - 1).choose k), (monomials m k).getD r 0 = e := by
  have hmem : e ∈ monomials m k := by
    rw [monomials, List.mem_reverse, List.Nat.mem_antidiagonalTuple]
    exact he
  obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨⟨r, by rw [← length_monomials]; exact hr⟩, ?_⟩
  rw [getD_of_lt _ hr, hre]

/-- The listed monomials of degree `k` are distinct. -/
theorem index_unique {m k : ℕ} {r r' : Fin ((m + k - 1).choose k)}
    (h : (monomials m k).getD r 0 = (monomials m k).getD r' 0) : r = r' := by
  have hr : (r : ℕ) < (monomials m k).length := by rw [length_monomials]; exact r.isLt
  have hr' : (r' : ℕ) < (monomials m k).length := by rw [length_monomials]; exact r'.isLt
  rw [getD_of_lt _ hr, getD_of_lt _ hr'] at h
  exact Fin.ext ((List.nodup_reverse.2 (List.Nat.nodup_antidiagonalTuple m k)).getElem_inj_iff.1 h)

/-- The exponent vector of a path of degree `k` has sum `k`. -/
theorem sum_exponent {ℓ m : ℕ} (x : Index ℓ m) : ∑ i, exponent x i = x.2.1 := by
  have hr : (x.2.2 : ℕ) < (monomials m x.2.1).length := by rw [length_monomials]; exact x.2.2.isLt
  have hmem : exponent x ∈ monomials m x.2.1 := by
    rw [exponent, getD_of_lt _ hr]
    exact List.getElem_mem hr
  rw [monomials, List.mem_reverse, List.Nat.mem_antidiagonalTuple] at hmem
  exact hmem

/-- A path is determined by its start, its degree, and its exponent vector. -/
theorem index_ext {ℓ m : ℕ} {x y : Index ℓ m} (h1 : x.1 = y.1) (h2 : (x.2.1 : ℕ) = y.2.1)
    (h3 : exponent x = exponent y) : x = y := by
  obtain ⟨i, k, r⟩ := x
  obtain ⟨i', k', r'⟩ := y
  obtain rfl : i = i' := h1
  obtain rfl : k = k' := Fin.ext h2
  obtain rfl : r = r' := index_unique h3
  rfl

/-- The path from `i` with degree `k` and exponent vector `e`, for `i + k ≤ ℓ` and `∑ e = k`. -/
theorem exists_path {ℓ m : ℕ} (i k : ℕ) (e : Fin m → ℕ) (hi : i < ℓ + 1) (hk : k < ℓ + 1 - i)
    (he : ∑ j, e j = k) : ∃ x : Index ℓ m, (x.1 : ℕ) = i ∧ (x.2.1 : ℕ) = k ∧ exponent x = e := by
  obtain ⟨r, hr⟩ := exists_index m k e he
  exact ⟨⟨⟨i, hi⟩, ⟨⟨k, hk⟩, r⟩⟩, rfl, rfl, hr⟩

/-- The partial product of the paths is a partial function. -/
theorem isProduct_unique {ℓ m : ℕ} (x y z z' : Index ℓ m) (h : IsProduct x y z)
    (h' : IsProduct x y z') : z = z' :=
  index_ext (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)

/-- The partial product of the paths is associative: `(xy)z = l` exactly when `x(yz) = l`. -/
theorem isProduct_assoc {ℓ m : ℕ} (x y z l : Index ℓ m) :
    (∃ M, IsProduct x y M ∧ IsProduct M z l) ↔ ∃ M, IsProduct y z M ∧ IsProduct x M l := by
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  have hz := z.2.1.isLt
  have hl := l.2.1.isLt
  have hy1 := y.1.isLt
  constructor
  · rintro ⟨M, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have h2' : (M.1 : ℕ) = x.1 := congrArg Fin.val h2
    have h6' : (l.1 : ℕ) = M.1 := congrArg Fin.val h6
    obtain ⟨M', hM1, hM2, hM3⟩ := exists_path (ℓ := ℓ) y.1 (y.2.1 + z.2.1)
      (exponent y + exponent z) y.1.isLt (by omega)
      (by simp only [Pi.add_apply, sum_add_distrib, sum_exponent])
    refine ⟨M', ⟨by omega, Fin.ext hM1, hM2, hM3⟩,
      ⟨by omega, h6.trans h2, by omega, ?_⟩⟩
    rw [h8, h4, hM3, add_assoc]
  · rintro ⟨M, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have h2' : (M.1 : ℕ) = y.1 := congrArg Fin.val h2
    have h6' : (l.1 : ℕ) = x.1 := congrArg Fin.val h6
    obtain ⟨M', hM1, hM2, hM3⟩ := exists_path (ℓ := ℓ) x.1 (x.2.1 + y.2.1)
      (exponent x + exponent y) x.1.isLt (by omega)
      (by simp only [Pi.add_apply, sum_add_distrib, sum_exponent])
    refine ⟨M', ⟨by omega, Fin.ext hM1, hM2, hM3⟩,
      ⟨by omega, h6.trans (Fin.ext hM1).symm, by omega, ?_⟩⟩
    rw [h8, h4, hM3, add_assoc]

/-- The structure constants of `B(ℓ, m)` satisfy the associativity equations. -/
theorem tensor_assoc {ℓ m : ℕ} {F : Type*} [Field F] : IsAssoc (tensor ℓ m F) :=
  numbered_assoc _ (relTensor_assoc _ _ isProduct_unique isProduct_assoc
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))

/-- `B(ℓ, m)` is associative over every field `F`. -/
theorem isAssociative (ℓ m : ℕ) (F : Type*) [Field F] :
    IsAssociative (BeilinsonAlgebras ℓ m F) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc tensor_assoc)

/-- The trivial path at the vertex `i`. -/
def trivialAt {ℓ m : ℕ} (i : Fin (ℓ + 1)) : Index ℓ m :=
  ⟨i, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩⟩

/-- The exponent vector of a path of degree `0` is `0`. -/
theorem exponent_eq_zero {ℓ m : ℕ} {x : Index ℓ m} (hx : (x.2.1 : ℕ) = 0) : exponent x = 0 := by
  funext j
  have h := sum_exponent x
  rw [hx] at h
  exact Finset.sum_eq_zero_iff.1 h j (mem_univ j)

/-- A path of degree `0` is the trivial path at its start. -/
theorem eq_trivialAt {ℓ m : ℕ} {x : Index ℓ m} (hx : (x.2.1 : ℕ) = 0) : x = trivialAt x.1 :=
  index_ext rfl hx (by rw [exponent_eq_zero hx, exponent_eq_zero rfl])

/-- The coordinates of the sum of the trivial paths. -/
def unitVec (ℓ m : ℕ) (F : Type*) [Field F] (x : Index ℓ m) : F :=
  if (x.2.1 : ℕ) = 0 then 1 else 0

/-- The sum of the trivial paths is a left identity. -/
theorem unit_isLeftUnit {ℓ m : ℕ} {F : Type*} [Field F] :
    IsLeftUnit (relTensor (IsProduct (ℓ := ℓ) (m := m)) fun _ _ => (1 : F)) (unitVec ℓ m F) := by
  intro y z
  rw [sum_eq_single (trivialAt y.1) (fun x _ hx => ?_) (fun h => absurd (mem_univ _) h)]
  · rw [unitVec, ite_eq_left (show ((trivialAt (m := m) y.1).2.1 : ℕ) = 0 from rfl), one_mul,
      relTensor]
    by_cases hyz : y = z
    · subst hyz
      rw [ite_eq_left ⟨by simp [trivialAt], rfl, by simp [trivialAt], by
        rw [exponent_eq_zero (x := trivialAt y.1) rfl, zero_add]⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hyz (index_ext (h.2.1.trans rfl).symm
        (by rw [h.2.2.1]; simp [trivialAt])
        (by rw [h.2.2.2, exponent_eq_zero (x := trivialAt y.1) rfl, zero_add]))),
        ite_eq_right hyz]
  · rw [unitVec, relTensor]
    by_cases hx' : (x.2.1 : ℕ) = 0
    · rw [ite_eq_left hx', one_mul, ite_eq_right]
      rintro ⟨h1, -, -, -⟩
      exact hx (by rw [eq_trivialAt hx']; congr 1; exact Fin.ext (by omega))
    · rw [ite_eq_right hx', zero_mul]

/-- The sum of the trivial paths is a right identity. -/
theorem unit_isRightUnit {ℓ m : ℕ} {F : Type*} [Field F] :
    IsRightUnit (relTensor (IsProduct (ℓ := ℓ) (m := m)) fun _ _ => (1 : F)) (unitVec ℓ m F) := by
  intro x z
  have hx := x.2.1.isLt
  let v : Fin (ℓ + 1) := ⟨x.1 + x.2.1, by omega⟩
  rw [sum_eq_single (trivialAt v) (fun y _ hy => ?_) (fun h => absurd (mem_univ _) h)]
  · rw [unitVec, ite_eq_left (show ((trivialAt (m := m) v).2.1 : ℕ) = 0 from rfl), one_mul,
      relTensor]
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left ⟨rfl, rfl, by simp [trivialAt], by
        rw [exponent_eq_zero (x := trivialAt v) rfl, add_zero]⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hxz (index_ext h.2.1.symm (by rw [h.2.2.1]; simp [trivialAt])
        (by rw [h.2.2.2, exponent_eq_zero (x := trivialAt v) rfl, add_zero]))), ite_eq_right hxz]
  · rw [unitVec, relTensor]
    by_cases hy' : (y.2.1 : ℕ) = 0
    · rw [ite_eq_left hy', one_mul, ite_eq_right]
      rintro ⟨h1, -, -, -⟩
      exact hy (by rw [eq_trivialAt hy']; congr 1; exact Fin.ext h1)
    · rw [ite_eq_right hy', zero_mul]

/-- `B(ℓ, m)` is unital, with the sum of the trivial paths as identity, over every field `F`. -/
theorem isUnital (ℓ m : ℕ) (F : Type*) [Field F] : Properties.IsUnital (BeilinsonAlgebras ℓ m F) :=
  ⟨⟨_, fun x => ⟨StructAlg.mul_of_isLeftUnit (numbered_isLeftUnit _ unit_isLeftUnit) x,
    StructAlg.mul_of_isRightUnit (numbered_isRightUnit _ unit_isRightUnit) x⟩⟩⟩

/-- For `ℓ ≥ 1` and `m ≥ 1`, `B(ℓ, m)` is not commutative over any field `F`: an arrow `x` from `0`
to `1` satisfies `e_0 x = x` and `x e_0 = 0`. -/
theorem not_isCommutative {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (F : Type*) [Field F] :
    ¬IsCommutative (BeilinsonAlgebras ℓ m F) := by
  let x : Index ℓ m := ⟨⟨0, by omega⟩, ⟨⟨1, show 1 < ℓ + 1 - 0 by omega⟩,
    ⟨0, show 0 < (m + 1 - 1).choose 1 by simp; omega⟩⟩⟩
  refine not_isCommutative_relTensor _ IsProduct (i := trivialAt ⟨0, by omega⟩) (j := x) (k := x)
    ⟨by simp [trivialAt, x], rfl, by simp [trivialAt, x], by
      rw [exponent_eq_zero (x := trivialAt _) rfl, zero_add]⟩ ?_
  rintro ⟨h1, -, -, -⟩
  simp [trivialAt, x] at h1

end BeilinsonAlgebras

end Catalogue
