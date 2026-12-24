import Catalogue.JordanAlgebrasUpperTriangularMatrices
import Catalogue.Properties.Families.JordanAlgebras

/-! The properties of the Jordan algebras `T_n(F)^+` of upper triangular matrices that the record
O000233 asserts, over every field `F` in which `2` is invertible.

The positions `(i, j)`, `i ≤ j < n`, are listed once each by `positions n` (`mem_positions`,
`nodup_positions`, `length_positions`). So the coordinates are dual to the matrix units `E_ij`
(`coord_basisMatrix`), and every upper triangular matrix is the combination of the `E_ij` with its
coordinates (`reconstruct`). The map `f(x) := ∑ a, x_a E_a` into the `n × n` matrices is then
injective and carries the product to the symmetrized product,
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2` (`embed_mul`).

* `T_n(F)^+` is a Jordan algebra (`isJordan`), since the symmetrized product of an associative
  algebra satisfies the Jordan identity, and in particular it is commutative (`isCommutative`).
* `T_n(F)^+` is unital (`isUnital`), with the identity matrix as identity. -/

namespace Catalogue.JordanAlgebrasUpperTriangularMatrices

open OpenTanuki Finset Properties JordanAlgebras

/-- The positions of an upper triangular matrix are the pairs `i ≤ j < n`. -/
theorem mem_positions {n i j : ℕ} : (i, j) ∈ positions n ↔ i ≤ j ∧ j < n := by
  simp only [positions, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- Every listed position `(i, j)` has `i ≤ j < n`. -/
theorem le_of_mem_positions {n : ℕ} {p : ℕ × ℕ} (h : p ∈ positions n) : p.1 ≤ p.2 ∧ p.2 < n :=
  mem_positions.1 (by simpa using h)

/-- Each position is listed once. -/
theorem nodup_positions (n : ℕ) : (positions n).Nodup := by
  unfold positions
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_range.filter _).map fun a b h => ?_, ?_⟩
  · exact (Prod.mk.inj h).2
  · refine List.pairwise_lt_range.imp fun {a b} hab => ?_
    simp only [List.disjoint_left, List.mem_map, List.mem_filter]
    rintro _ ⟨c, -, rfl⟩ ⟨d, -, h⟩
    exact absurd (Prod.mk.inj h).1 (by omega)

/-- There are `n - i` numbers `j < n` with `i ≤ j`. -/
private theorem length_filter_le (n i : ℕ) :
    ((List.range n).filter (fun j => decide (i ≤ j))).length = n - i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : i ≤ n
    · simp [h]; omega
    · simp [h]; omega

/-- Twice the sum `∑_{i < n} (n - i)` is `n(n + 1)`. -/
private theorem two_mul_sum_sub :
    ∀ n, 2 * ((List.range n).map (fun i => n - i)).sum = n * (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have h1 : (List.range n).map (fun i => n + 1 - i) =
        (List.range n).map (fun i => (n - i) + 1) :=
      List.map_congr_left fun a ha => by simp at ha; omega
    rw [h1, List.sum_map_add]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_sub_cancel_left, add_zero]
    rw [mul_add, mul_add, ih]
    ring

/-- There are `n(n + 1)/2` positions. -/
theorem length_positions (n : ℕ) : (positions n).length = n * (n + 1) / 2 := by
  have h : (positions n).length = ((List.range n).map (fun i => n - i)).sum := by
    simp only [positions, List.length_flatMap, List.length_map, length_filter_le]
  have := two_mul_sum_sub n
  omega

variable (n : ℕ) (F : Type*) [Field F]

/-- The position with index `a`, which lies in the matrix. -/
theorem pos_lt (a : Fin (n * (n + 1) / 2)) :
    ((positions n).getD a (0, 0)).1 ≤ ((positions n).getD a (0, 0)).2 ∧
      ((positions n).getD a (0, 0)).2 < n := by
  have ha : (a : ℕ) < (positions n).length := by rw [length_positions]; exact a.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  exact le_of_mem_positions (List.getElem_mem ha)

/-- Distinct indices give distinct positions. -/
theorem pos_inj {a b : Fin (n * (n + 1) / 2)}
    (h : (positions n).getD a (0, 0) = (positions n).getD b (0, 0)) : a = b := by
  have ha : (a : ℕ) < (positions n).length := by rw [length_positions]; exact a.2
  have hb : (b : ℕ) < (positions n).length := by rw [length_positions]; exact b.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hb] at h
  exact Fin.ext ((nodup_positions n).getElem_inj_iff.1 h)

/-- The coordinate with index `c` is the entry at the position of `c`. -/
theorem coord_eq (c : Fin (n * (n + 1) / 2)) (M : Matrix (Fin n) (Fin n) F) :
    coord n F c M = M ⟨((positions n).getD c (0, 0)).1, by have := pos_lt n c; omega⟩
      ⟨((positions n).getD c (0, 0)).2, (pos_lt n c).2⟩ := by
  unfold coord
  rw [Finset.sum_eq_single ⟨((positions n).getD c (0, 0)).1, by have := pos_lt n c; omega⟩
    (fun b _ hb => Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right fun h => hb (Fin.ext (Prod.mk.inj h).1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨((positions n).getD c (0, 0)).2, (pos_lt n c).2⟩ (fun j _ hj => by
      rw [ite_eq_right fun h => hj (Fin.ext (Prod.mk.inj h).2)]) (by simp)]
  simp

/-- The coordinate as a linear form. -/
def coordₗ (c : Fin (n * (n + 1) / 2)) : Matrix (Fin n) (Fin n) F →ₗ[F] F where
  toFun := coord n F c
  map_add' M M' := by rw [coord_eq, coord_eq, coord_eq]; rfl
  map_smul' r M := by rw [coord_eq, coord_eq]; rfl

/-- The coordinates are dual to the matrix units. -/
theorem coord_basisMatrix (a c : Fin (n * (n + 1) / 2)) :
    coord n F c (basisMatrix n F a) = if a = c then 1 else 0 := by
  rw [coord_eq]
  simp only [basisMatrix]
  by_cases h : a = c
  · subst h; simp
  · rw [ite_eq_right fun e => h (pos_inj n e.symm), ite_eq_right h]

/-- An upper triangular matrix is the combination `∑ c, M_{pos c} E_c` of the matrix units. -/
theorem reconstruct (M : Matrix (Fin n) (Fin n) F) (hM : ∀ p q : Fin n, (q : ℕ) < p → M p q = 0) :
    ∑ c : Fin (n * (n + 1) / 2), coord n F c M • basisMatrix n F c = M := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, basisMatrix, smul_eq_mul, mul_ite, mul_one,
    mul_zero, coord_eq]
  by_cases hpq : (p : ℕ) ≤ q
  · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 (mem_positions.2 ⟨hpq, q.2⟩)
    have hi' : i < n * (n + 1) / 2 := by rw [← length_positions]; exact hi
    have hpos : (positions n).getD i (0, 0) = ((p : ℕ), (q : ℕ)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]; rfl
    rw [Finset.sum_eq_single ⟨i, hi'⟩ (fun b _ hb => by
      rw [ite_eq_right fun e => hb (pos_inj n (e.symm.trans hpos.symm))]) (by simp)]
    rw [ite_eq_left hpos.symm]
    have key : ∀ (x : ℕ × ℕ) (ha : x.1 < n) (hb : x.2 < n), x = ((p : ℕ), (q : ℕ)) →
        M ⟨x.1, ha⟩ ⟨x.2, hb⟩ = M p q := by rintro x ha hb rfl; rfl
    exact key _ _ _ hpos
  · rw [hM p q (by omega)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right fun e => by have := pos_lt n c; rw [← e] at this; omega]

variable [Invertible (2 : F)]

/-- The map `f(x) := ∑ a, x_a E_a` into the matrices is injective and
`f(x ∘ y) = (f(x) f(y) + f(y) f(x)) / 2`. -/
theorem embed_mul :
    Function.Injective (embed (T := tensor n F) fun a => basisMatrix n F a) ∧
      ∀ x y : JordanAlgebrasUpperTriangularMatrices n F,
        embed (fun a => basisMatrix n F a) (x * y) = ⅟(2 : F) •
          (embed (fun a => basisMatrix n F a) x * embed (fun a => basisMatrix n F a) y +
            embed (fun a => basisMatrix n F a) y * embed (fun a => basisMatrix n F a) x) := by
  -- the matrix units are upper triangular, and so are their symmetrized products
  have hupper : ∀ a : Fin (n * (n + 1) / 2), ∀ p q : Fin n, (q : ℕ) < p →
      basisMatrix n F a p q = 0 := fun a p q hqp => by
    simp only [basisMatrix]
    rw [ite_eq_right fun e => by have := pos_lt n a; rw [← e] at this; omega]
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) F, (∀ p q : Fin n, (q : ℕ) < p → X p q = 0) →
      (∀ p q : Fin n, (q : ℕ) < p → Y p q = 0) → ∀ p q : Fin n, (q : ℕ) < p → (X * Y) p q = 0 :=
    fun X Y hX hY p q hqp => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ℕ) < p
      · rw [hX p j hj, zero_mul]
      · rw [hY j q (by omega), mul_zero]
  refine ⟨embed_injective _ (coordₗ n F) fun a c => coord_basisMatrix n F a c,
    JordanAlgebras.embed_mul _ (coordₗ n F) ⅟2 (fun _ _ _ => rfl) fun a b =>
      reconstruct n F _ fun p q hqp => ?_⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, hmul _ _ (hupper a) (hupper b) p q hqp,
    hmul _ _ (hupper b) (hupper a) p q hqp, add_zero, smul_zero]

/-- For every `n` and every field `F` in which `2` is invertible, `T_n(F)^+` is a Jordan
algebra. -/
theorem isJordan : IsJordan (JordanAlgebrasUpperTriangularMatrices n F) :=
  Nonassoc.isJordan_of_symmetrized _ _ (embed_mul n F).1 (embed_mul n F).2

/-- For every `n` and every field `F` in which `2` is invertible, `T_n(F)^+` is commutative. -/
theorem isCommutative : IsCommutative (JordanAlgebrasUpperTriangularMatrices n F) :=
  isCommutative_iff.2 (isJordan n F).1

/-- For every `n` and every field `F` in which `2` is invertible, `T_n(F)^+` is unital, with the
identity matrix as identity. -/
theorem isUnital : Properties.IsUnital (JordanAlgebrasUpperTriangularMatrices n F) := by
  refine isUnital_of_embed _ _ (embed_mul n F).1 (embed_mul n F).2 (mul_invOf_self 2)
    (StructAlg.equivFun.symm fun a =>
      coord n F a (1 : Matrix (Fin n) (Fin n) F)) ?_
  unfold embed
  simp only [StructAlg.equivFun_symm_apply]
  exact reconstruct n F 1 fun p q hqp => Matrix.one_apply_ne (fun h => by rw [h] at hqp; omega)

end Catalogue.JordanAlgebrasUpperTriangularMatrices
