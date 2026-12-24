import Catalogue.FreeNilpotentLieAlgebras
import Catalogue.Properties.Support.Lie

/-! Properties of the free nilpotent Lie algebras `𝔣_{r,c}(F)` that the record O000207 asserts.

* Every term that the Hall-basis bracket `bracket` produces from Hall elements `a` and `b` has
  degree `deg a + deg b` (`deg_of_mem_bracket`), so a structure constant `T_ijk` vanishes unless the
  degree of the `k`-th Hall element is the sum of the degrees of the `i`-th and `j`-th
  (`deg_of_tensor_ne_zero`). Every Hall element has degree between `1` and `c`, so with the
  degrees as weights every product of `c + 1` elements of `𝔣_{r,c}(F)` vanishes: the product is
  nilpotent for all `r` and `c` (`isNilpotentAlgebra`).
* The Jacobi identity is not proved for all `r` and `c`. For `c = 1` the bracket vanishes
  (`isLie_class_one`), and for `(r, c)` among `(2, 2)`, `(2, 3)`, `(2, 4)`, and `(3, 2)` the
  structure constants are integers, alternating, and satisfy the Jacobi equations, checked over `ℤ`
  by evaluation (`tensor_lie_two_two`, …), so that the bracket is a Lie bracket (`isLie_two_two`,
  …). In these cases `𝔣_{r,c}(F)` is a Lie algebra and, by the nilpotency of the product, a
  nilpotent one (`isNilpotentLie_class_one`, `isNilpotentLie_two_two`, …). -/

namespace Catalogue

open OpenTanuki Properties

namespace FreeNilpotentLieAlgebras

/-- Every bracket expression has degree at least `1`. -/
theorem Tree.deg_pos : ∀ t : Tree, 1 ≤ t.deg
  | .leaf _ => le_rfl
  | .node a b => by
    have := Tree.deg_pos a
    simp only [Tree.deg]
    omega

/-- Every term of the bracket of two Hall elements `a` and `b` has degree `deg a + deg b`. -/
theorem deg_of_mem_bracket (H : List Tree) (c : ℕ) :
    ∀ (f : ℕ) (a b : Tree), ∀ t ∈ bracket H c f a b, t.1.deg = a.deg + b.deg := by
  intro f
  induction f with
  | zero => intro a b t ht; simp [bracket] at ht
  | succ f ih =>
    intro a b t ht
    unfold bracket at ht
    split_ifs at ht with h1 h2
    · simp at ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [ih b a s hs, add_comm]
    · split at ht
      · simp only [List.mem_singleton] at ht
        rw [ht]
        rfl
      · rename_i u v
        split_ifs at ht with h3
        · simp only [List.mem_singleton] at ht
          rw [ht]
          rfl
        · rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
            rw [ih _ _ q hq, ih a u s hs]
            simp only [Tree.deg]
            ring
          · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
            rw [ih _ _ q hq, ih a v s hs]
            simp only [Tree.deg]
            ring

/-- The entry of a list of Hall elements at an index below its length. -/
private theorem getD_eq (H : List Tree) {k : ℕ} (hk : k < H.length) :
    H.getD k (.leaf 0) = H[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- A structure constant `T_ijk` vanishes unless the degree of the `k`-th Hall element is the sum
of the degrees of the `i`-th and `j`-th. -/
theorem deg_of_tensor_ne_zero (r c : ℕ) {R : Type*} [CommRing R]
    (i j k : Fin (hallList r c).length) (h : tensor r c R i j k ≠ 0) :
    ((hallList r c)[(k : ℕ)]).deg =
      ((hallList r c)[(i : ℕ)]).deg + ((hallList r c)[(j : ℕ)]).deg := by
  by_contra hne
  apply h
  simp only [tensor]
  rw [List.filter_eq_nil_iff.mpr]
  · simp
  intro t ht
  simp only [decide_eq_true_eq]
  intro heq
  apply hne
  rw [← getD_eq _ k.2, ← heq, deg_of_mem_bracket _ _ _ _ _ t ht, getD_eq _ i.2, getD_eq _ j.2]

/-- Every Hall element of `𝔣_{r,c}` has degree at most `c`. -/
private theorem deg_le (r c : ℕ) (k : Fin (hallList r c).length) :
    ((hallList r c)[(k : ℕ)]).deg ≤ c := by
  have hmem := List.getElem_mem k.2
  unfold hallList at hmem
  rw [List.mem_filter] at hmem
  exact of_decide_eq_true hmem.2

/-- For all `r` and `c`, the product of `𝔣_{r,c}(F)` is nilpotent: every product of `c + 1`
elements vanishes, since the product adds the degrees of Hall elements. -/
theorem isNilpotentAlgebra (r c : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (FreeNilpotentLieAlgebras r c F) :=
  StructAlg.isNilpotentAlgebra_of_weight (fun k => ((hallList r c)[(k : ℕ)]).deg)
    (fun k => Tree.deg_pos _) (fun i j k h => (deg_of_tensor_ne_zero r c i j k h).symm.le) c
    (deg_le r c)

/-- The structure constants over a commutative ring are the images of the integer ones. -/
theorem tensor_cast (r c : ℕ) (R : Type*) [CommRing R] (i j k : Fin (hallList r c).length) :
    tensor r c R i j k = ((tensor r c ℤ i j k : ℤ) : R) := by
  simp only [tensor, Int.cast_list_sum, List.map_map]
  rfl

/-- Over `ℤ`, the structure constants of `𝔣_{2,2}` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_two_two :
    (∀ i k, tensor 2 2 ℤ i i k = 0) ∧ (∀ i j k, tensor 2 2 ℤ i j k + tensor 2 2 ℤ j i k = 0) ∧
      ∀ i j k l, ∑ m, tensor 2 2 ℤ j k m * tensor 2 2 ℤ i m l +
        ∑ m, tensor 2 2 ℤ k i m * tensor 2 2 ℤ j m l +
          ∑ m, tensor 2 2 ℤ i j m * tensor 2 2 ℤ k m l = 0 := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `𝔣_{2,3}` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_two_three :
    (∀ i k, tensor 2 3 ℤ i i k = 0) ∧ (∀ i j k, tensor 2 3 ℤ i j k + tensor 2 3 ℤ j i k = 0) ∧
      ∀ i j k l, ∑ m, tensor 2 3 ℤ j k m * tensor 2 3 ℤ i m l +
        ∑ m, tensor 2 3 ℤ k i m * tensor 2 3 ℤ j m l +
          ∑ m, tensor 2 3 ℤ i j m * tensor 2 3 ℤ k m l = 0 := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `𝔣_{2,4}` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_two_four :
    (∀ i k, tensor 2 4 ℤ i i k = 0) ∧ (∀ i j k, tensor 2 4 ℤ i j k + tensor 2 4 ℤ j i k = 0) ∧
      ∀ i j k l, ∑ m, tensor 2 4 ℤ j k m * tensor 2 4 ℤ i m l +
        ∑ m, tensor 2 4 ℤ k i m * tensor 2 4 ℤ j m l +
          ∑ m, tensor 2 4 ℤ i j m * tensor 2 4 ℤ k m l = 0 := by
  decide +kernel

/-- Over `ℤ`, the structure constants of `𝔣_{3,2}` are alternating and satisfy the Jacobi
equations. -/
theorem tensor_lie_three_two :
    (∀ i k, tensor 3 2 ℤ i i k = 0) ∧ (∀ i j k, tensor 3 2 ℤ i j k + tensor 3 2 ℤ j i k = 0) ∧
      ∀ i j k l, ∑ m, tensor 3 2 ℤ j k m * tensor 3 2 ℤ i m l +
        ∑ m, tensor 3 2 ℤ k i m * tensor 3 2 ℤ j m l +
          ∑ m, tensor 3 2 ℤ i j m * tensor 3 2 ℤ k m l = 0 := by
  decide +kernel

/-- Over every commutative ring, the integer structure constants that are alternating and satisfy
the Jacobi equations make the bracket of `𝔣_{r,c}(F)` a Lie bracket. -/
theorem isLie_of_int (r c : ℕ) (F : Type*) [Field F]
    (h : (∀ i k, tensor r c ℤ i i k = 0) ∧ (∀ i j k, tensor r c ℤ i j k + tensor r c ℤ j i k = 0) ∧
      ∀ i j k l, ∑ m, tensor r c ℤ j k m * tensor r c ℤ i m l +
        ∑ m, tensor r c ℤ k i m * tensor r c ℤ j m l +
          ∑ m, tensor r c ℤ i j m * tensor r c ℤ k m l = 0) :
    IsLie (FreeNilpotentLieAlgebras r c F) :=
  StructAlg.isLie_of_tensor (fun i k => by rw [tensor_cast r c F, h.1, Int.cast_zero])
    (fun i j k => by
      simp only [tensor_cast r c F]
      rw [← Int.cast_add, h.2.1, Int.cast_zero])
    (fun i j k l => by
      simp only [tensor_cast r c F, ← Int.cast_mul, ← Int.cast_sum, ← Int.cast_add]
      rw [h.2.2, Int.cast_zero])

/-- For `c = 1` and every `r`, the bracket of `𝔣_{r,1}(F)` vanishes: every bracket of two Hall
elements has degree `2 > 1`. -/
theorem mul_eq_zero_class_one (r : ℕ) (F : Type*) [Field F]
    (x y : FreeNilpotentLieAlgebras r 1 F) : x * y = 0 := by
  have hT : ∀ i j k, tensor r 1 F i j k = 0 := by
    intro i j k
    simp only [tensor]
    obtain ⟨f, hf⟩ : ∃ f, ((hallList r 1).length + 1) ^ 2 = f + 1 :=
      ⟨((hallList r 1).length + 1) ^ 2 - 1, by
        have : 0 < ((hallList r 1).length + 1) ^ 2 := by positivity
        omega⟩
    rw [hf]
    unfold bracket
    have h1 := Tree.deg_pos ((hallList r 1).getD i (.leaf 0))
    have h2 := Tree.deg_pos ((hallList r 1).getD j (.leaf 0))
    rw [ite_eq_left (Or.inl (by omega))]
    simp
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, StructAlg.zero_apply]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hT, zero_mul, zero_mul]

/-- For `c = 1` and every `r`, the bracket of `𝔣_{r,1}(F)` is a Lie bracket, since it vanishes. -/
theorem isLie_class_one (r : ℕ) (F : Type*) [Field F] : IsLie (FreeNilpotentLieAlgebras r 1 F) :=
  ⟨fun x => mul_eq_zero_class_one r F x x, fun x y z => by
    simp only [mul_eq_zero_class_one, add_zero]⟩

/-- `𝔣_{r,1}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing_class_one (r : ℕ) (F : Type*) [Field F] :
    LieRing (FreeNilpotentLieAlgebras r 1 F) :=
  StructAlg.lieRing (isLie_class_one r F).1 (isLie_class_one r F).leibniz

/-- `𝔣_{r,1}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra_class_one (r : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (FreeNilpotentLieAlgebras r 1 F) :=
  StructAlg.lieAlgebra (isLie_class_one r F).1 (isLie_class_one r F).leibniz

/-- For every `r`, `𝔣_{r,1}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_class_one (r : ℕ) (F : Type*) [Field F] :
    IsNilpotentLie (FreeNilpotentLieAlgebras r 1 F) :=
  (isNilpotentAlgebra r 1 F).isNilpotentLie fun _ _ => rfl

/-- The bracket of `𝔣_{2,2}(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie_two_two (F : Type*) [Field F] : IsLie (FreeNilpotentLieAlgebras 2 2 F) :=
  isLie_of_int 2 2 F tensor_lie_two_two

/-- `𝔣_{2,2}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing_two_two (F : Type*) [Field F] : LieRing (FreeNilpotentLieAlgebras 2 2 F) :=
  StructAlg.lieRing (isLie_two_two F).1 (isLie_two_two F).leibniz

/-- `𝔣_{2,2}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra_two_two (F : Type*) [Field F] :
    LieAlgebra F (FreeNilpotentLieAlgebras 2 2 F) :=
  StructAlg.lieAlgebra (isLie_two_two F).1 (isLie_two_two F).leibniz

/-- `𝔣_{2,2}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_two_two (F : Type*) [Field F] :
    IsNilpotentLie (FreeNilpotentLieAlgebras 2 2 F) :=
  (isNilpotentAlgebra 2 2 F).isNilpotentLie fun _ _ => rfl

/-- The bracket of `𝔣_{2,3}(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie_two_three (F : Type*) [Field F] : IsLie (FreeNilpotentLieAlgebras 2 3 F) :=
  isLie_of_int 2 3 F tensor_lie_two_three

/-- `𝔣_{2,3}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing_two_three (F : Type*) [Field F] : LieRing (FreeNilpotentLieAlgebras 2 3 F) :=
  StructAlg.lieRing (isLie_two_three F).1 (isLie_two_three F).leibniz

/-- `𝔣_{2,3}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra_two_three (F : Type*) [Field F] :
    LieAlgebra F (FreeNilpotentLieAlgebras 2 3 F) :=
  StructAlg.lieAlgebra (isLie_two_three F).1 (isLie_two_three F).leibniz

/-- `𝔣_{2,3}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_two_three (F : Type*) [Field F] :
    IsNilpotentLie (FreeNilpotentLieAlgebras 2 3 F) :=
  (isNilpotentAlgebra 2 3 F).isNilpotentLie fun _ _ => rfl

/-- The bracket of `𝔣_{2,4}(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie_two_four (F : Type*) [Field F] : IsLie (FreeNilpotentLieAlgebras 2 4 F) :=
  isLie_of_int 2 4 F tensor_lie_two_four

/-- `𝔣_{2,4}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing_two_four (F : Type*) [Field F] : LieRing (FreeNilpotentLieAlgebras 2 4 F) :=
  StructAlg.lieRing (isLie_two_four F).1 (isLie_two_four F).leibniz

/-- `𝔣_{2,4}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra_two_four (F : Type*) [Field F] :
    LieAlgebra F (FreeNilpotentLieAlgebras 2 4 F) :=
  StructAlg.lieAlgebra (isLie_two_four F).1 (isLie_two_four F).leibniz

/-- `𝔣_{2,4}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_two_four (F : Type*) [Field F] :
    IsNilpotentLie (FreeNilpotentLieAlgebras 2 4 F) :=
  (isNilpotentAlgebra 2 4 F).isNilpotentLie fun _ _ => rfl

/-- The bracket of `𝔣_{3,2}(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie_three_two (F : Type*) [Field F] : IsLie (FreeNilpotentLieAlgebras 3 2 F) :=
  isLie_of_int 3 2 F tensor_lie_three_two

/-- `𝔣_{3,2}(F)` is a Lie ring whose bracket is its product. -/
instance instLieRing_three_two (F : Type*) [Field F] : LieRing (FreeNilpotentLieAlgebras 3 2 F) :=
  StructAlg.lieRing (isLie_three_two F).1 (isLie_three_two F).leibniz

/-- `𝔣_{3,2}(F)` is a Lie algebra over `F`. -/
instance instLieAlgebra_three_two (F : Type*) [Field F] :
    LieAlgebra F (FreeNilpotentLieAlgebras 3 2 F) :=
  StructAlg.lieAlgebra (isLie_three_two F).1 (isLie_three_two F).leibniz

/-- `𝔣_{3,2}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_three_two (F : Type*) [Field F] :
    IsNilpotentLie (FreeNilpotentLieAlgebras 3 2 F) :=
  (isNilpotentAlgebra 3 2 F).isNilpotentLie fun _ _ => rfl

end FreeNilpotentLieAlgebras

end Catalogue
