import Catalogue.Properties.NilpotentLieAlgebrasLieAlgdb

/-! The Lie identities of the four families `L_{6,19}(ε)`, `L_{6,21}(ε)`, `L_{6,22}(ε)`, and
`L_{6,24}(ε)` of de Graaf's list, and with them the Lie and nilpotency properties of every table of
de Graaf's list of nilpotent Lie algebras of dimension at most six.

* For a family with the parameter, each structure constant over a commutative ring is
  `A + B ε` for integers `A` and `B` (`tensor_affine`), so the Jacobi sums are
  `J₀ + J₁ ε + J₂ ε²` for integer sums `J₀`, `J₁`, `J₂` (`jacobi_affine`), which vanish by
  evaluation (`lieAffine_19`, `lieAffine_21`, `lieAffine_22`, `lieAffine_24`).
* Every table of de Graaf's list, with or without the parameter, is then a Lie bracket over every
  field and for every value of the parameter (`isLie_deGraaf`), and the Lie algebra is nilpotent
  (`isNilpotentLie_deGraaf`). -/

namespace Catalogue.Properties.NilpotentLieParameterFamilies

open OpenTanuki Properties NilpotentLieAlgebrasLieAlgdb

/-- The Jacobi sum `∑ m, X(b, c, m) Y(a, m, d) + ∑ m, X(c, a, m) Y(b, m, d) +
∑ m, X(a, b, m) Y(c, m, d)` of two integer tensors. -/
def jacSum {n : ℕ} (X Y : Fin n → Fin n → Fin n → ℤ) (a b c d : Fin n) : ℤ :=
  ∑ m, X b c m * Y a m d + ∑ m, X c a m * Y b m d + ∑ m, X a b m * Y c m d

/-- If the structure constants are `A + B ε` for integer tensors `A` and `B`, then the Jacobi sums
are `J(A, A) + (J(A, B) + J(B, A)) ε + J(B, B) ε²`. -/
theorem jacobi_affine {n : ℕ} {R : Type*} [CommRing R] (A B : Fin n → Fin n → Fin n → ℤ) (ε : R)
    (a b c d : Fin n) :
    let T : Fin n → Fin n → Fin n → R := fun x y z => (A x y z : R) + (B x y z : R) * ε
    ∑ m, T b c m * T a m d + ∑ m, T c a m * T b m d + ∑ m, T a b m * T c m d =
      (jacSum A A a b c d : R) + ((jacSum A B a b c d + jacSum B A a b c d : ℤ) : R) * ε +
        (jacSum B B a b c d : R) * ε ^ 2 := by
  intro T
  have key : ∀ x y z u v w : Fin n, T x y z * T u v w =
      ((A x y z : R) * A u v w) + ((A x y z : R) * B u v w + (B x y z : R) * A u v w) * ε +
        ((B x y z : R) * B u v w) * ε ^ 2 := by
    intro x y z u v w; simp only [T]; ring
  simp only [key, jacSum, Int.cast_add, Int.cast_sum, Int.cast_mul, Finset.sum_add_distrib,
    add_mul, Finset.sum_mul]
  ring

/-- The integer structure constants `A := T(0)` and `B := T(1) - T(0)` of a table with the
parameter, so that the structure constants at `ε` are `A + B ε`. -/
def coeffA (i : ℕ) : Fin 6 → Fin 6 → Fin 6 → ℤ := tensor 6 (deGraaf 6 i (0 : ℤ))

/-- The coefficient of `ε` in the structure constants of a table with the parameter. -/
def coeffB (i : ℕ) : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  fun a b c => tensor 6 (deGraaf 6 i (1 : ℤ)) a b c - tensor 6 (deGraaf 6 i (0 : ℤ)) a b c

/-- The integer conditions under which the structure constants `A + B ε` satisfy the Jacobi
identity for every `ε`, together with the alternating conditions. -/
def LieAffine (i : ℕ) : Prop :=
  (∀ a c : Fin 6, coeffA i a a c = 0 ∧ coeffB i a a c = 0) ∧
    (∀ a b c : Fin 6, coeffA i a b c + coeffA i b a c = 0 ∧ coeffB i a b c + coeffB i b a c = 0) ∧
    ∀ a b c d : Fin 6, jacSum (coeffA i) (coeffA i) a b c d = 0 ∧
      jacSum (coeffA i) (coeffB i) a b c d + jacSum (coeffB i) (coeffA i) a b c d = 0 ∧
      jacSum (coeffB i) (coeffB i) a b c d = 0

instance (i : ℕ) : Decidable (LieAffine i) := by
  unfold LieAffine; infer_instance

/-- The integer conditions for `L_{6,19}(ε)`. -/
theorem lieAffine_19 : LieAffine 19 := by decide +kernel

/-- The integer conditions for `L_{6,21}(ε)`. -/
theorem lieAffine_21 : LieAffine 21 := by decide +kernel

/-- The integer conditions for `L_{6,22}(ε)`. -/
theorem lieAffine_22 : LieAffine 22 := by decide +kernel

/-- The integer conditions for `L_{6,24}(ε)`. -/
theorem lieAffine_24 : LieAffine 24 := by decide +kernel

/-- For a table with the parameter, the lookup at `ε` is affine in `ε`. -/
theorem lookup_affine {R : Type*} [CommRing R] {i : ℕ} (hi : HasParameter 6 i) (ε : R)
    (j k l : ℕ) :
    lookup (deGraaf 6 i ε) j k l = ((lookup (deGraaf 6 i (0 : ℤ)) j k l : ℤ) : R) +
      ((lookup (deGraaf 6 i (1 : ℤ)) j k l - lookup (deGraaf 6 i (0 : ℤ)) j k l : ℤ) : R) * ε := by
  obtain ⟨-, rfl | rfl | rfl | rfl⟩ := hi
  · rw [show deGraaf 6 19 ε = [(1, 2, 4, 1), (1, 3, 5, 1), (2, 4, 6, 1), (3, 5, 6, ε)] from rfl,
      show deGraaf 6 19 (0 : ℤ) = [(1, 2, 4, 1), (1, 3, 5, 1), (2, 4, 6, 1), (3, 5, 6, 0)] from rfl,
      show deGraaf 6 19 (1 : ℤ) = [(1, 2, 4, 1), (1, 3, 5, 1), (2, 4, 6, 1), (3, 5, 6, 1)] from rfl]
    simp only [lookup, List.filter_cons, List.filter_nil]
    split_ifs <;> simp <;> ring
  · rw [show deGraaf 6 21 ε = [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1), (1, 4, 6, 1), (2, 5, 6, ε)] from rfl,
      show deGraaf 6 21 (0 : ℤ) = [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1), (1, 4, 6, 1), (2, 5, 6, 0)] from rfl,
      show deGraaf 6 21 (1 : ℤ) = [(1, 2, 3, 1), (1, 3, 4, 1), (2, 3, 5, 1), (1, 4, 6, 1), (2, 5, 6, 1)] from rfl]
    simp only [lookup, List.filter_cons, List.filter_nil]
    split_ifs <;> simp <;> ring
  · rw [show deGraaf 6 22 ε = [(1, 2, 5, 1), (1, 3, 6, 1), (2, 4, 6, ε), (3, 4, 5, 1)] from rfl,
      show deGraaf 6 22 (0 : ℤ) = [(1, 2, 5, 1), (1, 3, 6, 1), (2, 4, 6, 0), (3, 4, 5, 1)] from rfl,
      show deGraaf 6 22 (1 : ℤ) = [(1, 2, 5, 1), (1, 3, 6, 1), (2, 4, 6, 1), (3, 4, 5, 1)] from rfl]
    simp only [lookup, List.filter_cons, List.filter_nil]
    split_ifs <;> simp <;> ring
  · rw [show deGraaf 6 24 ε = [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, ε), (2, 3, 6, 1), (2, 4, 5, 1)] from rfl,
      show deGraaf 6 24 (0 : ℤ) = [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, 0), (2, 3, 6, 1), (2, 4, 5, 1)] from rfl,
      show deGraaf 6 24 (1 : ℤ) = [(1, 2, 3, 1), (1, 3, 5, 1), (1, 4, 6, 1), (2, 3, 6, 1), (2, 4, 5, 1)] from rfl]
    simp only [lookup, List.filter_cons, List.filter_nil]
    split_ifs <;> simp <;> ring

/-- For a table with the parameter, the structure constants at `ε` are `A + B ε`. -/
theorem tensor_affine {R : Type*} [CommRing R] {i : ℕ} (hi : HasParameter 6 i) (ε : R)
    (a b c : Fin 6) :
    tensor 6 (deGraaf 6 i ε) a b c = (coeffA i a b c : R) + (coeffB i a b c : R) * ε := by
  simp only [tensor, coeffA, coeffB]
  rw [lookup_affine hi ε, lookup_affine hi ε]
  push_cast
  ring

/-- For each of the four families with the parameter, every field `F`, and every `ε ∈ F`, the
bracket of `L_{6,i}(ε)` is a Lie bracket. -/
theorem isLie_param {i : ℕ} (hi : HasParameter 6 i) (F : Type*) [Field F] (ε : F) :
    IsLie (NilpotentLieAlgebrasLieAlgdb 6 F (deGraaf 6 i ε)) := by
  have hL : LieAffine i := by
    obtain ⟨-, rfl | rfl | rfl | rfl⟩ := hi
    exacts [lieAffine_19, lieAffine_21, lieAffine_22, lieAffine_24]
  obtain ⟨hd, ha, hj⟩ := hL
  refine StructAlg.isLie_of_tensor (fun a c => ?_) (fun a b c => ?_) (fun a b c d => ?_)
  · rw [tensor_affine hi, (hd a c).1, (hd a c).2]; simp
  · rw [tensor_affine hi, tensor_affine hi]
    have h1 : ((coeffA i a b c + coeffA i b a c : ℤ) : F) = 0 := by rw [(ha a b c).1]; simp
    have h2 : ((coeffB i a b c + coeffB i b a c : ℤ) : F) = 0 := by rw [(ha a b c).2]; simp
    push_cast at h1 h2
    linear_combination h1 + ε * h2
  · simp only [tensor_affine hi]
    rw [jacobi_affine (coeffA i) (coeffB i) ε a b c d, (hj a b c d).1, (hj a b c d).2.1,
      (hj a b c d).2.2]
    simp

/-- For every label `(n, i)` of de Graaf's list, with or without a parameter, every field `F`, and
every `ε ∈ F`, the bracket of `L_{n,i}(F)` is a Lie bracket. -/
theorem isLie_deGraaf (n i : ℕ) (F : Type*) [Field F] (ε : F) :
    IsLie (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) := by
  by_cases h : HasParameter n i
  · have h' := h
    obtain ⟨rfl, -⟩ := h'
    exact isLie_param h F ε
  · exact NilpotentLieAlgebrasLieAlgdb.isLie n i h F ε

/-- The Lie ring structure on `L_{n,i}(F)` for every label of de Graaf's list. -/
abbrev lieRingOf (n i : ℕ) (F : Type*) [Field F] (ε : F) :
    LieRing (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) :=
  StructAlg.lieRing (isLie_deGraaf n i F ε).1 (isLie_deGraaf n i F ε).leibniz

/-- For every label `(n, i)` of de Graaf's list, with or without a parameter, every field `F`, and
every `ε ∈ F`, `L_{n,i}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie_deGraaf (n i : ℕ) (F : Type*) [Field F] (ε : F) :
    @IsNilpotentLie (NilpotentLieAlgebrasLieAlgdb n F (deGraaf n i ε)) (lieRingOf n i F ε) :=
  let _ := lieRingOf n i F ε
  (NilpotentLieAlgebrasLieAlgdb.isNilpotentAlgebra n i F ε).isNilpotentLie fun _ _ => rfl

end Catalogue.Properties.NilpotentLieParameterFamilies
