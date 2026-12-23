import Catalogue.Support.HopfQuiverLocal

/-! The radical-square-zero path algebras and their maps: O000265 (Radical-square-zero path
algebras), M000515 (Multiplication of the radical-square-zero path algebras), M000816
(Radical-square-zero path algebra squaring), and M000817 (Radical-square-zero path algebra
commutator).

A finite quiver `Q` with `v` vertices and `a` arrows is given by the source and target maps
`s t : Fin a → Fin v`, the arrows numbered `0, …, a - 1`. The algebra `FQ/J²` has the basis of the
trivial paths `e_0, …, e_{v-1}` followed by the arrows in the order of their numbers, so the
trivial path `e_i` has the index `i` and the arrow `α` the index `v + α` (through
`finSumFinEquiv`). Paths are read from left to right, and the nonzero products of basis elements
are `e_i e_i = e_i`, `e_{s(α)} α = α`, and `α e_{t(α)} = α`. The product is associative with
identity the sum of the trivial paths, so `FQ/J²` is an associative unital `F`-algebra. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace RadicalSquareZeroPathAlgebras

/-- The relation `IsProduct s t p q r` that the product of the basis paths `p` and `q` is the
basis path `r`, for trivial paths `inl i` and arrows `inr α`: `e_i e_i = e_i`, `e_{s(α)} α = α`,
and `α e_{t(α)} = α`. -/
def IsProduct {v a : ℕ} (s t : Fin a → Fin v) : Fin v ⊕ Fin a → Fin v ⊕ Fin a → Fin v ⊕ Fin a → Prop
  | .inl i, .inl j, r => i = j ∧ r = .inl i
  | .inl i, .inr β, r => s β = i ∧ r = .inr β
  | .inr α, .inl j, r => t α = j ∧ r = .inr α
  | .inr _, .inr _, _ => False

/-- Whether a basis path is the product of two others is decidable. -/
instance IsProduct.decidable {v a : ℕ} (s t : Fin a → Fin v) (p q r : Fin v ⊕ Fin a) :
    Decidable (IsProduct s t p q r) := by
  cases p <;> cases q <;> unfold IsProduct <;> infer_instance

/-- The structure constants of `FQ/J²` in the basis of trivial paths followed by arrows: the
product of two basis paths is `1` times their product when `IsProduct` holds, and `0`
otherwise. -/
def tensor (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    Tensor (v + a) (v + a) (v + a) F :=
  numbered finSumFinEquiv.symm (relTensor (IsProduct s t) fun _ _ => 1)

end RadicalSquareZeroPathAlgebras

/-- The radical-square-zero path algebra `FQ/J²` of the quiver `Q` with `v` vertices, `a` arrows,
and source and target maps `s` and `t`, over a field `F`: the quotient of the path algebra by the
square of the ideal of paths of positive length, with the basis of trivial paths and arrows, in
which `e_i e_i = e_i`, `e_{s(α)} α = α`, `α e_{t(α)} = α`, and every other product of basis
elements is zero. -/
abbrev RadicalSquareZeroPathAlgebras (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    Type _ :=
  StructAlg F (RadicalSquareZeroPathAlgebras.tensor v a s t F)

/-- The basis of `FQ/J²`: the trivial path `e_i` has the index `i`, and the arrow `α` the index
`v + α`. -/
noncomputable def RadicalSquareZeroPathAlgebras.basis (v a : ℕ) (s t : Fin a → Fin v) (F : Type*)
    [Field F] : Basis (Fin (v + a)) F (RadicalSquareZeroPathAlgebras v a s t F) :=
  StructAlg.basis

namespace RadicalSquareZeroPathAlgebras

variable {v a : ℕ} {s t : Fin a → Fin v} {F : Type*} [Field F]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor v a s t F) := by
  refine numbered_assoc _ (relTensor_assoc _ _ (fun p q r r' h h' => ?_) (fun p q r l => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  · rcases p with i | α <;> rcases q with j | β <;> simp only [IsProduct] at h h' <;>
      rw [h.2, h'.2]
  · rcases p with i | α <;> rcases q with j | β <;> rcases r with k | γ <;>
      simp only [IsProduct, and_false, exists_false,
        false_and, Sum.inl.injEq, reduceCtorEq, iff_self, Sum.exists, or_false,
        false_or] <;> grind

/-- The coordinates of the identity, the sum of the trivial paths. -/
def one (v a : ℕ) (F : Type*) [Field F] : Fin (v + a) → F :=
  fun x => if (x : ℕ) < v then 1 else 0

private theorem one_eq : (one v a F : Fin (v + a) → F) =
    (fun p : Fin v ⊕ Fin a => p.elim (fun _ => (1 : F)) fun _ => 0) ∘ finSumFinEquiv.symm := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun α => ?_) x <;> simp [one]

/-- The sum of the trivial paths is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor v a s t F) (one v a F) := by
  rw [one_eq]
  refine numbered_isLeftUnit _ (fun q r => ?_)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, one_mul]
  rcases q with j | β
  · rw [sum_eq_single j (fun i _ hi => by simp [relTensor, IsProduct, hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single (s β) (fun i _ hi => by simp [relTensor, IsProduct, Ne.symm hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]

/-- The sum of the trivial paths is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor v a s t F) (one v a F) := by
  rw [one_eq]
  refine numbered_isRightUnit _ (fun p r => ?_)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, one_mul]
  rcases p with i | α
  · rw [sum_eq_single i (fun j _ hj => by simp [relTensor, IsProduct, Ne.symm hj]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single (t α) (fun j _ hj => by simp [relTensor, IsProduct, Ne.symm hj]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]

end RadicalSquareZeroPathAlgebras

/-- `FQ/J²` is an associative ring whose identity is the sum of the trivial paths. -/
noncomputable instance RadicalSquareZeroPathAlgebras.instRing (v a : ℕ) (s t : Fin a → Fin v)
    (F : Type*) [Field F] : Ring (RadicalSquareZeroPathAlgebras v a s t F) :=
  StructAlg.ring (show StructAlg _ _ from RadicalSquareZeroPathAlgebras.one v a F)
    (StructAlg.mul_of_isLeftUnit RadicalSquareZeroPathAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit RadicalSquareZeroPathAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc RadicalSquareZeroPathAlgebras.tensor_assoc)

/-- `FQ/J²` is an associative unital `F`-algebra. -/
noncomputable instance RadicalSquareZeroPathAlgebras.instAlgebra (v a : ℕ) (s t : Fin a → Fin v)
    (F : Type*) [Field F] : Algebra F (RadicalSquareZeroPathAlgebras v a s t F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The multiplication `(x, y) ↦ xy` of `FQ/J²`. -/
noncomputable def radicalSquareZeroPathMultiplication (v a : ℕ) (s t : Fin a → Fin v) (F : Type*)
    [Field F] : RadicalSquareZeroPathAlgebras v a s t F →ₗ[F] RadicalSquareZeroPathAlgebras v a s t F →ₗ[F]
      RadicalSquareZeroPathAlgebras v a s t F :=
  LinearMap.mul F (RadicalSquareZeroPathAlgebras v a s t F)

/-- Squaring `x ↦ xx` in `FQ/J²`: the coordinates of the square in the basis of trivial paths and
arrows, as polynomials in the coordinates of `x`. -/
noncomputable def radicalSquareZeroPathSquaring (v a : ℕ) (s t : Fin a → Fin v) (F : Type*)
    [Field F] : Fin (v + a) → MvPolynomial (Fin (v + a)) F :=
  diagonalPolynomial (RadicalSquareZeroPathAlgebras.basis v a s t F)
    (RadicalSquareZeroPathAlgebras.basis v a s t F)
    (LinearMap.mul F (RadicalSquareZeroPathAlgebras v a s t F))

/-- The commutator `(x, y) ↦ xy - yx` of `FQ/J²`. -/
noncomputable def radicalSquareZeroPathCommutator (v a : ℕ) (s t : Fin a → Fin v) (F : Type*)
    [Field F] : RadicalSquareZeroPathAlgebras v a s t F →ₗ[F] RadicalSquareZeroPathAlgebras v a s t F →ₗ[F]
      RadicalSquareZeroPathAlgebras v a s t F :=
  LinearMap.mul F (RadicalSquareZeroPathAlgebras v a s t F) -
    (LinearMap.mul F (RadicalSquareZeroPathAlgebras v a s t F)).flip

end Catalogue
