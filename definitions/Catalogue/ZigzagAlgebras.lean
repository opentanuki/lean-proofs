import Catalogue.Support.HopfQuiverLocal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The zigzag algebras of graphs and their maps: O000269 (Zigzag algebras of graphs), M000519
(Multiplication of the zigzag algebras), M000824 (Zigzag algebra squaring), and M000825 (Zigzag
algebra commutator).

A graph `Γ` is a simple graph on the vertices `0, …, v - 1` with `e` edges. The algebra `A(Γ)` has
the basis of the `v` trivial paths `e_a`, the `2e` arrows `(a|b)` for adjacent `a` and `b`, and the
`v` returning paths `X_a := (a|b|a)`, in this order. As in the record, the
arrows are ordered lexicographically by `(a, b)`, the arrow `(a|b)` standing at the position of `v a + b`
among the indices `v a' + b'` of the arrows (`ZigzagAlgebras.arrow`). The nonzero products of basis
elements are `e_a e_a = e_a`, `e_a (a|b) = (a|b) = (a|b) e_b`, `e_a X_a = X_a = X_a e_a`, and
`(a|b)(b|a) = X_a`; paths of length three vanish, and `(a|b)(b|c) = 0` for `a ≠ c`. The product is
associative with identity the sum of the trivial paths, so `A(Γ)` is an associative unital
`F`-algebra. The record takes `Γ` connected with at least three vertices, and for such graphs these
are the products of Huerfano and Khovanov's quotient. The definitions are given for every simple
graph, but for other graphs the algebra need not be that quotient: for an isolated vertex `a` the
element `X_a` is a basis element rather than a path, and a component with a single edge makes the
quotient infinite dimensional. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace ZigzagAlgebras

/-- The indices `v a + b` of the arrows `(a|b)`, for adjacent `a` and `b`. -/
def arrowIndices {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] : Finset (Fin (v * v)) :=
  univ.filter fun k => Γ.Adj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- There are `2e` arrows, two for each edge. -/
theorem card_arrowIndices {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] :
    (arrowIndices Γ).card = 2 * #Γ.edgeFinset := by
  rw [← Γ.dart_card_eq_twice_card_edges, arrowIndices, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun k => ⟨finProdFinEquiv.symm k.1, k.2⟩
      invFun := fun d => ⟨finProdFinEquiv d.toProd, by
        simp only [Equiv.symm_apply_apply]
        exact d.adj⟩
      left_inv := fun k => Subtype.ext (finProdFinEquiv.apply_symm_apply _)
      right_inv := fun d => SimpleGraph.Dart.ext _ _ (by simp) }

/-- The indices `v a + b` of the arrows `(a|b)` in increasing order, that is, the arrows in the
lexicographic order of `(a, b)`. -/
def arrowList {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] : List (Fin (v * v)) :=
  (List.finRange (v * v)).filter fun k => Γ.Adj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- The list of arrows has length `2e`. -/
theorem length_arrowList {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] :
    (arrowList Γ).length = 2 * #Γ.edgeFinset := by
  rw [← card_arrowIndices, arrowIndices, Fin.univ_def]
  rfl

/-- The arrow with number `k`, as the pair `(a, b)` of its source and target: the arrows ordered
lexicographically by `(a, b)`. -/
def arrow {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (k : Fin (2 * #Γ.edgeFinset)) :
    Fin v × Fin v :=
  finProdFinEquiv.symm ((arrowList Γ).get (k.cast (length_arrowList Γ).symm))

/-- The arrow with number `k` joins adjacent vertices. -/
theorem arrow_adj {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (k : Fin (2 * #Γ.edgeFinset)) :
    Γ.Adj (arrow Γ k).1 (arrow Γ k).2 := by
  have h := List.get_mem (arrowList Γ) (k.cast (length_arrowList Γ).symm)
  simp only [arrowList, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- Distinct numbers give distinct arrows. -/
theorem arrow_injective {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] :
    Function.Injective (arrow Γ) := fun k k' h => by
  have hnd : (arrowList Γ).Nodup := (List.nodup_finRange _).filter _
  have := hnd.get_inj_iff.1 (finProdFinEquiv.symm.injective h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- The basis elements: trivial paths `inl a`, arrows `inr (inl k)`, and returning paths
`inr (inr a)`. -/
abbrev Index (v e : ℕ) : Type := Fin v ⊕ Fin e ⊕ Fin v

/-- The relation `IsProduct Γ p q r` that the product of the basis elements `p` and `q` is the
basis element `r`: `e_a e_a = e_a`, `e_a (a|b) = (a|b) = (a|b) e_b`, `e_a X_a = X_a = X_a e_a`, and
`(a|b)(b|a) = X_a`. -/
def IsProduct {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] : Index v (2 * #Γ.edgeFinset) → Index v (2 * #Γ.edgeFinset) →
    Index v (2 * #Γ.edgeFinset) → Prop
  | .inl a, .inl b, r => a = b ∧ r = .inl a
  | .inl a, .inr (.inl k), r => (arrow Γ k).1 = a ∧ r = .inr (.inl k)
  | .inr (.inl k), .inl b, r => (arrow Γ k).2 = b ∧ r = .inr (.inl k)
  | .inl a, .inr (.inr b), r => a = b ∧ r = .inr (.inr b)
  | .inr (.inr a), .inl b, r => a = b ∧ r = .inr (.inr a)
  | .inr (.inl k), .inr (.inl k'), r =>
    (arrow Γ k).2 = (arrow Γ k').1 ∧ (arrow Γ k).1 = (arrow Γ k').2 ∧ r = .inr (.inr (arrow Γ k).1)
  | .inr (.inl _), .inr (.inr _), _ => False
  | .inr (.inr _), .inr _, _ => False

/-- Whether a basis element is the product of two others is decidable. -/
instance IsProduct.decidable {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (p q r : Index v (2 * #Γ.edgeFinset)) :
    Decidable (IsProduct Γ p q r) := by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> unfold IsProduct <;> infer_instance

/-- The numbering of the basis: `e_a` has the index `a`, the arrow with number `k` the index
`v + k`, and `X_a` the index `v + 2e + a`. -/
def indexEquiv (v e : ℕ) : Fin (2 * v + 2 * e) ≃ Index v (2 * e) :=
  (finCongr (by ring)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    finSumFinEquiv.symm))

/-- The structure constants of `A(Γ)` in the basis of trivial paths, arrows, and returning paths:
the product of two basis elements is `1` times their product when `IsProduct` holds, and `0`
otherwise. -/
def tensor {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    Tensor (2 * v + 2 * #Γ.edgeFinset) (2 * v + 2 * #Γ.edgeFinset) (2 * v + 2 * #Γ.edgeFinset) F :=
  numbered (indexEquiv v #Γ.edgeFinset) (relTensor (IsProduct Γ) fun _ _ => 1)

end ZigzagAlgebras

/-- The algebra with the basis of trivial paths, arrows, and returning paths `X_a` of a simple graph
`Γ` on `v` vertices over a field `F`, with the products of the module docstring. For a connected
`Γ` with at least three vertices, the record's condition, it is the zigzag algebra `A(Γ)`, the path
algebra of the doubled quiver of `Γ` modulo the paths `(a|b|c)` with `a ≠ c` and the differences
`(a|b|a) - (a|c|a)`. -/
abbrev ZigzagAlgebras {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    Type _ :=
  StructAlg F (ZigzagAlgebras.tensor Γ F)

/-- The basis of `A(Γ)`: `e_a` has the index `a`, the arrow with number `k`
(`ZigzagAlgebras.arrow`) the index `v + k`, and `X_a` the index `v + 2e + a`. -/
noncomputable def ZigzagAlgebras.basis {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (F : Type*) [Field F] : Basis (Fin (2 * v + 2 * #Γ.edgeFinset)) F (ZigzagAlgebras Γ F) :=
  StructAlg.basis

namespace ZigzagAlgebras

variable {v : ℕ} {Γ : SimpleGraph (Fin v)} [DecidableRel Γ.Adj] {F : Type*} [Field F]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor Γ F) := by
  refine numbered_assoc _ (relTensor_assoc _ _ (fun p q r r' h h' => ?_) (fun p q r l => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  · rcases p with a | k | a <;> rcases q with b | k' | b <;> simp only [IsProduct] at h h' <;>
      first | rw [h.2, h'.2] | rw [h.2.2, h'.2.2]
  · rcases p with a | k | a <;> rcases q with b | k' | b <;> rcases r with c | k'' | c <;>
      simp only [IsProduct, Sum.exists, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
        false_and, exists_false, or_false, false_or] <;> grind

/-- The coordinates of the identity, the sum of the trivial paths. -/
def one (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj] (F : Type*) [Field F] :
    Fin (2 * v + 2 * #Γ.edgeFinset) → F :=
  fun x => if (x : ℕ) < v then 1 else 0

private theorem one_eq : (one Γ F : Fin (2 * v + 2 * #Γ.edgeFinset) → F) =
    (fun p : Index v (2 * #Γ.edgeFinset) => p.elim (fun _ => (1 : F)) fun _ => 0) ∘
      indexEquiv v #Γ.edgeFinset := by
  funext x
  simp only [one, Function.comp_apply, indexEquiv, Equiv.trans_apply, finCongr_apply]
  set y := Fin.cast (by ring : 2 * v + 2 * #Γ.edgeFinset = v + (2 * #Γ.edgeFinset + v)) x with hy
  have hxy : (x : ℕ) = y := rfl
  rw [hxy]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) y <;> simp

/-- The sum of the trivial paths is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor Γ F) (one Γ F) := by
  rw [one_eq]
  refine numbered_isLeftUnit _ (fun q r => ?_)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, one_mul]
  rcases q with b | k | b
  · rw [sum_eq_single b (fun i _ hi => by simp [relTensor, IsProduct, hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single (arrow Γ k).1 (fun i _ hi => by simp [relTensor, IsProduct, Ne.symm hi])
      (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single b (fun i _ hi => by simp [relTensor, IsProduct, hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]

/-- The sum of the trivial paths is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor Γ F) (one Γ F) := by
  rw [one_eq]
  refine numbered_isRightUnit _ (fun p r => ?_)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, one_mul]
  rcases p with a | k | a
  · rw [sum_eq_single a (fun i _ hi => by simp [relTensor, IsProduct, Ne.symm hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single (arrow Γ k).2 (fun i _ hi => by simp [relTensor, IsProduct, Ne.symm hi])
      (by simp)]
    simp [relTensor, IsProduct, eq_comm]
  · rw [sum_eq_single a (fun i _ hi => by simp [relTensor, IsProduct, Ne.symm hi]) (by simp)]
    simp [relTensor, IsProduct, eq_comm]

end ZigzagAlgebras

/-- `A(Γ)` is an associative ring whose identity is the sum of the trivial paths. -/
noncomputable instance ZigzagAlgebras.instRing {v : ℕ} (Γ : SimpleGraph (Fin v))
    [DecidableRel Γ.Adj] (F : Type*) [Field F] : Ring (ZigzagAlgebras Γ F) :=
  StructAlg.ring (show StructAlg _ _ from ZigzagAlgebras.one Γ F)
    (StructAlg.mul_of_isLeftUnit ZigzagAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit ZigzagAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc ZigzagAlgebras.tensor_assoc)

/-- `A(Γ)` is an associative unital `F`-algebra. -/
noncomputable instance ZigzagAlgebras.instAlgebra {v : ℕ} (Γ : SimpleGraph (Fin v))
    [DecidableRel Γ.Adj] (F : Type*) [Field F] : Algebra F (ZigzagAlgebras Γ F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The multiplication `(x, y) ↦ xy` of `A(Γ)`. -/
noncomputable def zigzagMultiplication {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (F : Type*) [Field F] : ZigzagAlgebras Γ F →ₗ[F] ZigzagAlgebras Γ F →ₗ[F] ZigzagAlgebras Γ F :=
  LinearMap.mul F (ZigzagAlgebras Γ F)

/-- Squaring `x ↦ xx` in `A(Γ)`: the coordinates of the square in the basis of paths, as
polynomials in the coordinates of `x`. -/
noncomputable def zigzagSquaring {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (F : Type*) [Field F] :
    Fin (2 * v + 2 * #Γ.edgeFinset) → MvPolynomial (Fin (2 * v + 2 * #Γ.edgeFinset)) F :=
  diagonalPolynomial (ZigzagAlgebras.basis Γ F) (ZigzagAlgebras.basis Γ F)
    (LinearMap.mul F (ZigzagAlgebras Γ F))

/-- The commutator `(x, y) ↦ xy - yx` of `A(Γ)`. -/
noncomputable def zigzagCommutator {v : ℕ} (Γ : SimpleGraph (Fin v)) [DecidableRel Γ.Adj]
    (F : Type*) [Field F] : ZigzagAlgebras Γ F →ₗ[F] ZigzagAlgebras Γ F →ₗ[F] ZigzagAlgebras Γ F :=
  LinearMap.mul F (ZigzagAlgebras Γ F) - (LinearMap.mul F (ZigzagAlgebras Γ F)).flip

end Catalogue
