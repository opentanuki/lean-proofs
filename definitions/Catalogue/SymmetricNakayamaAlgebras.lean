import Catalogue.Support.HopfQuiverLocal

/-! The symmetric Nakayama algebras of truncated oriented cycles and their maps: O000268 (Symmetric
Nakayama algebras of truncated oriented cycles), M000518 (Multiplication of the symmetric Nakayama
algebras), M000822 (Symmetric Nakayama algebra squaring), and M000823 (Symmetric Nakayama algebra
commutator).

The quiver has the vertices `0, …, r - 1` (the record's `1, …, r`) and the arrows
`α_i : i → i + 1` modulo `r`, and `L := mr + 1`. The algebra `N(r, m)` is the path algebra
modulo the paths of length `L`, with the basis of the paths `(i, l)` of length `l < L` starting at
the vertex `i`, ordered by starting vertex and then by length, so that `(i, l)` has the index
`L i + l` (through `finProdFinEquiv`); the path `(i, l)` ends at `(i + l) mod r`. Two basis paths
multiply to their concatenation when the first ends where the second starts and the total length
is less than `L`, and to zero otherwise. The product is associative with identity the sum of the
trivial paths `(i, 0)`, so `N(r, m)` is an associative unital `F`-algebra. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The structure constants of `N(r, m)` in the basis of paths `(i, l)`, where `(i, l)` has the
index `(mr + 1) i + l`: `(i, l)(j, l') := (i, l + l')` when `(i + l) mod r = j` and
`l + l' < mr + 1`, and `0` otherwise. -/
def SymmetricNakayamaAlgebras.tensor (r m : ℕ) (F : Type*) [Field F] :
    Tensor (r * (m * r + 1)) (r * (m * r + 1)) (r * (m * r + 1)) F :=
  numbered finProdFinEquiv.symm
    (relTensor (fun (p q w : Fin r × Fin (m * r + 1)) => ((p.1 : ℕ) + p.2) % r = q.1 ∧
        w.1 = p.1 ∧ (p.2 : ℕ) + q.2 = w.2)
      fun _ _ => 1)

/-- The symmetric Nakayama algebra `N(r, m)` over a field `F`: the path algebra of the oriented
cycle with `r` vertices modulo the paths of length `mr + 1`, with the basis of the paths of length
at most `mr` and the product of concatenation. -/
abbrev SymmetricNakayamaAlgebras (r m : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (SymmetricNakayamaAlgebras.tensor r m F)

/-- The basis of paths of `N(r, m)`, ordered by starting vertex and then by length: the path of
length `l` starting at the vertex `i` has the index `(mr + 1) i + l`. -/
noncomputable def SymmetricNakayamaAlgebras.basis (r m : ℕ) (F : Type*) [Field F] :
    Basis (Fin (r * (m * r + 1))) F (SymmetricNakayamaAlgebras r m F) :=
  StructAlg.basis

namespace SymmetricNakayamaAlgebras

variable {r m : ℕ} {F : Type*} [Field F]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor r m F) := by
  refine numbered_assoc _ (relTensor_assoc _ _
    (fun p q w w' h h' => Prod.ext (by rw [h.2.1, h'.2.1]) (Fin.ext (by omega)))
    (fun p q w x => ?_) (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨(q.1, ⟨q.2 + w.2, by omega⟩), ⟨?_, rfl, rfl⟩, ⟨h1, by rw [h5, h2], by simp only; omega⟩⟩
    rw [← h4, h2, ← h3, ← h1, Nat.mod_add_mod, add_assoc]
  · rintro ⟨y, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨(p.1, ⟨p.2 + q.2, by omega⟩), ⟨by rw [h4, h2], rfl, rfl⟩, ⟨?_, h5, by simp only; omega⟩⟩
    simp only
    rw [← h1, ← h2, ← h4, Nat.mod_add_mod, add_assoc]

/-- The coordinates of the identity, the sum of the trivial paths `(i, 0)`. -/
def one (r m : ℕ) (F : Type*) [Field F] : Fin (r * (m * r + 1)) → F :=
  fun a => if ((finProdFinEquiv.symm a : Fin r × Fin (m * r + 1)).2 : ℕ) = 0 then 1 else 0

/-- The sum of the trivial paths is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor r m F) (one r m F) := by
  refine numbered_isLeftUnit
    (u := fun p : Fin r × Fin (m * r + 1) => if (p.2 : ℕ) = 0 then (1 : F) else 0) _
    (fun q w => ?_)
  rw [Fintype.sum_prod_type, sum_eq_single q.1 (fun i _ hi => ?_) (by simp)]
  · rw [sum_eq_single ⟨0, by omega⟩ (fun l _ hl => ?_) (by simp)]
    · simp only [relTensor, Prod.ext_iff, Fin.ext_iff]
      simp [Nat.mod_eq_of_lt q.1.isLt, eq_comm]
    · have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
      simp [this]
  · refine sum_eq_zero fun l _ => ?_
    simp only [relTensor]
    split_ifs with h1 h2 <;> try simp
    exact absurd (Fin.ext (by rw [← h2.1, h1, add_zero, Nat.mod_eq_of_lt i.isLt])) hi

/-- The sum of the trivial paths is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor r m F) (one r m F) := by
  refine numbered_isRightUnit
    (u := fun p : Fin r × Fin (m * r + 1) => if (p.2 : ℕ) = 0 then (1 : F) else 0) _
    (fun p w => ?_)
  have hr : ((p.1 : ℕ) + p.2) % r < r := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt)
  rw [Fintype.sum_prod_type, sum_eq_single ⟨_, hr⟩ (fun i _ hi => ?_) (by simp)]
  · rw [sum_eq_single ⟨0, by omega⟩ (fun l _ hl => ?_) (by simp)]
    · simp only [relTensor, Prod.ext_iff, Fin.ext_iff]
      simp [eq_comm]
    · have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
      simp [this]
  · refine sum_eq_zero fun l _ => ?_
    simp only [relTensor]
    split_ifs with h1 h2 <;> try simp
    exact absurd (Fin.ext h2.1.symm) hi

end SymmetricNakayamaAlgebras

/-- `N(r, m)` is an associative ring whose identity is the sum of the trivial paths. -/
noncomputable instance SymmetricNakayamaAlgebras.instRing (r m : ℕ) (F : Type*) [Field F] :
    Ring (SymmetricNakayamaAlgebras r m F) :=
  StructAlg.ring (show StructAlg _ _ from SymmetricNakayamaAlgebras.one r m F)
    (StructAlg.mul_of_isLeftUnit SymmetricNakayamaAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit SymmetricNakayamaAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc SymmetricNakayamaAlgebras.tensor_assoc)

/-- `N(r, m)` is an associative unital `F`-algebra. -/
noncomputable instance SymmetricNakayamaAlgebras.instAlgebra (r m : ℕ) (F : Type*) [Field F] :
    Algebra F (SymmetricNakayamaAlgebras r m F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The multiplication `(x, y) ↦ xy` of `N(r, m)`. -/
noncomputable def symmetricNakayamaMultiplication (r m : ℕ) (F : Type*) [Field F] :
    SymmetricNakayamaAlgebras r m F →ₗ[F] SymmetricNakayamaAlgebras r m F →ₗ[F]
      SymmetricNakayamaAlgebras r m F :=
  LinearMap.mul F (SymmetricNakayamaAlgebras r m F)

/-- Squaring `x ↦ xx` in `N(r, m)`: the coordinates of the square in the basis of paths, as
polynomials in the coordinates of `x`. -/
noncomputable def symmetricNakayamaSquaring (r m : ℕ) (F : Type*) [Field F] :
    Fin (r * (m * r + 1)) → MvPolynomial (Fin (r * (m * r + 1))) F :=
  diagonalPolynomial (SymmetricNakayamaAlgebras.basis r m F) (SymmetricNakayamaAlgebras.basis r m F)
    (LinearMap.mul F (SymmetricNakayamaAlgebras r m F))

/-- The commutator `(x, y) ↦ xy - yx` of `N(r, m)`. -/
noncomputable def symmetricNakayamaCommutator (r m : ℕ) (F : Type*) [Field F] :
    SymmetricNakayamaAlgebras r m F →ₗ[F] SymmetricNakayamaAlgebras r m F →ₗ[F]
      SymmetricNakayamaAlgebras r m F :=
  LinearMap.mul F (SymmetricNakayamaAlgebras r m F) -
    (LinearMap.mul F (SymmetricNakayamaAlgebras r m F)).flip

end Catalogue
