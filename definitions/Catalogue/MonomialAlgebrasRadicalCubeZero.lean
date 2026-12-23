import Catalogue.Support.HopfQuiverLocal

/-! The monomial algebras with radical cube zero and their maps: O000271 (Monomial algebras with
radical cube zero), M000521 (Multiplication of the monomial algebras with radical cube zero),
M000828 (Radical-cube-zero monomial algebra squaring), and M000829 (Radical-cube-zero monomial
algebra commutator).

The set `S` of `s` words of length two in the letters `x_1, …, x_r` is given as an injective map
`S : Fin s ↪ Fin r × Fin r`, the word `S w = (i, j)` standing for `x_{i+1} x_{j+1}`, in the order
of the numbers `w`. When `unital` holds the algebra `M(r, S)` has the basis `1, x_1, …, x_r`
followed by the words of `S`; otherwise the basis is the letters followed by the words. The
element `1` has the index `0` in the unital case, and the letters and words follow (through
`finSumFinEquiv`). Two letters multiply to their word when it lies in `S`, `1` is the identity,
and every other product of basis elements vanishes. The product is associative, so `M(r, S)` is an
associative `F`-algebra, unital with identity `1` when `unital` holds (`instRing`) and
nonunital otherwise (`instNonUnitalRing`). The record's description of `S` asks that it contain the
`r` squares in the unital version; the definitions are given for every `S`. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

namespace MonomialAlgebrasRadicalCubeZero

/-- The basis elements: `inl (inl 0)` is `1` (present when `unital` holds), `inl (inr i)` the
letter `x_{i+1}`, and `inr w` the word `S w`. -/
abbrev Index (r s : ℕ) (unital : Bool) : Type := (Fin (if unital then 1 else 0) ⊕ Fin r) ⊕ Fin s

/-- The relation `IsProduct S p q t` that the product of the basis elements `p` and `q` is the
basis element `t`: `1` is the identity, two letters multiply to their word when it lies in `S`,
and every other product vanishes. -/
def IsProduct {r s : ℕ} {unital : Bool} (S : Fin s ↪ Fin r × Fin r) :
    Index r s unital → Index r s unital → Index r s unital → Prop
  | .inl (.inl _), q, t => t = q
  | p, .inl (.inl _), t => t = p
  | .inl (.inr i), .inl (.inr j), .inr w => S w = (i, j)
  | _, _, _ => False

/-- Whether a basis element is the product of two others is decidable. -/
instance IsProduct.decidable {r s : ℕ} {unital : Bool} (S : Fin s ↪ Fin r × Fin r)
    (p q t : Index r s unital) : Decidable (IsProduct S p q t) := by
  rcases p with (_ | _) | _ <;> rcases q with (_ | _) | _ <;> rcases t with (_ | _) | _ <;>
    unfold IsProduct <;> infer_instance

/-- The numbering of the basis: `1` (when `unital` holds), then the letters, then the words. -/
def indexEquiv (r s : ℕ) (unital : Bool) :
    Fin ((if unital then 1 else 0) + r + s) ≃ Index r s unital :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- The structure constants of `M(r, S)`: the product of two basis elements is `1` times their
product when `IsProduct` holds, and `0` otherwise. -/
def tensor (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool) (F : Type*) [Field F] :
    Tensor ((if unital then 1 else 0) + r + s) ((if unital then 1 else 0) + r + s)
      ((if unital then 1 else 0) + r + s) F :=
  numbered (indexEquiv r s unital) (relTensor (IsProduct S) fun _ _ => 1)

end MonomialAlgebrasRadicalCubeZero

/-- The monomial algebra `M(r, S)` with radical cube zero over a field `F`: for `unital` true, the
quotient of the free associative algebra on `x_1, …, x_r` by all words of length three and the
words of length two not in `S`, with basis `1`, the letters, and the words of `S`; for `unital`
false, the ideal of that quotient spanned by the letters and the words of `S`. -/
abbrev MonomialAlgebrasRadicalCubeZero (r s : ℕ) (S : Fin s ↪ Fin r × Fin r) (unital : Bool)
    (F : Type*) [Field F] : Type _ :=
  StructAlg F (MonomialAlgebrasRadicalCubeZero.tensor r s S unital F)

/-- The basis of `M(r, S)`: `1` with the index `0` when `unital` holds, then the letters
`x_1, …, x_r`, then the words `S 0, …, S (s - 1)`. -/
noncomputable def MonomialAlgebrasRadicalCubeZero.basis (r s : ℕ) (S : Fin s ↪ Fin r × Fin r)
    (unital : Bool) (F : Type*) [Field F] :
    Basis (Fin ((if unital then 1 else 0) + r + s)) F (MonomialAlgebrasRadicalCubeZero r s S unital F) :=
  StructAlg.basis

namespace MonomialAlgebrasRadicalCubeZero

variable {r s : ℕ} {S : Fin s ↪ Fin r × Fin r} {unital : Bool} {F : Type*} [Field F]

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor r s S unital F) := by
  refine numbered_assoc _ (relTensor_assoc _ _ (fun p q t t' h h' => ?_) (fun p q t l => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  · rcases p with (_ | i) | w <;> rcases q with (_ | j) | w' <;>
      rcases t with (_ | _) | u <;> rcases t' with (_ | _) | u' <;>
      simp only [IsProduct] at h h' <;> first | rw [h, h'] | exact congrArg _ (S.injective (h.trans h'.symm))
  · rcases p with (_ | i) | w <;> rcases q with (_ | j) | w' <;> rcases t with (_ | k) | w'' <;>
      rcases l with (_ | _) | u <;>
      simp only [IsProduct, Sum.exists, reduceCtorEq, false_and, and_false, exists_false, or_false,
        false_or, Sum.inl.injEq, Sum.inr.injEq] <;> grind

end MonomialAlgebrasRadicalCubeZero

/-- `M(r, S)` without identity is an associative nonunital ring. -/
noncomputable instance MonomialAlgebrasRadicalCubeZero.instNonUnitalRing (r s : ℕ)
    (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    NonUnitalRing (MonomialAlgebrasRadicalCubeZero r s S false F) :=
  { (inferInstance : NonUnitalNonAssocRing (MonomialAlgebrasRadicalCubeZero r s S false F)) with
    mul_assoc := StructAlg.mul_assoc_of_isAssoc MonomialAlgebrasRadicalCubeZero.tensor_assoc }

namespace MonomialAlgebrasRadicalCubeZero

variable {r s : ℕ} {S : Fin s ↪ Fin r × Fin r} {F : Type*} [Field F]

/-- The coordinates of the identity `1` of the unital algebra, the basis element with index `0`. -/
def one (r s : ℕ) (F : Type*) [Field F] : Fin ((if true then 1 else 0) + r + s) → F :=
  fun x => if (x : ℕ) = 0 then 1 else 0

/-- The index of the identity `1` among the basis elements of the unital algebra. -/
private def unitIndex : Fin (if true then 1 else 0) := ⟨0, by decide⟩

private theorem one_eq : (one r s F) = (fun p : Index r s true =>
    if p = .inl (.inl unitIndex) then (1 : F) else 0) ∘ indexEquiv r s true := by
  funext x
  simp only [one, Function.comp_apply, indexEquiv, Equiv.trans_apply]
  refine Fin.addCases (fun y => ?_) (fun w => ?_) x
  · refine Fin.addCases (fun z => ?_) (fun i => ?_) y
    · have hz : z = unitIndex := Fin.ext (by
        have h := z.isLt
        simp only [↓reduceIte] at h
        simp only [unitIndex]
        omega)
      subst hz
      simp
    · simp
  · simp

/-- The element `1` is a left identity of the unital algebra. -/
theorem one_isLeftUnit : IsLeftUnit (tensor r s S true F) (one r s F) := by
  rw [one_eq]
  refine numbered_isLeftUnit _ (fun q t => ?_)
  rw [sum_eq_single (.inl (.inl unitIndex)) (fun p _ hp => by simp [hp]) (by simp)]
  simp only [relTensor, IsProduct, ↓reduceIte, one_mul]
  congr 1
  exact propext eq_comm

/-- The element `1` is a right identity of the unital algebra. -/
theorem one_isRightUnit : IsRightUnit (tensor r s S true F) (one r s F) := by
  rw [one_eq]
  refine numbered_isRightUnit _ (fun p t => ?_)
  rw [sum_eq_single (.inl (.inl unitIndex)) (fun q _ hq => by simp [hq]) (by simp)]
  rcases p with (z | _) | _
  · have hz : z = unitIndex := Fin.ext (by
      have h := z.isLt
      simp only [↓reduceIte] at h
      simp only [unitIndex]
      omega)
    subst hz
    simp only [relTensor, IsProduct, ↓reduceIte, one_mul]
    congr 1
    exact propext eq_comm
  all_goals
    simp only [relTensor, IsProduct, ↓reduceIte, one_mul]
    congr 1
    exact propext eq_comm

end MonomialAlgebrasRadicalCubeZero

/-- The unital `M(r, S)` is an associative ring with identity `1`. -/
noncomputable instance MonomialAlgebrasRadicalCubeZero.instRing (r s : ℕ)
    (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    Ring (MonomialAlgebrasRadicalCubeZero r s S true F) :=
  StructAlg.ring (show StructAlg _ _ from MonomialAlgebrasRadicalCubeZero.one r s F)
    (StructAlg.mul_of_isLeftUnit MonomialAlgebrasRadicalCubeZero.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit MonomialAlgebrasRadicalCubeZero.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc MonomialAlgebrasRadicalCubeZero.tensor_assoc)

/-- The unital `M(r, S)` is an associative unital `F`-algebra. -/
noncomputable instance MonomialAlgebrasRadicalCubeZero.instAlgebra (r s : ℕ)
    (S : Fin s ↪ Fin r × Fin r) (F : Type*) [Field F] :
    Algebra F (MonomialAlgebrasRadicalCubeZero r s S true F) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The multiplication `(x, y) ↦ xy` of `M(r, S)`. -/
noncomputable def monomialRadicalCubeZeroMultiplication (r s : ℕ) (S : Fin s ↪ Fin r × Fin r)
    (unital : Bool) (F : Type*) [Field F] :
    MonomialAlgebrasRadicalCubeZero r s S unital F →ₗ[F]
      MonomialAlgebrasRadicalCubeZero r s S unital F →ₗ[F] MonomialAlgebrasRadicalCubeZero r s S unital F :=
  LinearMap.mul F (MonomialAlgebrasRadicalCubeZero r s S unital F)

/-- Squaring `u ↦ uu` in `M(r, S)`: the coordinates of the square in the basis, as polynomials in
the coordinates of `u`. -/
noncomputable def monomialRadicalCubeZeroSquaring (r s : ℕ) (S : Fin s ↪ Fin r × Fin r)
    (unital : Bool) (F : Type*) [Field F] :
    Fin ((if unital then 1 else 0) + r + s) → MvPolynomial (Fin ((if unital then 1 else 0) + r + s)) F :=
  diagonalPolynomial (MonomialAlgebrasRadicalCubeZero.basis r s S unital F)
    (MonomialAlgebrasRadicalCubeZero.basis r s S unital F)
    (LinearMap.mul F (MonomialAlgebrasRadicalCubeZero r s S unital F))

/-- The commutator `(u, v) ↦ uv - vu` of `M(r, S)`. -/
noncomputable def monomialRadicalCubeZeroCommutator (r s : ℕ) (S : Fin s ↪ Fin r × Fin r)
    (unital : Bool) (F : Type*) [Field F] :
    MonomialAlgebrasRadicalCubeZero r s S unital F →ₗ[F]
      MonomialAlgebrasRadicalCubeZero r s S unital F →ₗ[F] MonomialAlgebrasRadicalCubeZero r s S unital F :=
  LinearMap.mul F (MonomialAlgebrasRadicalCubeZero r s S unital F) -
    (LinearMap.mul F (MonomialAlgebrasRadicalCubeZero r s S unital F)).flip

end Catalogue
