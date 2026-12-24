import OpenTanuki.GroupTheory.Coordinates.Linear
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! Coordinate polynomials for the Heisenberg group, realized by a semidirect product.
The coordinates `(x, y, z)` of its elements are ordered with the two vectors first, then the
central coordinate. Evaluating the polynomials gives the product, inverse, and conjugation. -/

namespace OpenTanuki.GroupTheory.Coordinates

open Matrix MvPolynomial

private def heisenbergShear {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R) :
    ((Fin n → R) × R) ≃+ ((Fin n → R) × R) where
  toFun p := (p.1, p.2 + x ⬝ᵥ p.1)
  invFun p := (p.1, p.2 - x ⬝ᵥ p.1)
  left_inv p := by simp only [add_sub_cancel_right, Prod.mk.eta]
  right_inv p := by simp only [sub_add_cancel, Prod.mk.eta]
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change p.2 + q.2 + x ⬝ᵥ (p.1 + q.1) = (p.2 + x ⬝ᵥ p.1) + (q.2 + x ⬝ᵥ q.1)
      rw [dotProduct_add]
      ac_rfl

/-- The additive vector `x` acts on pairs `(y, z)` by the shear `(y, z + x · y)`. -/
def heisenbergAction (n : ℕ) (R : Type*) [Ring R] :
    Multiplicative (Fin n → R) →* MulAut (Multiplicative ((Fin n → R) × R)) where
  toFun x := (heisenbergShear x.toAdd).toMultiplicative
  map_one' := by
    ext p : 1
    change (p.toAdd.1, p.toAdd.2 + (0 : Fin n → R) ⬝ᵥ p.toAdd.1) = p.toAdd
    simp only [zero_dotProduct, add_zero, Prod.mk.eta]
  map_mul' x y := by
    ext p : 1
    change (p.toAdd.1, p.toAdd.2 + (x.toAdd + y.toAdd) ⬝ᵥ p.toAdd.1) =
      (p.toAdd.1, p.toAdd.2 + y.toAdd ⬝ᵥ p.toAdd.1 + x.toAdd ⬝ᵥ p.toAdd.1)
    rw [add_dotProduct]
    congr 1
    ac_rfl

/-- The Heisenberg group on two length-`n` vectors and a central scalar. -/
abbrev HeisenbergGroup (n : ℕ) (R : Type*) [Ring R] :=
  SemidirectProduct (Multiplicative ((Fin n → R) × R)) (Multiplicative (Fin n → R))
    (heisenbergAction n R)

/-- The two vectors of a Heisenberg element followed by its central scalar. -/
def heisenbergCoords {R : Type*} [Ring R] {n : ℕ} (a : HeisenbergGroup n R) :
    Fin (n + n + 1) → R :=
  Fin.snoc (Fin.append a.right.toAdd a.left.toAdd.1) a.left.toAdd.2

/-- The central coordinate of the product is the sum of the central coordinates plus the dot
product of the first vector of the left factor with the second vector of the right factor. -/
theorem heisenbergGroup_mul_central {R : Type*} [Ring R] {n : ℕ} (a b : HeisenbergGroup n R) :
    (a * b).left.toAdd.2 = a.left.toAdd.2 + b.left.toAdd.2 + a.right.toAdd ⬝ᵥ b.left.toAdd.1 :=
  (add_assoc _ _ _).symm

/-- A ring homomorphism acts coordinatewise on the Heisenberg group. -/
def heisenbergMap {R S : Type*} [Ring R] [Ring S] {n : ℕ} (f : R →+* S) :
    HeisenbergGroup n R →* HeisenbergGroup n S where
  toFun a := ⟨Multiplicative.ofAdd (f ∘ a.left.toAdd.1, f a.left.toAdd.2),
    Multiplicative.ofAdd (f ∘ a.right.toAdd)⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change ((fun i => f ((0 : Fin n → R) i)), f 0) = (0, 0)
      simp only [Pi.zero_apply, map_zero, Pi.zero_def]
    · change (fun i => f ((0 : Fin n → R) i)) = 0
      simp only [Pi.zero_apply, map_zero, Pi.zero_def]
  map_mul' a b := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · funext i
        exact f.map_add _ _
      · change f (a.left.toAdd.2 + (b.left.toAdd.2 + a.right.toAdd ⬝ᵥ b.left.toAdd.1)) =
          f a.left.toAdd.2 + (f b.left.toAdd.2 + (f ∘ a.right.toAdd) ⬝ᵥ (f ∘ b.left.toAdd.1))
        simp only [map_add, dotProduct, map_sum, map_mul, Function.comp_apply]
    · funext i
      exact f.map_add _ _

private theorem heisenbergCoords_map {R S : Type*} [Ring R] [Ring S] {n : ℕ}
    (f : R →+* S) (a : HeisenbergGroup n R) (i : Fin (n + n + 1)) :
    f (heisenbergCoords a i) = heisenbergCoords (heisenbergMap f a) i := by
  refine Fin.lastCases ?_ (fun j => Fin.addCases ?_ ?_ j) i
  · simp only [heisenbergCoords, Fin.snoc_last]
    rfl
  · intro k
    simp only [heisenbergCoords, Fin.snoc_castSucc, Fin.append_left]
    rfl
  · intro k
    simp only [heisenbergCoords, Fin.snoc_castSucc, Fin.append_right]
    rfl

private noncomputable def heisenbergVariables (R : Type*) [CommRing R] {n N : ℕ}
    (label : Fin (n + n + 1) → Fin N) : HeisenbergGroup n (MvPolynomial (Fin N) R) :=
  ⟨Multiplicative.ofAdd (fun i => X (label (Fin.castSucc (Fin.natAdd n i))),
    X (label (Fin.last (n + n)))),
    Multiplicative.ofAdd (fun i => X (label (Fin.castSucc (Fin.castAdd n i))))⟩

private theorem eval_heisenbergVariables {R : Type*} [CommRing R] {n N : ℕ}
    (a : HeisenbergGroup n R) (label : Fin (n + n + 1) → Fin N) (x : Fin N → R)
    (h : ∀ i, x (label i) = heisenbergCoords a i) :
    heisenbergMap (eval x) (heisenbergVariables R label) = a := by
  apply SemidirectProduct.ext
  · apply Prod.ext
    · funext i
      change eval x (X (label (Fin.castSucc (Fin.natAdd n i)))) = a.left.toAdd.1 i
      simpa only [eval_X, heisenbergCoords, Fin.snoc_castSucc, Fin.append_right] using
        h (Fin.castSucc (Fin.natAdd n i))
    · change eval x (X (label (Fin.last (n + n)))) = a.left.toAdd.2
      simpa only [eval_X, heisenbergCoords, Fin.snoc_last] using h (Fin.last (n + n))
  · funext i
    change eval x (X (label (Fin.castSucc (Fin.castAdd n i)))) = a.right.toAdd i
    simpa only [eval_X, heisenbergCoords, Fin.snoc_castSucc, Fin.append_left] using
      h (Fin.castSucc (Fin.castAdd n i))

private theorem eval_heisenbergVariables_left {R : Type*} [CommRing R] {n : ℕ}
    (a b : HeisenbergGroup n R) :
    heisenbergMap (eval (Fin.append (heisenbergCoords a) (heisenbergCoords b)))
      (heisenbergVariables R (Fin.castAdd (n + n + 1))) = a :=
  eval_heisenbergVariables a _ _ (Fin.append_left (heisenbergCoords a) (heisenbergCoords b))

private theorem eval_heisenbergVariables_right {R : Type*} [CommRing R] {n : ℕ}
    (a b : HeisenbergGroup n R) :
    heisenbergMap (eval (Fin.append (heisenbergCoords a) (heisenbergCoords b)))
      (heisenbergVariables R (Fin.natAdd (n + n + 1))) = b :=
  eval_heisenbergVariables b _ _ (Fin.append_right (heisenbergCoords a) (heisenbergCoords b))

/-- The coordinate polynomials for the Heisenberg group product. -/
noncomputable def heisenbergMulPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n + n + 1) → MvPolynomial (Fin ((n + n + 1) + (n + n + 1))) R :=
  heisenbergCoords (heisenbergVariables R (Fin.castAdd (n + n + 1)) *
    heisenbergVariables R (Fin.natAdd (n + n + 1)))

/-- The coordinate polynomials for the Heisenberg group inverse. -/
noncomputable def heisenbergInvPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n + n + 1) → MvPolynomial (Fin (n + n + 1)) R :=
  heisenbergCoords (heisenbergVariables R id)⁻¹

/-- The coordinate polynomials for conjugation in the Heisenberg group. -/
noncomputable def heisenbergConjPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n + n + 1) → MvPolynomial (Fin ((n + n + 1) + (n + n + 1))) R :=
  let a := heisenbergVariables R (Fin.castAdd (n + n + 1))
  let b := heisenbergVariables R (Fin.natAdd (n + n + 1))
  heisenbergCoords (a * b * a⁻¹)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluating the Heisenberg product polynomials gives the coordinates of the product. -/
theorem eval_heisenbergMulPoly (a b : HeisenbergGroup n R) (i : Fin (n + n + 1)) :
    eval (Fin.append (heisenbergCoords a) (heisenbergCoords b)) (heisenbergMulPoly n R i) =
      heisenbergCoords (a * b) i := by
  rw [heisenbergMulPoly, heisenbergCoords_map, map_mul, eval_heisenbergVariables_left,
    eval_heisenbergVariables_right]

/-- Evaluating the Heisenberg inverse polynomials gives the coordinates of the inverse. -/
theorem eval_heisenbergInvPoly (a : HeisenbergGroup n R) (i : Fin (n + n + 1)) :
    eval (heisenbergCoords a) (heisenbergInvPoly n R i) = heisenbergCoords a⁻¹ i := by
  rw [heisenbergInvPoly, heisenbergCoords_map, map_inv,
    eval_heisenbergVariables a id (heisenbergCoords a) (fun _ => rfl)]

/-- Evaluating the Heisenberg conjugation polynomials gives the coordinates of `a b a⁻¹`. -/
theorem eval_heisenbergConjPoly (a b : HeisenbergGroup n R) (i : Fin (n + n + 1)) :
    eval (Fin.append (heisenbergCoords a) (heisenbergCoords b)) (heisenbergConjPoly n R i) =
      heisenbergCoords (a * b * a⁻¹) i := by
  rw [heisenbergConjPoly, heisenbergCoords_map, map_mul, map_mul, map_inv,
    eval_heisenbergVariables_left, eval_heisenbergVariables_right]

end OpenTanuki.GroupTheory.Coordinates
