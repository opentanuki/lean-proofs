import OpenTanuki.Border.Basic
import OpenTanuki.Tensor.Koszul

/-! Flattening lower bounds for border rank. A natural flattening is defined over every
commutative ring, commutes with ring homomorphisms, and is a flattening method with
constant `s` over every field. Its `q × q` minors are then polynomial equations of the
secant variety whenever `s * r < q`. So a nonzero `q × q` minor of the flattening of `T`
gives `q ≤ s * borderRank T`. The three ordinary flattenings and the Koszul flattenings of
each mode are natural. -/

universe u

namespace OpenTanuki

open MvPolynomial Matrix

variable {m n k : ℕ}

/-- A flattening defined over every commutative ring and compatible with ring homomorphisms,
which is a flattening method with constant `s` over every field. -/
structure NaturalFlattening (m n k : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (s : ℕ) where
  toFun : ∀ {R : Type u} [CommRing R], Tensor m n k R → Matrix ι κ R
  map_ringHom : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (T : Tensor m n k R),
    toFun (fun i j o => f (T i j o)) = (toFun T).map f
  method : ∀ (F : Type u) [Field F], FlatteningMethod (toFun (R := F)) s

/-- The tensor whose coordinates are independent variables. -/
noncomputable def genericTensor (F : Type*) [CommRing F] (m n k : ℕ) :
    Tensor m n k (MvPolynomial (TensorCoordinate m n k) F) :=
  fun i j o => X (i, j, o)

/-- The generic decomposition of length `r`, as a decomposition over the field of rational
functions in the decomposition variables. -/
noncomputable def genericDecompositionOverFractions (F : Type*) [Field F] (m n k r : ℕ) :
    Decomposition (fun i j o => algebraMap (MvPolynomial (DecompositionVariable m n k r) F)
      (FractionRing (MvPolynomial (DecompositionVariable m n k r) F))
      (genericDecomposition F m n k r (i, j, o))) r where
  a t i := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inl i))
  b t j := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inr (.inl j)))
  c t o := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inr (.inr o)))
  coefficients i j o := by simp [genericDecomposition, map_sum, map_mul]

namespace NaturalFlattening

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s q : ℕ}

/-- A nonzero `q × q` minor of a natural flattening of `T` gives `q ≤ s * borderRank T`. -/
theorem le_borderRank_of_det_ne_zero (Φ : NaturalFlattening.{u} m n k ι κ s) {F : Type u}
    [Field F] (T : Tensor m n k F) (rows : Fin q → ι) (cols : Fin q → κ)
    (hdet : ((Φ.toFun T).submatrix rows cols).det ≠ 0) : q ≤ s * borderRank T := by
  by_contra hlt
  rw [not_le] at hlt
  let r := borderRank T
  let Q := MvPolynomial (DecompositionVariable m n k r) F
  let L := FractionRing Q
  let f := ((Φ.toFun (genericTensor F m n k)).submatrix rows cols).det
  have hval : MvPolynomial.eval (tensorCoordinates T) f = ((Φ.toFun T).submatrix rows cols).det := by
    simp only [f, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, ← Φ.map_ringHom]
    congr 3
    funext i j o
    simp [genericTensor, tensorCoordinates]
  have hgen : algebraMap Q L (bind₁ (genericDecomposition F m n k r) f) =
      ((Φ.toFun (fun i j o => algebraMap Q L (genericDecomposition F m n k r (i, j, o)))).submatrix
        rows cols).det := by
    let ψ : MvPolynomial (TensorCoordinate m n k) F →+* L :=
      (algebraMap Q L).comp (bind₁ (genericDecomposition F m n k r)).toRingHom
    change ψ f = _
    simp only [f, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, ← Φ.map_ringHom]
    congr 3
    funext i j o
    simp [ψ, genericTensor, bind₁_X_right]
  have hzero : bind₁ (genericDecomposition F m n k r) f = 0 := by
    apply IsFractionRing.injective Q L
    rw [map_zero, hgen]
    by_contra hne
    have h₁ := le_rank_of_det_submatrix_ne_zero _ rows cols hne
    have h₂ := (Φ.method L).rank_le_of_decomposition (genericDecompositionOverFractions F m n k r)
    exact absurd (h₁.trans h₂) (not_le.mpr hlt)
  exact hdet (hval ▸ borderRankLE_borderRank T f hzero)

/-- Compose a natural flattening with the cyclic permutation of the modes. -/
def compCycle (Φ : NaturalFlattening.{u} n k m ι κ s) : NaturalFlattening.{u} m n k ι κ s where
  toFun T := Φ.toFun T.cycle
  map_ringHom f T := Φ.map_ringHom f T.cycle
  method F _ := (Φ.method F).comp_cycle

/-- The first flattening. -/
def flatFirst : NaturalFlattening.{u} m n k (Fin m) (Fin n × Fin k) 1 where
  toFun T := T.flatFirst
  map_ringHom _ _ := rfl
  method _ _ := flatFirst_method

/-- The second flattening. -/
def flatSecond : NaturalFlattening.{u} m n k (Fin n) (Fin k × Fin m) 1 := flatFirst.compCycle

/-- The third flattening. -/
def flatThird : NaturalFlattening.{u} m n k (Fin k) (Fin m × Fin n) 1 :=
  flatFirst.compCycle.compCycle

/-- The Koszul flattening of the first mode. -/
def koszulFirst : NaturalFlattening.{u} m n k (Fin m × Fin n) ((Fin m × Fin m) × Fin k) (m - 1) where
  toFun T := T.koszulFirst
  map_ringHom f T := by
    funext ij col
    simp only [Tensor.koszulFirst, Matrix.map_apply]
    split_ifs <;> simp
  method _ _ := koszulFirst_method

/-- The Koszul flattening of the second mode. -/
def koszulSecond : NaturalFlattening.{u} m n k (Fin n × Fin k) ((Fin n × Fin n) × Fin m) (n - 1) :=
  koszulFirst.compCycle

/-- The Koszul flattening of the third mode. -/
def koszulThird : NaturalFlattening.{u} m n k (Fin k × Fin m) ((Fin k × Fin k) × Fin n) (k - 1) :=
  koszulFirst.compCycle.compCycle

end NaturalFlattening

end OpenTanuki
