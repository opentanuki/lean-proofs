import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary

/-! The matrix-weighted one-layer boundary of matrix multiplication: M000103 (Matrix-weighted
one-layer boundary of matrix multiplication). With rows and columns counted from `0`, the inputs are
`X = ((X_0, x), (uᵀ, α))` and `Y = ((Y_0, w), (vᵀ, β))`: `x` is the last column of `X` above its
last row, `u` the last row of `X` before its last column, `α` its last entry, and likewise `w`, `v`,
and `β` for `Y`. -/

namespace Catalogue

open OpenTanuki

/-- The matrix-weighted one-layer boundary `S_{D,λ}` of the product of an `(a+1) × (b+1)` matrix `X`
and a `(b+1) × (c+1)` matrix `Y` over `R`, all in row-major order, with weights `D_a`, `D_b`, `D_c`
and corner coefficient `λ`:
`Z := ((x vᵀ, X_0 w + β D_aᵀ x), (uᵀ Y_0 + α (D_c v)ᵀ, wᵀ D_b u + λ α β))`. -/
def matrixWeightedOneLayerBoundary (R : Type*) [CommRing R] (a b c : ℕ)
    (Da : Matrix (Fin a) (Fin a) R) (Db : Matrix (Fin b) (Fin b) R)
    (Dc : Matrix (Fin c) (Fin c) R) (lam : R) :
    (Fin ((a + 1) * (b + 1)) → R) →ₗ[R] (Fin ((b + 1) * (c + 1)) → R) →ₗ[R]
      (Fin ((a + 1) * (c + 1)) → R) :=
  LinearMap.mk₂ R
    (fun X Y o =>
      let x (i : Fin (a + 1)) (j : Fin (b + 1)) := X (finProdFinEquiv (i, j))
      let y (j : Fin (b + 1)) (k : Fin (c + 1)) := Y (finProdFinEquiv (j, k))
      let i := (finProdFinEquiv.symm o).1
      let k := (finProdFinEquiv.symm o).2
      if hi : (i : ℕ) < a then
        if (k : ℕ) < c then x i (Fin.last b) * y (Fin.last b) k
        else (∑ j : Fin b, x i j.castSucc * y j.castSucc (Fin.last c)) +
          y (Fin.last b) (Fin.last c) *
            ∑ i' : Fin a, Da i' ⟨i, hi⟩ * x i'.castSucc (Fin.last b)
      else
        if hk : (k : ℕ) < c then
          (∑ j : Fin b, x (Fin.last a) j.castSucc * y j.castSucc k) +
            x (Fin.last a) (Fin.last b) *
              ∑ k' : Fin c, Dc ⟨k, hk⟩ k' * y (Fin.last b) k'.castSucc
        else (∑ j : Fin b, ∑ j' : Fin b,
            y j.castSucc (Fin.last c) * Db j j' * x (Fin.last a) j'.castSucc) +
          lam * x (Fin.last a) (Fin.last b) * y (Fin.last b) (Fin.last c))
    (fun X X' Y => by
      funext o
      simp only [Pi.add_apply]
      split_ifs <;> simp only [add_mul, mul_add, Finset.sum_add_distrib] <;> ring)
    (fun r X Y => by
      funext o
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_add, Finset.mul_sum, mul_assoc, mul_left_comm _ r])
    (fun X Y Y' => by
      funext o
      simp only [Pi.add_apply]
      split_ifs <;> simp only [add_mul, mul_add, Finset.sum_add_distrib] <;> ring)
    (fun r X Y => by
      funext o
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_add, Finset.mul_sum, mul_assoc, mul_left_comm _ r])

end Catalogue
