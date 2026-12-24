import Catalogue.NortonAlgebrasGrassmannGraphs
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Norton algebras `N(J_q(n, k), V_1)` that the record O000225 asserts: the
algebra is commutative over every field of characteristic zero (`isCommutative`). The coefficient
of `c_{P_r}` in `c_{P_a} ⋆ c_{P_b}` is symmetric in `a` and `b` (`spanCoeff_comm`), because a point
lies on the line through `P` and `Q` exactly when it lies on the line through `Q` and `P`
(`onLine_comm`). -/

namespace Catalogue.NortonAlgebrasGrassmannGraphs

open Properties

/-- The point `R` lies on the line through `P` and `Q` exactly when it lies on the line through `Q`
and `P`. -/
theorem onLine_comm {q : ℕ} {K : Type*} [Field K] (σ : Fin q ≃ K) (P Q R : List K) :
    OnLine σ P Q R ↔ OnLine σ Q P R := by
  have key : ∀ (P Q : List K) (x y : Fin q),
      List.zipWith (fun s t => σ x * s + σ y * t) P Q =
        List.zipWith (fun s t => σ y * s + σ x * t) Q P := by
    intro P Q x y
    rw [List.zipWith_comm]
    congr 1
    funext s t
    rw [add_comm]
  exact ⟨fun ⟨x, y, h⟩ => ⟨y, x, h.trans (key P Q x y)⟩,
    fun ⟨x, y, h⟩ => ⟨y, x, h.trans (key Q P x y)⟩⟩

/-- The coefficient of `c_{P_r}` in `c_{P_a} ⋆ c_{P_b}`, written with all the `c_P`, is symmetric
in `a` and `b`. -/
theorem spanCoeff_comm (n k q : ℕ) {K : Type*} [Field K] [DecidableEq K] (σ : Fin q ≃ K)
    (F : Type*) [Field F] [CharZero F] (a b r : ℕ) :
    spanCoeff n k q σ F a b r = spanCoeff n k q σ F b a r := by
  by_cases hab : a = b
  · subst hab; rfl
  · simp only [spanCoeff, ite_eq_right hab, ite_eq_right (Ne.symm hab),
      onLine_comm σ ((points n q σ).getD a []) ((points n q σ).getD b [])]
    ring

/-- For all `n`, `k`, and `q`, every finite field `K` with `q` elements given by a listing `σ`, and
every field `F` of characteristic zero, the Norton algebra `N(J_q(n, k), V_1)` is commutative. -/
theorem isCommutative (n k q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K)
    (F : Type*) [Field F] [CharZero F] :
    IsCommutative (NortonAlgebrasGrassmannGraphs n k q K σ F) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor]
    rw [spanCoeff_comm n k q σ F a b, spanCoeff_comm n k q σ F a b]

end Catalogue.NortonAlgebrasGrassmannGraphs
