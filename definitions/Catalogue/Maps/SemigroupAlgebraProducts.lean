import Catalogue.ReesMatrixSemigroupAlgebras
import Catalogue.BrandtSemigroupAlgebras
import Catalogue.SemilatticeAlgebras
import Catalogue.InverseSemigroupAlgebras
import Catalogue.DihedralQuandleAlgebras

/-! The products of the algebras of semigroups and quandles: M002256 (Rees matrix semigroup algebra
multiplication), M002257 (Brandt semigroup algebra multiplication), M002258 (Semilattice algebra
multiplication), M002259 (Inverse semigroup algebra multiplication), and M002260 (Dihedral quandle
algebra multiplication), each the bilinear extension of the operation of the structure. -/

namespace Catalogue

open OpenTanuki Structures

/-- The multiplication of the Rees matrix semigroup algebra, the bilinear map `(x, y) ↦ xy` with
`[(i, g, λ)][(j, h, μ)] = [(i, g p_{λ j} h, μ)]`. -/
noncomputable def reesMatrixSemigroupAlgebraMultiplication (G : Type*) [Group G] [Fintype G] (m n : ℕ)
    (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] :
    ReesMatrixSemigroupAlgebras G m n P R →ₗ[R] ReesMatrixSemigroupAlgebras G m n P R →ₗ[R]
      ReesMatrixSemigroupAlgebras G m n P R :=
  LinearMap.mul R (ReesMatrixSemigroupAlgebras G m n P R)

/-- The multiplication of the Brandt semigroup algebra `R[B(G, n)]`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def brandtSemigroupAlgebraMultiplication (G : Type*) [Group G] [Fintype G] (n : ℕ)
    (R : Type*) [CommRing R] :
    BrandtSemigroupAlgebras G n R →ₗ[R] BrandtSemigroupAlgebras G n R →ₗ[R] BrandtSemigroupAlgebras G n R :=
  LinearMap.mul R (BrandtSemigroupAlgebras G n R)

/-- The multiplication of the semilattice algebra `R[S]`, the bilinear map with `[x][y] = [x ∧ y]`. -/
noncomputable def semilatticeAlgebraMultiplication (S : Type*) [SemilatticeInf S] [Finite S]
    (R : Type*) [CommRing R] :
    SemilatticeAlgebras S R →ₗ[R] SemilatticeAlgebras S R →ₗ[R] SemilatticeAlgebras S R :=
  LinearMap.mul R (SemilatticeAlgebras S R)

/-- The multiplication of the algebra `R[S]` of a finite inverse semigroup, the bilinear map
`(x, y) ↦ xy`. -/
noncomputable def inverseSemigroupAlgebraMultiplication (S : Type*) [Semigroup S] [Finite S]
    (h : IsInverseSemigroup S) (R : Type*) [CommRing R] :
    InverseSemigroupAlgebras S h R →ₗ[R] InverseSemigroupAlgebras S h R →ₗ[R] InverseSemigroupAlgebras S h R :=
  LinearMap.mul R (InverseSemigroupAlgebras S h R)

/-- The multiplication of the dihedral quandle algebra `F[Dih_n]`, the bilinear map with
`e_x e_y = e_{2y - x}`. -/
noncomputable def dihedralQuandleAlgebraMultiplication (n : ℕ) (F : Type*) [Field F] :
    DihedralQuandleAlgebras n F →ₗ[F] DihedralQuandleAlgebras n F →ₗ[F] DihedralQuandleAlgebras n F :=
  LinearMap.mul F (DihedralQuandleAlgebras n F)

end Catalogue
