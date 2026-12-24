import OpenTanuki.AlgebraicGroups.Unitary

/-! The compact symplectic groups and their maps: O000864 (Compact symplectic groups), M002829
(Compact symplectic group multiplication), and M002830 (Compact symplectic group inverse).

The compact symplectic group `Sp(n)` is the real algebraic group of the orthogonal `4n × 4n`
matrices commuting with the block right multiplications by the quaternions `i` and `j`, the real
forms of the quaternionic matrices `Q` with `Q* Q = 1` (the framework's
`MatrixAlgGroup.compactSymplectic n`). A point is stored by its coordinates in the matrix algebra
`M_n(ℍ)`: the entries of `Q_0`, `Q_1`, `Q_2`, and `Q_3` in `Q = Q_0 + Q_1 i + Q_2 j + Q_3 k`, each in
row-major order, the coordinate of component `s` at entry `(u, v)` having the index
`finProdFinEquiv (s, finProdFinEquiv (u, v))`. The maps are written over a commutative ring `R`;
the record's base ring is `ℝ`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix Quaternion

universe v

/-- The compact symplectic group `Sp(n)`, the real algebraic group whose points over a commutative
`ℝ`-algebra `S` are the real forms of the quaternionic `n × n` matrices `Q` over `S` with
`Q* Q = 1`. -/
noncomputable abbrev CompactSymplecticGroups (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n * 4) :=
  MatrixAlgGroup.compactSymplectic.{v} n

/-- The coordinate index of the component `s` of the entry `(u, v)` of a quaternionic matrix. -/
def LieGroups.quaternionIndex (n : ℕ) (s : Fin 4) (u v : Fin n) : Fin (4 * (n * n)) :=
  finProdFinEquiv (s, finProdFinEquiv (u, v))

/-- The component `s` of a quaternion in the basis `1, i, j, k`. -/
def LieGroups.quaternionComponent {S : Type*} [CommRing S] (q : ℍ[S]) : Fin 4 → S :=
  ![q.re, q.imI, q.imJ, q.imK]

/-- The product `(PQ)_uv := ∑_w P_uw Q_wv` of quaternionic matrices, each stored by its coordinates
in `M_n(ℍ)`, on the coordinates of `P` followed by those of `Q`. -/
noncomputable def compactSymplecticGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (4 * (n * n)) → MvPolynomial (Fin (4 * (n * n) + 4 * (n * n))) R :=
  let x : Fin (4 * (n * n) + 4 * (n * n)) → MvPolynomial (Fin (4 * (n * n) + 4 * (n * n))) R := X
  let P : Matrix (Fin n) (Fin n) ℍ[MvPolynomial (Fin (4 * (n * n) + 4 * (n * n))) R] :=
    Matrix.of fun u v => ⟨x (Fin.castAdd _ (LieGroups.quaternionIndex n 0 u v)),
      x (Fin.castAdd _ (LieGroups.quaternionIndex n 1 u v)),
      x (Fin.castAdd _ (LieGroups.quaternionIndex n 2 u v)),
      x (Fin.castAdd _ (LieGroups.quaternionIndex n 3 u v))⟩
  let Q : Matrix (Fin n) (Fin n) ℍ[MvPolynomial (Fin (4 * (n * n) + 4 * (n * n))) R] :=
    Matrix.of fun u v => ⟨x (Fin.natAdd _ (LieGroups.quaternionIndex n 0 u v)),
      x (Fin.natAdd _ (LieGroups.quaternionIndex n 1 u v)),
      x (Fin.natAdd _ (LieGroups.quaternionIndex n 2 u v)),
      x (Fin.natAdd _ (LieGroups.quaternionIndex n 3 u v))⟩
  fun k =>
    let s := (finProdFinEquiv.symm k).1
    let uv := finProdFinEquiv.symm (finProdFinEquiv.symm k).2
    LieGroups.quaternionComponent ((P * Q) uv.1 uv.2) s

/-- The real form of size `4n × 4n` of the quaternionic matrix with the coordinates `w` in `M_n(ℍ)`
(the framework's `MatrixAlgGroup.quaternionRealForm`): the point of `CompactSymplecticGroups n` that
the maps of this module store by `w`. -/
noncomputable def CompactSymplecticGroups.point {S : Type*} [CommRing S] {n : ℕ}
    (w : Fin (4 * (n * n)) → S) : Matrix (Fin (n * 4)) (Fin (n * 4)) S :=
  MatrixAlgGroup.quaternionRealForm n (Matrix.of fun u v =>
    (⟨w (LieGroups.quaternionIndex n 0 u v), w (LieGroups.quaternionIndex n 1 u v),
      w (LieGroups.quaternionIndex n 2 u v), w (LieGroups.quaternionIndex n 3 u v)⟩ : ℍ[S]))

/-- The sign of component `s` in the conjugate of a quaternion: `1` for the real part and `-1`
for the parts at `i`, `j`, and `k`. -/
def LieGroups.conjugateSign {R : Type*} [CommRing R] (s : Fin 4) : R :=
  if s = 0 then 1 else -1

/-- The inverse in `Sp(n)`, the conjugate transpose `Q ↦ Q*`, as the linear map that sends the
coordinate of component `s` at entry `(v, u)` to that at entry `(u, v)`, with the sign of `s`. -/
def compactSymplecticGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (4 * (n * n)) → R) →ₗ[R] (Fin (4 * (n * n)) → R) where
  toFun w k :=
    let s := (finProdFinEquiv.symm k).1
    let uv := finProdFinEquiv.symm (finProdFinEquiv.symm k).2
    LieGroups.conjugateSign s * w (LieGroups.quaternionIndex n s uv.2 uv.1)
  map_add' w w' := by funext k; simp [mul_add]
  map_smul' c w := by funext k; simp [mul_left_comm]

end Catalogue
