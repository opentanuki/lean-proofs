import Catalogue.Properties.Support.UnprovedFoundationsUnitary
import Catalogue.CompactSymplecticGroups

/-! The compact symplectic group `Sp(n)` is reductive.

The real algebraic group `Sp(n)` consists of the orthogonal matrices of degree `4n` commuting with
the block right multiplications by the quaternions `i` and `j`, the real forms of the quaternionic
`n × n` matrices `Q` with `Q* Q = 1`. Over a field `K` containing `ℝ` and a square root `ι` of `-1`,
the quaternions become `2 × 2` matrices through
`ε(a + bi + cj + dk) := [[a + ιb, c + ιd], [-c + ιd, a - ιb]]`, a ring isomorphism carrying the
conjugate `q̄` to `J ε(q)ᵀ J⁻¹` with `J := [[0, 1], [-1, 0]]`. Applied to the entries of `Q`, it
identifies the points of `Sp(n)` over `K` with the symplectic group of the block diagonal form
`𝕁 := diag(J, …, J)` of degree `2n`.

* `rho`: the homomorphism `g ↦ ε(Q)` from the points of `Sp(n)` over `K` to `GL_{2n}(K)`, injective
  (`rho_injective`), whose image contains every matrix `T` with `Tᵀ 𝕁 T = 𝕁`
  (`exists_rho_eq`), in particular the symplectic transvections.
* `isReductiveAlgGroup_compactSymplectic`: `Sp(n)` is reductive, since the symplectic transvections
  leave no subspace of `K^{2n}` invariant other than `0` and `K^{2n}`, so by Kolchin's theorem every
  unipotent normal subgroup acts trivially. -/

namespace Catalogue.Properties.CompactSymplecticGroupsReductive

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix Quaternion

/-! ### Quaternions as `2 × 2` matrices -/

section Eps

variable {S : Type*} [CommRing S] (ι : S)

/-- The matrix `[[a + ιb, c + ιd], [-c + ιd, a - ιb]]` of the quaternion `a + bi + cj + dk`. -/
def epsMatrix (q : ℍ[S]) : Matrix (Fin 2) (Fin 2) S :=
  !![q.re + ι * q.imI, q.imJ + ι * q.imK; -q.imJ + ι * q.imK, q.re - ι * q.imI]

variable (hι : ι * ι = -1)

/-- The ring homomorphism `ε : ℍ[S] → M_2(S)` for an element `ι` with `ι² = -1`. -/
def eps : ℍ[S] →+* Matrix (Fin 2) (Fin 2) S where
  toFun := epsMatrix ι
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [epsMatrix]
  map_mul' p q := by
    have h2 : ι ^ 2 = -1 := by rw [sq, hι]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [epsMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [h2] <;>
      ring_nf
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [epsMatrix]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [epsMatrix] <;> ring

theorem eps_apply (q : ℍ[S]) : eps ι hι q = epsMatrix ι q := rfl

variable (S) in
/-- The matrix `J := [[0, 1], [-1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) S := !![0, 1; -1, 0]

/-- The conjugate of a quaternion goes to `J ε(q)ᵀ J⁻¹`, with `J⁻¹ = -J`. -/
theorem eps_star (q : ℍ[S]) : eps ι hι (star q) = J2 S * (eps ι hι q)ᵀ * -J2 S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eps_apply, epsMatrix, J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct] <;> ring

theorem J2_mul_neg_J2 : J2 S * -J2 S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2]

end Eps

section EpsField

variable {K : Type*} [Field K] (ι : K) (hι : ι * ι = -1) (h2 : (2 : K) ≠ 0)

include hι in
theorem iota_ne_zero : ι ≠ 0 := fun h => by
  rw [h, mul_zero] at hι
  exact one_ne_zero (neg_eq_zero.mp hι.symm)

/-- The quaternion with `ε`-matrix `P`, when `2 ≠ 0`. -/
def epsInv (P : Matrix (Fin 2) (Fin 2) K) : ℍ[K] :=
  ⟨(P 0 0 + P 1 1) / 2, (P 0 0 - P 1 1) / (2 * ι), (P 0 1 - P 1 0) / 2, (P 0 1 + P 1 0) / (2 * ι)⟩

include hι h2 in
theorem eps_epsInv (P : Matrix (Fin 2) (Fin 2) K) : eps ι hι (epsInv ι P) = P := by
  have hι0 := iota_ne_zero ι hι
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eps_apply, epsMatrix, epsInv] <;> field_simp <;> ring

include h2 in
theorem eps_injective : Function.Injective (eps ι hι) := by
  intro p q h
  have hι0 := iota_ne_zero ι hι
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [eps_apply, epsMatrix] at e00 e01 e10 e11
  have hre : 2 * (p.re - q.re) = 0 := by linear_combination e00 + e11
  have hI : (2 * ι) * (p.imI - q.imI) = 0 := by linear_combination e00 - e11
  have hJ : 2 * (p.imJ - q.imJ) = 0 := by linear_combination e01 - e10
  have hK : (2 * ι) * (p.imK - q.imK) = 0 := by linear_combination e01 + e10
  have h2ι : 2 * ι ≠ 0 := mul_ne_zero h2 hι0
  exact QuaternionAlgebra.ext (sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_left h2))
    (sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left h2ι))
    (sub_eq_zero.mp ((mul_eq_zero.mp hJ).resolve_left h2))
    (sub_eq_zero.mp ((mul_eq_zero.mp hK).resolve_left h2ι))

end EpsField

/-! ### Matrices of `2 × 2` blocks -/

section Blocks

variable (n : ℕ) (S : Type*) [CommRing S]

/-- The ring isomorphism from `n × n` matrices of `2 × 2` blocks to matrices of degree `n * 2`,
with the index `(i, a)` at `finProdFinEquiv (i, a)`. -/
def blockEquiv : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) S) ≃+*
    Matrix (Fin (n * 2)) (Fin (n * 2)) S :=
  (compRingEquiv (Fin n) (Fin 2) S).trans (reindexRingEquiv S finProdFinEquiv)

variable {n S}

theorem blockEquiv_transpose (N : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) S)) :
    (blockEquiv n S N)ᵀ = blockEquiv n S (Nᵀ.map (·ᵀ)) := rfl

variable (n S)

/-- The block diagonal form `𝕁 := diag(J, …, J)` of degree `n * 2`. -/
def formJ : Matrix (Fin (n * 2)) (Fin (n * 2)) S :=
  blockEquiv n S (Matrix.diagonal fun _ => J2 S)

/-- The block diagonal matrix `diag(E, …, E)` with `E := [[0, 1], [0, 0]]`, with `A - Aᵀ = 𝕁`. -/
def formA : Matrix (Fin (n * 2)) (Fin (n * 2)) S :=
  blockEquiv n S (Matrix.diagonal fun _ => !![0, 1; 0, 0])

theorem formA_sub_transpose : formA n S - (formA n S)ᵀ = formJ n S := by
  rw [formA, formJ, blockEquiv_transpose, Matrix.diagonal_transpose,
    Matrix.diagonal_map (by simp), ← map_sub, Matrix.diagonal_sub]
  congr 2
  funext _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2]

theorem formJ_mul_neg : formJ n S * -formJ n S = 1 := by
  rw [formJ, ← map_neg, ← map_mul, Matrix.diagonal_neg, Matrix.diagonal_mul_diagonal]
  simp only [J2_mul_neg_J2, Matrix.diagonal_one, map_one]

theorem isUnit_det_formJ : IsUnit (formJ n S).det := by
  have := congrArg Matrix.det (formJ_mul_neg n S)
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ this

end Blocks

/-! ### Quaternionic matrices as matrices of degree `2n` -/

section Phi

variable {n : ℕ} {S : Type*} [CommRing S] (ι : S) (hι : ι * ι = -1)

/-- The ring homomorphism `Φ : M_n(ℍ[S]) → M_{2n}(S)` applying `ε` to every entry. -/
def phi : Matrix (Fin n) (Fin n) ℍ[S] →+* Matrix (Fin (n * 2)) (Fin (n * 2)) S :=
  (blockEquiv n S).toRingHom.comp (eps ι hι).mapMatrix

theorem phi_apply (Q : Matrix (Fin n) (Fin n) ℍ[S]) :
    phi ι hι Q = blockEquiv n S ((eps ι hι).mapMatrix Q) := rfl

/-- `Φ(Q*) = 𝕁 Φ(Q)ᵀ 𝕁⁻¹`, with `𝕁⁻¹ = -𝕁`. -/
theorem phi_star (Q : Matrix (Fin n) (Fin n) ℍ[S]) :
    phi ι hι (star Q) = formJ n S * (phi ι hι Q)ᵀ * -formJ n S := by
  have hb : (eps ι hι).mapMatrix (star Q) = (Matrix.diagonal fun _ => J2 S) *
      ((eps ι hι).mapMatrix Q)ᵀ.map (·ᵀ) * Matrix.diagonal fun _ => -J2 S := by
    ext1 i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.star_apply, Matrix.transpose_apply]
    exact eps_star ι hι (Q j i)
  rw [phi_apply, hb, map_mul, map_mul, ← blockEquiv_transpose, ← Matrix.diagonal_neg, map_neg]
  rfl

variable {K : Type*} [Field K] (ι : K) (hι : ι * ι = -1) (h2 : (2 : K) ≠ 0)

include h2 in
theorem phi_injective : Function.Injective (phi (n := n) ι hι) := by
  intro P Q h
  rw [phi_apply, phi_apply] at h
  have h' := (blockEquiv n K).injective h
  exact Matrix.ext fun i j => eps_injective ι hι h2 (congrFun (congrFun h' i) j)

include h2 in
theorem phi_surjective : Function.Surjective (phi (n := n) ι hι) := by
  intro P
  refine ⟨((blockEquiv n K).symm P).map (epsInv ι), ?_⟩
  rw [phi_apply, RingHom.mapMatrix_apply, Matrix.map_map]
  have : (eps ι hι ∘ epsInv ι) = id := funext (eps_epsInv ι hι h2)
  rw [this, Matrix.map_id, RingEquiv.apply_symm_apply]

end Phi

/-! ### The quaternionic matrix of a real form -/

section QPart

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The quaternionic matrix read off from the first columns of the `4 × 4` blocks of a matrix of
degree `n * 4`. -/
def qPart (M : Matrix (Fin (n * 4)) (Fin (n * 4)) R) : Matrix (Fin n) (Fin n) ℍ[R] :=
  Matrix.of fun i j =>
    ⟨M (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0)),
      M (finProdFinEquiv (i, 1)) (finProdFinEquiv (j, 0)),
      M (finProdFinEquiv (i, 2)) (finProdFinEquiv (j, 0)),
      M (finProdFinEquiv (i, 3)) (finProdFinEquiv (j, 0))⟩

theorem qPart_quaternionRealForm (Q : Matrix (Fin n) (Fin n) ℍ[R]) :
    qPart (quaternionRealForm n Q) = Q := by
  refine Matrix.ext fun i j => QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [qPart, quaternionRealForm_apply, quaternionLeftMatrix]

theorem quaternionRealForm_qPart {M : Matrix (Fin (n * 4)) (Fin (n * 4)) R}
    (hi : M * quaternionRightBlock n (quaternionRightI R) =
      quaternionRightBlock n (quaternionRightI R) * M)
    (hj : M * quaternionRightBlock n (quaternionRightJ R) =
      quaternionRightBlock n (quaternionRightJ R) * M) :
    quaternionRealForm n (qPart M) = M := by
  obtain ⟨Q, rfl⟩ := exists_quaternionRealForm M hi hj
  rw [qPart_quaternionRealForm]

theorem qPart_one : qPart (1 : Matrix (Fin (n * 4)) (Fin (n * 4)) R) = 1 := by
  rw [← map_one (quaternionRealForm (R := R) n), qPart_quaternionRealForm]

/-- Left multiplications by quaternions commute with the right multiplication by `i`. -/
theorem quaternionLeftMatrix_mul_rightI (q : ℍ[R]) :
    quaternionLeftMatrix q * quaternionRightI R = quaternionRightI R * quaternionLeftMatrix q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionLeftMatrix, quaternionRightI, Matrix.mul_apply, Fin.sum_univ_four]

/-- Left multiplications by quaternions commute with the right multiplication by `j`. -/
theorem quaternionLeftMatrix_mul_rightJ (q : ℍ[R]) :
    quaternionLeftMatrix q * quaternionRightJ R = quaternionRightJ R * quaternionLeftMatrix q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionLeftMatrix, quaternionRightJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- Real forms of quaternionic matrices commute with the block right multiplication by a matrix
`P` that commutes with every left multiplication. -/
theorem quaternionRealForm_mul_rightBlock (Q : Matrix (Fin n) (Fin n) ℍ[R])
    (P : Matrix (Fin 4) (Fin 4) R)
    (hP : ∀ q : ℍ[R], quaternionLeftMatrix q * P = P * quaternionLeftMatrix q) :
    quaternionRealForm n Q * quaternionRightBlock n P =
      quaternionRightBlock n P * quaternionRealForm n Q := by
  have e1 : quaternionRealForm n Q = reindexRingEquiv R finProdFinEquiv
      (compRingEquiv (Fin n) (Fin 4) R (quaternionLeftHom.mapMatrix Q)) := rfl
  rw [e1, quaternionRightBlock, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 2
  ext1 i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact hP (Q i j)

end QPart

/-! ### The points of `Sp(n)` over a field with a square root of `-1` -/

section Rho

variable {n : ℕ} {K : Type} [Field K] [Algebra ℝ K]

theorem quaternionRealForm_qPart_point {g : GL (Fin (n * 4)) K}
    (hg : g ∈ (compactSymplectic.{0} n).points K) : quaternionRealForm n (qPart g.val) = g.val := by
  obtain ⟨-, hi, hj⟩ := (mem_points_compactSymplectic K g).mp hg
  exact quaternionRealForm_qPart hi hj

theorem qPart_mul_point {g h : GL (Fin (n * 4)) K} (hg : g ∈ (compactSymplectic.{0} n).points K)
    (hh : h ∈ (compactSymplectic.{0} n).points K) :
    qPart (g * h).val = qPart g.val * qPart h.val := by
  rw [Units.val_mul, ← quaternionRealForm_qPart_point hg, ← quaternionRealForm_qPart_point hh,
    ← map_mul, qPart_quaternionRealForm, qPart_quaternionRealForm, qPart_quaternionRealForm]

variable (ι : K) (hι : ι * ι = -1)

/-- The homomorphism `g ↦ Φ(Q)` from the points of `Sp(n)` over `K` to `GL_{2n}(K)`, where `Q` is
the quaternionic matrix with real form `g`. -/
noncomputable def rho : (compactSymplectic.{0} n).points K →* GL (Fin (n * 2)) K where
  toFun g :=
    ⟨phi ι hι (qPart (g : GL (Fin (n * 4)) K).val), phi ι hι (qPart (g⁻¹ : GL (Fin (n * 4)) K).val),
      by rw [← map_mul, ← qPart_mul_point g.property (inv_mem g.property), mul_inv_cancel,
        Units.val_one, qPart_one, map_one],
      by rw [← map_mul, ← qPart_mul_point (inv_mem g.property) g.property, inv_mul_cancel,
        Units.val_one, qPart_one, map_one]⟩
  map_one' := Units.ext (by
    change phi ι hι (qPart (1 : GL (Fin (n * 4)) K).val) = 1
    rw [Units.val_one, qPart_one, map_one])
  map_mul' g h := Units.ext (by
    change phi ι hι (qPart ((g : GL (Fin (n * 4)) K) * h).val) =
      phi ι hι (qPart (g : GL (Fin (n * 4)) K).val) * phi ι hι (qPart (h : GL (Fin (n * 4)) K).val)
    rw [qPart_mul_point g.property h.property, map_mul])

theorem rho_val (g : (compactSymplectic.{0} n).points K) :
    ((rho ι hι g : GL (Fin (n * 2)) K) : Matrix (Fin (n * 2)) (Fin (n * 2)) K) =
      phi ι hι (qPart (g : GL (Fin (n * 4)) K).val) := rfl

variable (h2 : (2 : K) ≠ 0)

include h2 in
theorem rho_injective : Function.Injective (rho (n := n) ι hι) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : phi ι hι (qPart (g : GL (Fin (n * 4)) K).val) = phi ι hι 1 := by
    rw [map_one, ← rho_val, hg, Units.val_one]
  have hq := phi_injective ι hι h2 h1
  refine Subtype.ext (Units.ext ?_)
  rw [← quaternionRealForm_qPart_point g.property, hq, map_one]
  rfl

include h2 in
/-- Every invertible matrix `T` with `Tᵀ 𝕁 T = 𝕁` is `ρ(g)` for a point `g` of `Sp(n)` over `K`. -/
theorem exists_rho_eq (T : GL (Fin (n * 2)) K) (hT : T.valᵀ * formJ n K * T.val = formJ n K) :
    ∃ g, rho ι hι g = T := by
  obtain ⟨Q, hQ⟩ := phi_surjective (n := n) ι hι h2 T.val
  have hQQ : star Q * Q = 1 := by
    apply phi_injective ι hι h2
    rw [map_mul, phi_star, hQ, map_one]
    calc formJ n K * T.valᵀ * -formJ n K * T.val
        = -(formJ n K * (T.valᵀ * formJ n K * T.val)) := by noncomm_ring
      _ = 1 := by rw [hT, ← mul_neg, formJ_mul_neg]
  have h1 : quaternionRealForm n (star Q) * quaternionRealForm n Q = 1 := by
    rw [← map_mul, hQQ, map_one]
  let g : GL (Fin (n * 4)) K :=
    ⟨quaternionRealForm n Q, quaternionRealForm n (star Q), mul_eq_one_comm.mp h1, h1⟩
  have hg : g ∈ (compactSymplectic.{0} n).points K := by
    refine (mem_points_compactSymplectic K g).mpr ⟨?_, ?_, ?_⟩
    · change (quaternionRealForm n Q)ᵀ * quaternionRealForm n Q = 1
      rw [← quaternionRealForm_star, h1]
    · exact quaternionRealForm_mul_rightBlock Q _ quaternionLeftMatrix_mul_rightI
    · exact quaternionRealForm_mul_rightBlock Q _ quaternionLeftMatrix_mul_rightJ
  refine ⟨⟨g, hg⟩, Units.ext ?_⟩
  rw [rho_val]
  change phi ι hι (qPart (quaternionRealForm n Q)) = T.val
  rw [qPart_quaternionRealForm, hQ]

/-- Let `h` be a point of `Sp(n)` over `K` with `h - 1` nilpotent. Then `ρ(h) - 1` is
nilpotent. -/
theorem isNilpotent_rho_sub_one (h : (compactSymplectic.{0} n).points K)
    (hU : IsNilpotent ((h : GL (Fin (n * 4)) K).val - 1)) :
    IsNilpotent ((rho ι hι h : Matrix (Fin (n * 2)) (Fin (n * 2)) K) - 1) := by
  obtain ⟨k, hk⟩ := hU
  refine ⟨k, ?_⟩
  have e : (h : GL (Fin (n * 4)) K).val - 1 =
      quaternionRealForm n (qPart (h : GL (Fin (n * 4)) K).val - 1) := by
    rw [map_sub, map_one, quaternionRealForm_qPart_point h.property]
  have hq : (qPart (h : GL (Fin (n * 4)) K).val - 1) ^ k = 0 := by
    apply quaternionRealForm_injective (R := K) (n := n)
    rw [map_pow, ← e, hk, map_zero]
  rw [rho_val, ← map_one (phi ι hι), ← map_sub, ← map_pow, hq, map_zero]

end Rho

/-! ### `Sp(n)` is reductive -/

/-- The compact symplectic group `Sp(n)` is reductive: over an algebraically closed field `K`
containing `ℝ`, its points form a group isomorphic by `g ↦ Φ(Q)` to a group of matrices of degree
`2n` containing the symplectic transvections of `𝕁`, which leave no subspace of `K^{2n}` invariant
other than `0` and `K^{2n}`, so by Kolchin's theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup_compactSymplectic (n : ℕ) :
    IsReductiveAlgGroup (compactSymplectic.{0} n) := by
  intro K _ _ _ H hN _ _ hU
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_algebra (F := ℝ) two_ne_zero
  obtain ⟨ι, hι⟩ := exists_sqrt_neg_one K
  have hle : ∀ h ∈ H.points K, h ∈ (compactSymplectic.{0} n).points K := fun h hh =>
    (mem_points_baseChange _ K h).mp ((hN K).1 hh)
  let H' : Subgroup ((compactSymplectic.{0} n).points K) := (H.points K).subgroupOf _
  have key := map_eq_one_of_normal_unipotent (rho ι hι) H'
    (fun g h hh => by
      change ((g * h * g⁻¹ : (compactSymplectic.{0} n).points K) : GL (Fin (n * 4)) K) ∈
        H.points K
      exact (hN K).2 g ((mem_points_baseChange _ K _).mpr g.property) h hh)
    (fun h hh => isNilpotent_rho_sub_one ι hι h (hU K _ hh))
    (fun W hW => by
      have hJ : IsUnit (formA n K - (formA n K)ᵀ).det := by
        rw [formA_sub_transpose]
        exact isUnit_det_formJ n K
      refine eq_bot_or_eq_top_of_sympTransvections (formA n K) hJ W fun u v hv => ?_
      obtain ⟨hs, hr, hl⟩ := sympTransvection_spec (formA n K) u
      obtain ⟨g, hg⟩ := exists_rho_eq ι hι h2 ⟨_, _, hr, hl⟩ (by
        rw [← formA_sub_transpose]
        exact hs)
      have := hW g v hv
      rwa [hg] at this)
  refine eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr ?_
  have h1 := key ⟨h, hle h hh⟩ hh
  have := rho_injective ι hι h2 (h1.trans (map_one _).symm)
  exact congrArg Subtype.val this

/-- The compact symplectic group `Sp(n)` is reductive as an algebraic group over `ℝ`. -/
theorem isReductiveAlgGroup_compactSymplecticGroups (n : ℕ) :
    IsReductiveAlgGroup (Catalogue.CompactSymplecticGroups.{0} n) :=
  isReductiveAlgGroup_compactSymplectic n

end Catalogue.Properties.CompactSymplecticGroupsReductive
