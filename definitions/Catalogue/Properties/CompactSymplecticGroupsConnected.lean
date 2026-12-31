import Catalogue.Properties.CompactSymplecticGroupsReductive
import Catalogue.Properties.UnitaryGroupsConnected
import Catalogue.Properties.SymplecticGroupsConnected

/-! The compact symplectic group `Sp(n)` is connected.

Over a commutative `ℂ`-algebra `S`, with `ι` the image of `i`, the quaternions become `2 × 2`
matrices through `ε(a + bi + cj + dk) := [[a + ιb, c + ιd], [-c + ιd, a - ιb]]`, a ring
homomorphism with inverse `P ↦ ((P₀₀ + P₁₁)/2, (P₀₀ - P₁₁)/(2ι), (P₀₁ - P₁₀)/2, (P₀₁ + P₁₀)/(2ι))`.
Applied to the entries of quaternionic matrices, `ε` identifies the points of `Sp(n)` over `S` with
the symplectic group of the block diagonal form `𝕁 := diag(J, …, J)`, `J := [[0, 1], [-1, 0]]`, and
a permutation of the basis carries `𝕁` to the standard symplectic form.

* `isDomain_coordinateRing_compactSymplecticC`: the coordinate ring of `Sp(n)_ℂ` is an integral
  domain. The quaternionic matrix of the universal point of `Sp_{2n}` over `ℂ` gives a point of
  `Sp(n)_ℂ` over the coordinate ring of `Sp_{2n}`, an integral domain, and the evaluation of that
  coordinate ring at the matrix `ε(Q)` of the universal point `Q` of `Sp(n)_ℂ` is a retraction.
* `isConnectedAlgGroup_compactSymplecticGroups`: `Sp(n)` is connected, since its coordinate ring
  embeds into that of `Sp(n)_ℂ`. -/

namespace Catalogue.Properties.CompactSymplecticGroupsConnected

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix Quaternion
open Catalogue.Properties.CompactSymplecticGroupsReductive
open Catalogue.Properties.UnitaryGroupsConnected
open Catalogue.Properties.SymplecticGroupsConnected

/-! ### Quaternions as `2 × 2` matrices over a `ℂ`-algebra -/

section EpsRing

variable {S : Type*} [CommRing S] [Algebra ℂ S]

/-- The quaternion with `ε`-matrix `P` over a `ℂ`-algebra. -/
noncomputable def epsInvC (P : Matrix (Fin 2) (Fin 2) S) : ℍ[S] :=
  ⟨half S * (P 0 0 + P 1 1), halfI S * (P 0 0 - P 1 1), half S * (P 0 1 - P 1 0),
    halfI S * (P 0 1 + P 1 0)⟩

theorem eps_epsInvC (P : Matrix (Fin 2) (Fin 2) S) :
    eps (iota S) (iota_mul_iota S) (epsInvC P) = P := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [eps_apply, epsMatrix, epsInvC]
    simp
    linear_combination (P 0 0 - P 1 1) * iota_mul_halfI S + P 0 0 * half_mul_two S
  · simp only [eps_apply, epsMatrix, epsInvC]
    simp
    linear_combination (P 0 1 + P 1 0) * iota_mul_halfI S + P 0 1 * half_mul_two S
  · simp only [eps_apply, epsMatrix, epsInvC]
    simp
    linear_combination (P 0 1 + P 1 0) * iota_mul_halfI S + P 1 0 * half_mul_two S
  · simp only [eps_apply, epsMatrix, epsInvC]
    simp
    linear_combination -(P 0 0 - P 1 1) * iota_mul_halfI S + P 1 1 * half_mul_two S

theorem epsInvC_eps (q : ℍ[S]) : epsInvC (eps (iota S) (iota_mul_iota S) q) = q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · simp [eps_apply, epsMatrix, epsInvC]
    linear_combination q.re * half_mul_two S
  · simp [eps_apply, epsMatrix, epsInvC]
    linear_combination 2 * q.imI * iota_mul_halfI S + q.imI * half_mul_two S
  · simp [eps_apply, epsMatrix, epsInvC]
    linear_combination q.imJ * half_mul_two S
  · simp [eps_apply, epsMatrix, epsInvC]
    linear_combination 2 * q.imK * iota_mul_halfI S + q.imK * half_mul_two S

variable {n : ℕ}

/-- The inverse `Φ⁻¹` of `Φ` over a `ℂ`-algebra. -/
noncomputable def phiInv (P : Matrix (Fin (n * 2)) (Fin (n * 2)) S) :
    Matrix (Fin n) (Fin n) ℍ[S] :=
  ((blockEquiv n S).symm P).map epsInvC

theorem phi_phiInv (P : Matrix (Fin (n * 2)) (Fin (n * 2)) S) :
    phi (iota S) (iota_mul_iota S) (phiInv P) = P := by
  rw [phi_apply, RingHom.mapMatrix_apply, phiInv, Matrix.map_map]
  have : (eps (iota S) (iota_mul_iota S) ∘ epsInvC) = id := funext eps_epsInvC
  rw [this, Matrix.map_id, RingEquiv.apply_symm_apply]

theorem phiInv_phi (Q : Matrix (Fin n) (Fin n) ℍ[S]) :
    phiInv (phi (iota S) (iota_mul_iota S) Q) = Q := by
  rw [phiInv, phi_apply, RingEquiv.symm_apply_apply, RingHom.mapMatrix_apply, Matrix.map_map]
  have : (epsInvC ∘ eps (iota S) (iota_mul_iota S)) = id := funext epsInvC_eps
  rw [this, Matrix.map_id]

variable {T : Type*} [CommRing T] [Algebra ℂ T]

/-- The quaternion with the images of the coordinates under a homomorphism `f`. -/
def qmap (f : S →ₐ[ℂ] T) (q : ℍ[S]) : ℍ[T] := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩

theorem map_phiInv (f : S →ₐ[ℂ] T) (P : Matrix (Fin (n * 2)) (Fin (n * 2)) S) :
    (phiInv P).map (qmap f) = phiInv (P.map f) := by
  refine Matrix.ext fun i j => QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [phiInv, qmap, epsInvC, blockEquiv, half, halfI, AlgHom.commutes]

theorem map_quaternionRealForm (f : S →ₐ[ℂ] T) (Q : Matrix (Fin n) (Fin n) ℍ[S]) :
    (quaternionRealForm n Q).map f = quaternionRealForm n (Q.map (qmap f)) := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.map_apply, quaternionRealForm_apply, quaternionRealForm_apply]
  fin_cases a <;> fin_cases b <;> simp [quaternionLeftMatrix, qmap]

end EpsRing

/-! ### The standard symplectic form and `diag(J, …, J)` -/

section Permutation

variable (n : ℕ)

/-- The bijection `(i, 0) ↦ inr i`, `(i, 1) ↦ inl i`. -/
def swapE : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 = 0 then Sum.inr p.1 else Sum.inl p.1
  invFun s := Sum.elim (fun i => (i, 1)) (fun i => (i, 0)) s
  left_inv p := by
    rcases p with ⟨i, a⟩
    fin_cases a <;> simp
  right_inv s := by
    rcases s with i | i <;> simp

/-- The index `finProdFinEquiv (i, a)` of degree `n * 2` sent to `inr i` for `a = 0` and to `inl i`
for `a = 1`. -/
def toPair : Fin (n * 2) ≃ Fin n ⊕ Fin n := finProdFinEquiv.symm.trans (swapE n)

variable (S : Type*) [CommRing S]

/-- The ring isomorphism of matrices given by the permutation `toPair`. -/
def Dq : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S ≃+* Matrix (Fin (n * 2)) (Fin (n * 2)) S :=
  reindexRingEquiv S (toPair n).symm

variable {n S}

theorem Dq_apply (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) (x y : Fin (n * 2)) :
    Dq n S N x y = N (toPair n x) (toPair n y) := rfl

theorem Dq_transpose (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) :
    (Dq n S N)ᵀ = Dq n S Nᵀ := rfl

variable (n S)

/-- The permutation `toPair` carries the standard symplectic form to `diag(J, …, J)`. -/
theorem Dq_J : Dq n S (Matrix.J (Fin n) S) = formJ n S := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Dq_apply]
  have hf : formJ n S (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      (Matrix.diagonal fun _ => J2 S) i j a b := by
    simp [formJ, blockEquiv]
  rw [hf]
  simp only [toPair, Equiv.trans_apply, Equiv.symm_apply_apply]
  by_cases h : i = j
  · subst h
    fin_cases a <;> fin_cases b <;> simp [swapE, Matrix.J, J2]
  · fin_cases a <;> fin_cases b <;> simp [swapE, Matrix.J, J2, h]

end Permutation

/-! ### `Sp(n)` is connected -/

section Connected

variable (n : ℕ)

/-- The base change `Sp(n)_ℂ` of the compact symplectic group to `ℂ`. -/
noncomputable abbrev compactSymplecticC : MatrixAlgGroup.{0, 0} ℂ (n * 4) :=
  (compactSymplectic.{0} n).baseChange ℂ

/-- Let `S` be a commutative ring and let `P` be a matrix of degree `n * 2` over `S` with
`J Pᵀ (-J) P = 1` for `J = diag(J, …, J)`. Then `Pᵀ J P = J`. -/
theorem transpose_mul_formJ_mul {S : Type*} [CommRing S] {P : Matrix (Fin (n * 2)) (Fin (n * 2)) S}
    (h : formJ n S * Pᵀ * -formJ n S * P = 1) : Pᵀ * formJ n S * P = formJ n S := by
  have hJ' : -formJ n S * formJ n S = 1 := by
    rw [Matrix.neg_mul, ← Matrix.mul_neg, formJ_mul_neg]
  calc Pᵀ * formJ n S * P = (-formJ n S * formJ n S) * (Pᵀ * formJ n S * P) := by
        rw [hJ', Matrix.one_mul]
    _ = -formJ n S * -(formJ n S * Pᵀ * -formJ n S * P) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_neg]
    _ = formJ n S := by rw [h, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- The coordinate ring of the base change `Sp(n)_ℂ` is an integral domain: the coordinate ring
of `Sp_{2n}` over `ℂ` is an integral domain, it carries the point `Φ⁻¹` of the universal symplectic
matrix, and its evaluation at `ε(Q)` for the universal point `Q` of `Sp(n)_ℂ` is a retraction. -/
theorem isDomain_coordinateRing_compactSymplecticC :
    IsDomain (compactSymplecticC n).coordinateRing := by
  have := isDomain_symplectic ℂ n
  -- the universal point of `Sp(n)_ℂ` and its quaternionic matrix
  have hu := (mem_points_baseChange (compactSymplectic.{0} n) ℂ
    ((universalPoint (compactSymplecticC n) :
      GL (Fin (n * 4)) (compactSymplecticC n).coordinateRing))).mp
    (universalPoint (compactSymplecticC n)).property
  obtain ⟨huo, hui, huj⟩ := (mem_points_compactSymplectic _ _).mp hu
  simp only [universalPoint_val] at huo hui huj
  set u := universalMatrix (compactSymplecticC n)
  have hqu : quaternionRealForm n (qPart u) = u := quaternionRealForm_qPart hui huj
  have hstar : star (qPart u) * qPart u = 1 := by
    apply quaternionRealForm_injective (R := (compactSymplecticC n).coordinateRing) (n := n)
    rw [map_mul, quaternionRealForm_star, hqu, map_one]
    exact huo
  set P := phi (iota (compactSymplecticC n).coordinateRing)
    (iota_mul_iota (compactSymplecticC n).coordinateRing) (qPart u)
  have hP : Pᵀ * formJ n (compactSymplecticC n).coordinateRing * P =
      formJ n (compactSymplecticC n).coordinateRing := by
    apply transpose_mul_formJ_mul
    have h1 : phi (iota (compactSymplecticC n).coordinateRing)
        (iota_mul_iota (compactSymplecticC n).coordinateRing) (star (qPart u)) * P = 1 := by
      rw [← map_mul, hstar, map_one]
    rwa [phi_star] at h1
  set N := (Dq n (compactSymplecticC n).coordinateRing).symm P
  have hDN : Dq n (compactSymplecticC n).coordinateRing N = P := RingEquiv.apply_symm_apply _ _
  have hN : N ∈ symplecticGroup (Fin n) (compactSymplecticC n).coordinateRing := by
    rw [SymplecticGroup.mem_iff']
    apply (Dq n (compactSymplecticC n).coordinateRing).injective
    rw [map_mul, map_mul, ← Dq_transpose, hDN, Dq_J]
    exact hP
  let hpt : (SpG ℂ n).points (compactSymplecticC n).coordinateRing := spPointOf ℂ n N hN
  -- the point of `Sp(n)_ℂ` over the coordinate ring of `Sp_{2n}`
  set U := universalMatrix (SpG ℂ n)
  set T := Dq n (SpG ℂ n).coordinateRing (toB n U)
  have hT : Tᵀ * formJ n (SpG ℂ n).coordinateRing * T = formJ n (SpG ℂ n).coordinateRing := by
    rw [← Dq_J, Dq_transpose, ← map_mul, ← map_mul,
      SymplecticGroup.mem_iff'.mp (universal_mem ℂ n)]
  set Q := phiInv T
  have hQ : phi (iota (SpG ℂ n).coordinateRing) (iota_mul_iota (SpG ℂ n).coordinateRing) Q = T :=
    phi_phiInv T
  have hQQ : star Q * Q = 1 := by
    have h1 : phi (iota (SpG ℂ n).coordinateRing) (iota_mul_iota (SpG ℂ n).coordinateRing)
        (star Q * Q) =
        phi (iota (SpG ℂ n).coordinateRing) (iota_mul_iota (SpG ℂ n).coordinateRing) 1 := by
      rw [map_mul, phi_star, hQ, map_one]
      calc formJ n (SpG ℂ n).coordinateRing * Tᵀ * -formJ n (SpG ℂ n).coordinateRing * T =
          -(formJ n (SpG ℂ n).coordinateRing * (Tᵀ * formJ n (SpG ℂ n).coordinateRing * T)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hT, ← Matrix.mul_neg, formJ_mul_neg]
    have := congrArg phiInv h1
    rwa [phiInv_phi, phiInv_phi] at this
  have h1 : quaternionRealForm n (star Q) * quaternionRealForm n Q = 1 := by
    rw [← map_mul, hQQ, map_one]
  let g : GL (Fin (n * 4)) (SpG ℂ n).coordinateRing :=
    ⟨quaternionRealForm n Q, quaternionRealForm n (star Q), mul_eq_one_comm.mp h1, h1⟩
  have hg : g ∈ (compactSymplectic.{0} n).points (SpG ℂ n).coordinateRing := by
    refine (mem_points_compactSymplectic (SpG ℂ n).coordinateRing g).mpr ⟨?_, ?_, ?_⟩
    · change (quaternionRealForm n Q)ᵀ * quaternionRealForm n Q = 1
      rw [← quaternionRealForm_star, h1]
    · exact quaternionRealForm_mul_rightBlock Q _ quaternionLeftMatrix_mul_rightI
    · exact quaternionRealForm_mul_rightBlock Q _ quaternionLeftMatrix_mul_rightJ
  let gpt : (compactSymplecticC n).points (SpG ℂ n).coordinateRing :=
    ⟨g, (mem_points_baseChange _ ℂ g).mpr hg⟩
  refine isDomain_of_retraction (compactSymplecticC n) gpt ((SpG ℂ n).evalPoint hpt) ?_
  simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change (quaternionRealForm n Q).map ((SpG ℂ n).evalPoint hpt) = u
  have hUψ : U.map ((SpG ℂ n).evalPoint hpt) =
      (hpt : GL (Fin (n + n)) (compactSymplecticC n).coordinateRing).val := by
    have := evalPoint_universalMatrix (SpG ℂ n) hpt
    rwa [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [map_quaternionRealForm, map_phiInv,
    show T.map ((SpG ℂ n).evalPoint hpt) = Dq n (compactSymplecticC n).coordinateRing
      (toB n (U.map ((SpG ℂ n).evalPoint hpt))) from rfl,
    hUψ, toB_spPointOf, hDN, phiInv_phi, hqu]

/-- The compact symplectic group `Sp(n)` is connected: its coordinate ring embeds into that of
`Sp(n)_ℂ`, an integral domain. -/
theorem isConnectedAlgGroup_compactSymplectic : IsConnectedAlgGroup (compactSymplectic.{0} n) := by
  have := isDomain_coordinateRing_compactSymplecticC n
  exact BaseChangeDescent.isConnectedAlgGroup_of_isDomain_baseChange (compactSymplectic.{0} n)
    (K := ℂ) Complex.reLm (by simp)

/-- Let `n` be a natural number. Then the compact symplectic group `Sp(n)` is connected as an
algebraic group over `ℝ`. -/
theorem isConnectedAlgGroup_compactSymplecticGroups :
    IsConnectedAlgGroup (Catalogue.CompactSymplecticGroups.{0} n) :=
  isConnectedAlgGroup_compactSymplectic n

end Connected

end Catalogue.Properties.CompactSymplecticGroupsConnected
