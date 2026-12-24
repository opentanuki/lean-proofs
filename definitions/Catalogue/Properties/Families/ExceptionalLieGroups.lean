import Catalogue.CompactG2
import Catalogue.SplitG2
import Catalogue.Properties.Support.LieGroups
import OpenTanuki.AlgebraicGroups.G2Lie
import Catalogue.Properties.Families.CayleyDicksonAlgebras

/-! Lemmas shared by the properties of the compact form of `G₂` (O000876), the automorphism group
of the octonions, and the split form of `G₂` (O000877), the automorphism group of the split
octonions.

* A permutation `π` of the basis `e_0, …, e_7` of the octonions with
  `e_{π(i)} e_{π(j)} = s(i, j) e_{π(i ⊕ j)}` for the Cayley-Dickson signs `s(i, j)` is an
  automorphism (`isTensorHom_permMatrix`). The permutations
  `π₁ = (e_2 e_4 e_7)(e_3 e_5 e_6)` and `π₂ = (e_1 e_2 e_3)(e_5 e_6 e_7)` are automorphisms that do
  not commute (`octonionAut₁`, `octonionAut₂`, `octonionAut_mul_ne`).
* For `t` in a commutative ring `S`, the maps `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` of the split
  octonions for the transvections `A = I + tE_{12}` and `A = I + tE_{21}` are automorphisms
  (`splitAut₁`, `splitAut₂`); for `t = 1` they do not commute, and the entry `t` of the first is
  unbounded over `ℝ`.
* Every automorphism `A` of the real octonions fixes `e_0` (`mulVec_e0`) and preserves the norm
  `N(x) = ∑ x_i²` (`norm_mulVec`), since `x² = 2x_0 x - N(x) e_0`; hence `Aᵀ A = 1`
  (`transpose_mul_self`), and the real points of the compact form of `G₂` are the orthogonal
  automorphisms, a closed and bounded set (`isCompactAlgGroup_compactG2`). -/

namespace Catalogue.ExceptionalLieGroups

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup
open Catalogue.Properties Matrix

universe u

/-! ### Permutation automorphisms of the octonions -/

section Octonions

variable {S : Type*} [CommRing S]

/-- The permutation matrix of `f : Fin 8 → Fin 8`, with entry `1` at `(f l, l)` and `0`
elsewhere, which sends `e_l` to `e_{f(l)}`. -/
def permMatrix (S : Type*) [CommRing S] (f : Fin 8 → Fin 8) : Matrix (Fin 8) (Fin 8) S :=
  Matrix.of fun k l => if k = f l then 1 else 0

theorem permMatrix_mul (f g : Fin 8 → Fin 8) :
    permMatrix S f * permMatrix S g = permMatrix S (f ∘ g) := by
  ext k l
  simp [permMatrix, Matrix.mul_apply, Finset.sum_ite_eq']

theorem permMatrix_id : permMatrix S id = 1 := by
  ext k l
  simp [permMatrix, Matrix.one_apply]

/-- The invertible permutation matrix of `f` with inverse `g`. -/
def permUnit (S : Type*) [CommRing S] (f g : Fin 8 → Fin 8) (hfg : ∀ l, f (g l) = l)
    (hgf : ∀ l, g (f l) = l) : GL (Fin 8) S :=
  ⟨permMatrix S f, permMatrix S g,
    by rw [permMatrix_mul, show f ∘ g = id from funext hfg, permMatrix_id],
    by rw [permMatrix_mul, show g ∘ f = id from funext hgf, permMatrix_id]⟩

/-- Let `f` be a permutation of `Fin 8`, with inverse `g`, that preserves the exclusive or of the
indices and the Cayley-Dickson signs `s_3`. Then the permutation matrix of `f` is an automorphism
of the octonions over every commutative ring `S`. -/
theorem isTensorHom_permMatrix (f g : Fin 8 → Fin 8) (hfg : ∀ l, f (g l) = l)
    (hgf : ∀ l, g (f l) = l)
    (hxor : ∀ i j o : Fin 8, (i : ℕ) ^^^ (j : ℕ) = (o : ℕ) ↔
      ((f i : ℕ) ^^^ (f j : ℕ) = (f o : ℕ)))
    (hsign : ∀ i j : Fin 8, cdSign 3 (f i : ℕ) (f j : ℕ) = cdSign 3 (i : ℕ) (j : ℕ)) :
    IsTensorHom (Tensor.cayleyDickson S 3) (permMatrix S f) := by
  rw [isTensorHom_iff]
  intro i j k
  have hk : ∀ l : Fin 8, (k = f l) ↔ (l = g k) := fun l =>
    ⟨fun h => by rw [h, hgf], fun h => by rw [h, hfg]⟩
  simp only [permMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero, hk, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 := hxor i j (g k)
  rw [hfg] at h1
  simp only [Tensor.cayleyDickson]
  by_cases h : (i : ℕ) ^^^ (j : ℕ) = (g k : ℕ)
  · simp only [h, h1.mp h, ↓reduceIte, hsign]
  · have h2 : ¬ ((f i : ℕ) ^^^ (f j : ℕ) = (k : ℕ)) := fun h' => h (h1.mpr h')
    simp only [h, h2, ↓reduceIte]

/-- The permutation `π₁ = (e_2 e_4 e_7)(e_3 e_5 e_6)` of the basis of the octonions. -/
def perm₁ : Fin 8 → Fin 8 := ![0, 1, 4, 5, 7, 6, 3, 2]

/-- The inverse of `π₁`. -/
def perm₁inv : Fin 8 → Fin 8 := ![0, 1, 7, 6, 2, 3, 5, 4]

/-- The permutation `π₂ = (e_1 e_2 e_3)(e_5 e_6 e_7)` of the basis of the octonions. -/
def perm₂ : Fin 8 → Fin 8 := ![0, 2, 3, 1, 4, 6, 7, 5]

/-- The inverse of `π₂`. -/
def perm₂inv : Fin 8 → Fin 8 := ![0, 3, 1, 2, 4, 7, 5, 6]

/-- The automorphism `π₁` of the octonions over a commutative ring `R`, as a point of the compact
form of `G₂`. -/
def octonionAut₁ (R : Type u) [CommRing R] : (CompactG2.{u, u} R).points R :=
  ⟨permUnit R perm₁ perm₁inv (by decide) (by decide), by
    rw [CompactG2, G2, mem_tensorAut_points]
    simp only [algebraMap_cayleyDickson]
    exact isTensorHom_permMatrix perm₁ perm₁inv (by decide) (by decide) (by decide) (by decide)⟩

/-- The automorphism `π₂` of the octonions over a commutative ring `R`, as a point of the compact
form of `G₂`. -/
def octonionAut₂ (R : Type u) [CommRing R] : (CompactG2.{u, u} R).points R :=
  ⟨permUnit R perm₂ perm₂inv (by decide) (by decide), by
    rw [CompactG2, G2, mem_tensorAut_points]
    simp only [algebraMap_cayleyDickson]
    exact isTensorHom_permMatrix perm₂ perm₂inv (by decide) (by decide) (by decide) (by decide)⟩

/-- Let `R` be a nonzero commutative ring. Then the automorphisms `π₁` and `π₂` of the octonions
over `R` do not commute. -/
theorem octonionAut_mul_ne (R : Type u) [CommRing R] [Nontrivial R] :
    ((octonionAut₁ R).val * (octonionAut₂ R).val : GL (Fin 8) R) ≠
      (octonionAut₂ R).val * (octonionAut₁ R).val := by
  intro h
  have h' := congrArg (fun g : GL (Fin 8) R => (g : Matrix (Fin 8) (Fin 8) R) 5 2) h
  simp only [octonionAut₁, octonionAut₂, permUnit, Units.val_mul, permMatrix_mul] at h'
  simp [permMatrix, perm₁, perm₂] at h'

end Octonions

/-! ### Transvection automorphisms of the split octonions -/

section Split

variable {S : Type*} [CommRing S]

/-- The matrix of `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` on the split octonions for the
transvection `A = I + tE_{12}`, so that `A^{-T} = I - tE_{21}`. -/
def splitMatrix₁ (t : S) : Matrix (Fin 8) (Fin 8) S :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, t, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, -t, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

/-- The matrix of `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` on the split octonions for the
transvection `A = I + tE_{21}`, so that `A^{-T} = I - tE_{12}`. -/
def splitMatrix₂ (t : S) : Matrix (Fin 8) (Fin 8) S :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, t, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -t, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

theorem splitMatrix₁_mul (t : S) : splitMatrix₁ t * splitMatrix₁ (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix₁, Matrix.mul_apply, Fin.sum_univ_eight]

theorem splitMatrix₂_mul (t : S) : splitMatrix₂ t * splitMatrix₂ (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix₂, Matrix.mul_apply, Fin.sum_univ_eight]

/-- The matrix `splitMatrix₁ t` is an automorphism of Zorn's product. -/
theorem splitMatrix₁_zorn (t : S) (x y : Fin 8 → S) :
    splitMatrix₁ t *ᵥ SplitOctonions.zornProduct S x y =
      SplitOctonions.zornProduct S (splitMatrix₁ t *ᵥ x) (splitMatrix₁ t *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [splitMatrix₁, SplitOctonions.zornProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      cross_apply, Fin.sum_univ_three] <;> ring

/-- The matrix `splitMatrix₂ t` is an automorphism of Zorn's product. -/
theorem splitMatrix₂_zorn (t : S) (x y : Fin 8 → S) :
    splitMatrix₂ t *ᵥ SplitOctonions.zornProduct S x y =
      SplitOctonions.zornProduct S (splitMatrix₂ t *ᵥ x) (splitMatrix₂ t *ᵥ y) := by
  funext k
  fin_cases k <;>
    simp [splitMatrix₂, SplitOctonions.zornProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      cross_apply, Fin.sum_univ_three] <;> ring

/-- The automorphism `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` of the split octonions over `R` for
`A = I + tE_{12}`, as a point of the split form of `G₂`. -/
def splitAut₁ (R : Type u) [CommRing R] (t : R) : (SplitG2.{u, u} R).points R :=
  ⟨⟨splitMatrix₁ t, splitMatrix₁ (-t), splitMatrix₁_mul t,
    by simpa using splitMatrix₁_mul (-t)⟩, by
    rw [SplitG2, mem_splitG2_points]
    intro x y
    rw [SplitOctonions.mul_eq_zornProduct, SplitOctonions.mul_eq_zornProduct]
    exact splitMatrix₁_zorn t x y⟩

/-- The automorphism `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` of the split octonions over `R` for
`A = I + tE_{21}`, as a point of the split form of `G₂`. -/
def splitAut₂ (R : Type u) [CommRing R] (t : R) : (SplitG2.{u, u} R).points R :=
  ⟨⟨splitMatrix₂ t, splitMatrix₂ (-t), splitMatrix₂_mul t,
    by simpa using splitMatrix₂_mul (-t)⟩, by
    rw [SplitG2, mem_splitG2_points]
    intro x y
    rw [SplitOctonions.mul_eq_zornProduct, SplitOctonions.mul_eq_zornProduct]
    exact splitMatrix₂_zorn t x y⟩

/-- Let `R` be a nonzero commutative ring. Then the automorphisms of the split octonions for the
transvections `I + E_{12}` and `I + E_{21}` do not commute. -/
theorem splitAut_mul_ne (R : Type u) [CommRing R] [Nontrivial R] :
    ((splitAut₁ R 1).val * (splitAut₂ R 1).val : GL (Fin 8) R) ≠
      (splitAut₂ R 1).val * (splitAut₁ R 1).val := by
  intro h
  have h' := congrArg (fun g : GL (Fin 8) R => (g : Matrix (Fin 8) (Fin 8) R) 1 1) h
  simp only [splitAut₁, splitAut₂, Units.val_mul] at h'
  simp [splitMatrix₁, splitMatrix₂, Matrix.mul_apply, Fin.sum_univ_eight] at h'

end Split

/-! ### The real points of the compact form are compact -/

section Compact

/-- The identity `e_0` of the real octonions as a coordinate vector. -/
def e0 : Fin 8 → ℝ := fun k => if (0 : Fin 8) = k then 1 else 0

/-- The norm `N(x) = ∑ x_i²` of a real octonion. -/
def octNorm (x : Fin 8 → ℝ) : ℝ := ∑ i, x i ^ 2

theorem e0_eq : (CayleyDicksonAlgebras.basis 3 ℝ ⟨0, Nat.two_pow_pos 3⟩ :
    CayleyDicksonAlgebras 3 ℝ) = e0 :=
  funext fun _ => StructAlg.basis_apply _ _

/-- The square of a real octonion: `x x = 2x_0 x - N(x) e_0`. -/
theorem eval_self (x : Fin 8 → ℝ) :
    (Tensor.cayleyDickson ℝ 3).eval x x = (2 * x 0) • x - octNorm x • e0 := by
  have h := CayleyDicksonAlgebras.mul_self_eq (n := 3) (R := ℝ) x
  rw [e0_eq] at h
  exact h

theorem eval_e0_left (y : Fin 8 → ℝ) : (Tensor.cayleyDickson ℝ 3).eval e0 y = y := by
  have h := CayleyDicksonAlgebras.basis_zero_mul 3 (R := ℝ) y
  rw [e0_eq] at h
  exact h

theorem eval_e0_right (y : Fin 8 → ℝ) : (Tensor.cayleyDickson ℝ 3).eval y e0 = y := by
  have h := CayleyDicksonAlgebras.mul_basis_zero 3 (R := ℝ) y
  rw [e0_eq] at h
  exact h

variable {A B : Matrix (Fin 8) (Fin 8) ℝ}

/-- Let `A` be an invertible automorphism of the real octonions, with inverse `B`. Then
`A e_0 = e_0`. -/
theorem mulVec_e0 (hA : IsTensorHom (Tensor.cayleyDickson ℝ 3) A) (hAB : A * B = 1) :
    A *ᵥ e0 = e0 := by
  have h := hA e0 (B *ᵥ e0)
  rw [eval_e0_left, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, eval_e0_right] at h
  exact h.symm

/-- Let `A` be an invertible automorphism of the real octonions, with inverse `B`. Then `A`
preserves the norm: `N(Ax) = N(x)`. -/
theorem norm_mulVec (hA : IsTensorHom (Tensor.cayleyDickson ℝ 3) A) (hAB : A * B = 1)
    (hBA : B * A = 1) (x : Fin 8 → ℝ) : octNorm (A *ᵥ x) = octNorm x := by
  have he := mulVec_e0 hA hAB
  have h := hA x x
  rw [eval_self, eval_self, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, he] at h
  have hk : ∀ k, 2 * x 0 * (A *ᵥ x) k - octNorm x * e0 k =
      2 * (A *ᵥ x) 0 * (A *ᵥ x) k - octNorm (A *ᵥ x) * e0 k := fun k => by
    have := congrFun h k
    simpa using this
  by_cases hc : ∃ k : Fin 8, k ≠ 0 ∧ (A *ᵥ x) k ≠ 0
  · obtain ⟨k, hk0, hkx⟩ := hc
    have h1 := hk k
    have he0 : e0 k = 0 := by simp [e0, Ne.symm hk0]
    rw [he0, mul_zero, mul_zero, sub_zero, sub_zero] at h1
    have hx0 : x 0 = (A *ᵥ x) 0 := by
      have : (x 0 - (A *ᵥ x) 0) * (2 * (A *ᵥ x) k) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h2 | h2
      · linarith
      · exact absurd (by linarith : (A *ᵥ x) k = 0) hkx
    have h0 := hk 0
    simp only [e0, ite_true, mul_one] at h0
    rw [hx0] at h0
    linarith
  · simp only [not_exists, not_and, not_not] at hc
    have hAx : A *ᵥ x = (A *ᵥ x) 0 • e0 := funext fun k => by
      by_cases hk0 : k = 0
      · subst hk0
        simp [e0]
      · simp [e0, Ne.symm hk0, hc k hk0]
    have hBe : B *ᵥ e0 = e0 := by
      conv_lhs => rw [← he]
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    have hx : x = (A *ᵥ x) 0 • e0 := by
      have := congrArg (B *ᵥ ·) hAx
      simp only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_smul, hBe] at this
      exact this
    have hn : ∀ c : ℝ, octNorm (c • e0) = c ^ 2 := fun c => by
      simp [octNorm, e0]
    rw [hAx, hn]
    conv_rhs => rw [hx, hn]

/-- Let `A` be an invertible automorphism of the real octonions. Then `A` is orthogonal:
`Aᵀ A = 1`. -/
theorem transpose_mul_self (hA : IsTensorHom (Tensor.cayleyDickson ℝ 3) A) (hAB : A * B = 1)
    (hBA : B * A = 1) : Aᵀ * A = 1 := by
  have hpol : ∀ x y : Fin 8 → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := fun x y => by
    have h1 := norm_mulVec hA hAB hBA (x + y)
    have h2 := norm_mulVec hA hAB hBA x
    have h3 := norm_mulVec hA hAB hBA y
    simp only [octNorm, Matrix.mulVec_add, Pi.add_apply] at h1 h2 h3
    simp only [dotProduct]
    have e : ∀ u v : Fin 8 → ℝ, ∑ i, (u i + v i) ^ 2 =
        ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * ∑ i, u i * v i := fun u v => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e] at h1
    linarith
  ext i j
  have := hpol (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec_single_one, dotProduct, Pi.single_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  rw [show (∑ k, A k i * A k j) = ∑ k, (A.col i) k * (A.col j) k from rfl, this]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The real points of the compact form of `G₂` are the orthogonal automorphisms of the real
octonions. -/
theorem realPoints_compactG2 :
    realPoints (CompactG2.{0, 0} ℝ) =
      {A | IsTensorHom (Tensor.cayleyDickson ℝ 3) A ∧ Aᵀ * A = 1} := by
  ext A
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [CompactG2, G2, mem_tensorAut_points] at hg
    simp only [algebraMap_cayleyDickson] at hg
    exact ⟨hg, transpose_mul_self hg g.mul_inv g.inv_mul⟩
  · rintro ⟨hA, hO⟩
    refine ⟨⟨A, Aᵀ, ?_, hO⟩, ?_, rfl⟩
    · exact mul_eq_one_comm.mp hO
    · rw [CompactG2, G2, mem_tensorAut_points]
      simp only [algebraMap_cayleyDickson]
      exact hA

/-- The compact form of `G₂` over `ℝ` is compact: its real points are closed, by the equations of
an automorphism and of an orthogonal matrix, and bounded, since every column of an orthogonal
matrix is a unit vector. -/
theorem isCompactAlgGroup_compactG2 : IsCompactAlgGroup (CompactG2.{0, 0} ℝ) := by
  have hP : IsClosed {A : Matrix (Fin 8) (Fin 8) ℝ |
      IsTensorHom (Tensor.cayleyDickson ℝ 3) A} := by
    have : {A : Matrix (Fin 8) (Fin 8) ℝ | IsTensorHom (Tensor.cayleyDickson ℝ 3) A} =
        ⋂ i : Fin 8, ⋂ j : Fin 8, ⋂ k : Fin 8, {A : Matrix (Fin 8) (Fin 8) ℝ |
          ∑ l, Tensor.cayleyDickson ℝ 3 i j l * A k l =
            ∑ a, ∑ b, Tensor.cayleyDickson ℝ 3 a b k * A a i * A b j} := by
      ext A
      simp only [Set.mem_iInter]
      exact isTensorHom_iff _ _
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_
    refine isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun l _ => continuous_const.mul
        (continuous_id.matrix_elem k l)
    · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul (continuous_id.matrix_elem a i)).mul
          (continuous_id.matrix_elem b j)
  refine isCompactAlgGroup_of_isClosed ?_ 1 ?_
  · rw [realPoints_compactG2, Set.ofPred_and]
    exact hP.inter (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const)
  · intro A hA i j
    rw [realPoints_compactG2] at hA
    have hcol := congrFun (congrFun hA.2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hcol
    simp only [Matrix.transpose_apply] at hcol
    have hle : A i j ^ 2 ≤ ∑ k, A k j * A k j := by
      rw [sq]
      exact Finset.single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h1 : A i j ^ 2 ≤ 1 := hle.trans hcol.le
    rw [abs_le]
    constructor <;> nlinarith

end Compact

end Catalogue.ExceptionalLieGroups
