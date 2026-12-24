import OpenTanuki.AlgebraicGroups.G2
import OpenTanuki.AlgebraicGroups.ClassicalLie
import Catalogue.SplitSimpleLieAlgebras

/-! The Lie algebra of the split form of `G₂` is the catalogue's split simple Lie algebra of type
`G₂`. In the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` of the split octonions, the diagonal
derivations `diag(0, t_1, t_2, t_3, -t_1, -t_2, -t_3, 0)` with `t_1 + t_2 + t_3 = 0` form a Cartan
subalgebra, under which `u_i` has weight `ε_i` and `v_i` has weight `-ε_i`. For the simple roots
`α_1 := -ε_3` (short) and `α_2 := ε_3 - ε_2` (long), fourteen integer matrices (`g2Matrix`) form a
Chevalley basis of the derivations in the order and with the structure constants of the record: the
coroots `h_1 = diag(0, 1, 1, -2, -1, -1, 2, 0)` and `h_2 = diag(0, 0, -1, 1, 0, 1, -1, 0)`, then
`e_β` and `e_{-β}` for the positive roots `β`, with `[e_β, e_{-β}] = h_β` and
`[e_β, e_γ] = N_{β,γ} e_{β+γ}`. The commutator relations and the derivation equations are checked
by computation over `ℤ`. The fourteen matrices are linearly independent and the derivations have
dimension `14` over every field (`finrank_lieAlgebra_splitG2`), so the matrices span them. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix Catalogue SplitSimpleLieAlgebras MatrixAlgGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem dim_G2 : dim .G2 = 14 := by
  decide +kernel

/-! ### The products of the split octonions -/

/-- The nonzero products `e_i e_j = s e_k` of the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`
of the split octonions, as the quadruples `(i, j, k, s)`. -/
private def zornProducts : List (Fin 8 × Fin 8 × Fin 8 × ℤ) :=
  [(0, 0, 0, 1), (0, 1, 1, 1), (0, 2, 2, 1), (0, 3, 3, 1), (1, 2, 6, 1), (1, 3, 5, -1),
    (1, 4, 0, 1), (1, 7, 1, 1), (2, 1, 6, -1), (2, 3, 4, 1), (2, 5, 0, 1), (2, 7, 2, 1),
    (3, 1, 5, 1), (3, 2, 4, -1), (3, 6, 0, 1), (3, 7, 3, 1), (4, 0, 4, 1), (4, 1, 7, 1),
    (4, 5, 3, -1), (4, 6, 2, 1), (5, 0, 5, 1), (5, 2, 7, 1), (5, 4, 3, 1), (5, 6, 1, -1),
    (6, 0, 6, 1), (6, 3, 7, 1), (6, 4, 2, -1), (6, 5, 1, 1), (7, 4, 4, 1), (7, 5, 5, 1),
    (7, 6, 6, 1), (7, 7, 7, 1)]

/-- The index `k` and the sign `s` with `e_i e_j = s e_k`, and `(0, 0)` when `e_i e_j = 0`. -/
private def productEntry (i j : Fin 8) : Fin 8 × ℤ :=
  ((zornProducts.find? fun e => e.1 = i ∧ e.2.1 = j).map fun e => (e.2.2.1, e.2.2.2)).getD (0, 0)

/-- The index `a` and the sign `s` with `e_a e_j = s e_k`, and `(0, 0)` when there is none. -/
private def leftEntry (j k : Fin 8) : Fin 8 × ℤ :=
  ((zornProducts.find? fun e => e.2.1 = j ∧ e.2.2.1 = k).map fun e => (e.1, e.2.2.2)).getD (0, 0)

/-- The index `b` and the sign `s` with `e_i e_b = s e_k`, and `(0, 0)` when there is none. -/
private def rightEntry (i k : Fin 8) : Fin 8 × ℤ :=
  ((zornProducts.find? fun e => e.1 = i ∧ e.2.2.1 = k).map fun e => (e.2.1, e.2.2.2)).getD (0, 0)

private theorem zorn_tables :
    (∀ i j k, SplitOctonions.tensor ℤ i j k =
      if (productEntry i j).1 = k then (productEntry i j).2 else 0) ∧
    (∀ a j k, SplitOctonions.tensor ℤ a j k =
      if a = (leftEntry j k).1 then (leftEntry j k).2 else 0) ∧
    (∀ i b k, SplitOctonions.tensor ℤ i b k =
      if b = (rightEntry i k).1 then (rightEntry i k).2 else 0) := by
  decide +kernel

/-! ### The Chevalley basis -/

/-- The nonzero entries `(r, c, value)` of the fourteen matrices of `g2Matrix`, in the order
`h_1, h_2, e_β (β > 0), e_{-β} (β > 0)` of the record. -/
def g2MatrixEntries : List (List (Fin 8 × Fin 8 × ℤ)) :=
  [[(1, 1, 1), (2, 2, 1), (3, 3, -2), (4, 4, -1), (5, 5, -1), (6, 6, 2)],
    [(2, 2, -1), (3, 3, 1), (5, 5, 1), (6, 6, -1)],
    [(0, 3, -1), (1, 5, -1), (2, 4, 1), (6, 0, 1), (6, 7, -1), (7, 3, 1)],
    [(3, 2, -1), (5, 6, 1)],
    [(0, 2, 1), (1, 6, -1), (3, 4, 1), (5, 0, -1), (5, 7, 1), (7, 2, -1)],
    [(0, 4, -1), (1, 0, 1), (1, 7, -1), (5, 3, -1), (6, 2, 1), (7, 4, 1)],
    [(1, 3, 1), (6, 4, -1)],
    [(1, 2, 1), (5, 4, -1)],
    [(0, 6, 1), (3, 0, -1), (3, 7, 1), (4, 2, 1), (5, 1, -1), (7, 6, -1)],
    [(2, 3, -1), (6, 5, 1)],
    [(0, 5, -1), (2, 0, 1), (2, 7, -1), (4, 3, 1), (6, 1, -1), (7, 5, 1)],
    [(0, 1, 1), (2, 6, 1), (3, 5, -1), (4, 0, -1), (4, 7, 1), (7, 1, -1)],
    [(3, 1, 1), (4, 6, -1)],
    [(2, 1, 1), (4, 5, -1)]]

/-- The entry `(r, c)` of the `n`-th matrix listed in `g2MatrixEntries`, and `0` for `n ≥ 14`. -/
def g2Entry (n : ℕ) (r c : Fin 8) : ℤ :=
  ((g2MatrixEntries.getD n []).map fun e => if e.1 = r ∧ e.2.1 = c then e.2.2 else 0).sum

/-- The Chevalley basis of the derivations of the split octonions, as integer matrices in the
basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, in the order of the record: the coroots `h_1, h_2`,
then `e_β` for the positive roots `α_1, α_2, α_1 + α_2, 2α_1 + α_2, 3α_1 + α_2, 3α_1 + 2α_2`, then
`e_{-β}` for the positive roots in the same order. -/
def g2Matrix (a : Fin (dim .G2)) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of (g2Entry a)

private theorem g2_derivations : ∀ a : Fin (dim .G2), ∀ i j k,
    (productEntry i j).2 * g2Matrix a k (productEntry i j).1 =
      (leftEntry j k).2 * g2Matrix a (leftEntry j k).1 i +
        (rightEntry i k).2 * g2Matrix a (rightEntry i k).1 j := by
  decide +kernel

/-- Each matrix of the Chevalley basis is a derivation of the split octonions over `ℤ`. -/
theorem isTensorDerivation_g2Matrix (a : Fin (dim .G2)) :
    IsTensorDerivation (SplitOctonions.tensor ℤ) (g2Matrix a) :=
  (isTensorDerivation_iff_tables _ (Matrix.of fun i j => (productEntry i j).1)
    (Matrix.of fun j k => (leftEntry j k).1) (Matrix.of fun i k => (rightEntry i k).1)
    (Matrix.of fun i j => (productEntry i j).2) (Matrix.of fun j k => (leftEntry j k).2)
    (Matrix.of fun i k => (rightEntry i k).2) zorn_tables.1 zorn_tables.2.1 zorn_tables.2.2
    _).mpr (g2_derivations a)

private theorem g2_commutator_entries_low : ∀ a b : Fin (dim .G2), a < b → (a : ℕ) < 4 →
    ∀ i j : Fin 8, ((SplitSimpleLie.tableEntry (SplitSimpleLie.bracketTable (dim .G2)
      (bracketBasis .G2)) a b).map fun p => p.2 * g2Entry p.1 i j).sum =
        ∑ k, (g2Entry a i k * g2Entry b k j - g2Entry b i k * g2Entry a k j) := by
  decide +kernel

private theorem g2_commutator_entries_high : ∀ a b : Fin (dim .G2), a < b → 4 ≤ (a : ℕ) →
    ∀ i j : Fin 8, ((SplitSimpleLie.tableEntry (SplitSimpleLie.bracketTable (dim .G2)
      (bracketBasis .G2)) a b).map fun p => p.2 * g2Entry p.1 i j).sum =
        ∑ k, (g2Entry a i k * g2Entry b k j - g2Entry b i k * g2Entry a k j) := by
  decide +kernel

private theorem bracketBasis_lt (a b : Fin (dim .G2)) :
    ∀ p ∈ bracketBasis .G2 a b, p.1 < dim .G2 := by
  have h := lieCheck_G2
  simp only [SplitSimpleLie.lieCheck, SplitSimpleLie.lieCheckWith, List.all_eq_true,
    List.mem_range, Bool.and_eq_true] at h
  intro p hp
  rw [← SplitSimpleLie.tableEntry_bracketTable (bracketBasis .G2) a.2 b.2] at hp
  exact of_decide_eq_true ((h a a.2 b b.2).1.1.1 p hp)

private theorem g2_commutator_lt (a b : Fin (dim .G2)) (hab : a < b) :
    ∑ c, tensor .G2 ℤ a b c • g2Matrix c = g2Matrix a * g2Matrix b - g2Matrix b * g2Matrix a := by
  ext i j
  calc (∑ c, tensor .G2 ℤ a b c • g2Matrix c) i j
      = ∑ c : Fin (dim .G2), SplitSimpleLie.coeff (bracketBasis .G2 a b) c * g2Entry c i j := by
        rw [Matrix.sum_apply]
        rfl
    _ = ((bracketBasis .G2 a b).map fun p => p.2 * g2Entry p.1 i j).sum :=
        SplitSimpleLie.sum_coeff_mul _ (bracketBasis_lt a b) fun m => g2Entry m i j
    _ = (g2Matrix a * g2Matrix b - g2Matrix b * g2Matrix a) i j := by
        rw [← SplitSimpleLie.tableEntry_bracketTable (bracketBasis .G2) a.2 b.2]
        rw [if h : (a : ℕ) < 4 then g2_commutator_entries_low a b hab h i j
          else g2_commutator_entries_high a b hab (not_lt.mp h) i j]
        simp only [Matrix.sub_apply, Matrix.mul_apply, g2Matrix, Matrix.of_apply,
          Finset.sum_sub_distrib]

/-- The Chevalley basis satisfies the commutator relations of the record over `ℤ`:
`[g_a, g_b] = ∑ c, N(a, b, c) g_c`. -/
theorem g2Matrix_commutator (a b : Fin (dim .G2)) :
    ∑ c, tensor .G2 ℤ a b c • g2Matrix c = g2Matrix a * g2Matrix b - g2Matrix b * g2Matrix a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact g2_commutator_lt a b h
  · simp only [(tensor_lie_of_lieCheck lieCheck_G2 ℤ).1, zero_smul, Finset.sum_const_zero,
      sub_self]
  · have e : ∑ c, tensor .G2 ℤ a b c • g2Matrix c = -∑ c, tensor .G2 ℤ b a c • g2Matrix c := by
      simp only [(tensor_lie_of_lieCheck lieCheck_G2 ℤ).2.1 a b, neg_smul, Finset.sum_neg_distrib]
    rw [e, g2_commutator_lt b a h, neg_sub]

/-! ### Linear independence -/

/-- A family of matrices is linearly independent if for each member `b` the functional
`X ↦ X_{p b} + w_b X_{q b}` takes the value `1` at it and `0` at all other members. -/
private theorem linearIndependent_of_dual {R : Type*} [CommRing R] {d m : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) R) (p q : Fin d → Fin m × Fin m) (w : Fin d → R)
    (h : ∀ a b, B a (p b).1 (p b).2 + w b * B a (q b).1 (q b).2 = if a = b then 1 else 0) :
    LinearIndependent R B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have hp := congrFun (congrFun hg (p b).1) (p b).2
  have hq := congrFun (congrFun hg (q b).1) (q b).2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hp hq
  calc g b = ∑ a, g a * (B a (p b).1 (p b).2 + w b * B a (q b).1 (q b).2) := by
        simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = 0 := by
        simp only [mul_add, Finset.sum_add_distrib, hp, mul_left_comm _ (w b), ← Finset.mul_sum,
          hq, mul_zero, add_zero]

/-- The positions `p b` of the functionals `X ↦ X_{p b} - [b = 1] X_{4 4}` dual to `g2Matrix`. -/
private def g2DualPos (n : ℕ) : Fin 8 × Fin 8 :=
  ([(1, 1), (5, 5), (2, 4), (5, 6), (0, 2), (1, 0), (1, 3), (1, 2), (0, 6), (6, 5), (2, 0), (0, 1),
    (3, 1), (2, 1)] : List (Fin 8 × Fin 8)).getD n (0, 0)

private theorem g2_dual : ∀ a b : Fin (dim .G2),
    g2Matrix a (g2DualPos b).1 (g2DualPos b).2 + (if (b : ℕ) = 1 then -1 else 0) * g2Matrix a 4 4 =
      if a = b then 1 else 0 := by
  decide +kernel

private theorem g2_linearIndependent (F : Type*) [Field F] :
    LinearIndependent F fun c => (g2Matrix c).map (Int.cast : ℤ → F) :=
  linearIndependent_of_dual _ (fun b => g2DualPos b) (fun _ => (4, 4))
    (fun b => if (b : ℕ) = 1 then -1 else 0) fun a b => by
      have h := congrArg (Int.cast : ℤ → F) (g2_dual a b)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero] at h
      simpa only [Matrix.map_apply] using h

/-! ### The isomorphism -/

private theorem g2_mem (F : Type u) [Field F] (a : Fin (dim .G2)) :
    (g2Matrix a).map (Int.cast : ℤ → F) ∈ (splitG2.{u, u} F).lieAlgebra F := by
  rw [splitG2, mem_lieAlgebra_tensorAut]
  have h := (isTensorDerivation_g2Matrix a).map (Int.castRingHom F)
  simp only [algebraMap_splitOctonions, Int.coe_castRingHom] at h
  exact h

private theorem g2_tensor_cast (F : Type*) [Field F] (a b c : Fin (dim .G2)) :
    tensor .G2 F a b c = (tensor .G2 ℤ a b c : F) := by
  rw [tensor_apply, tensor_apply, Int.cast_id]

/-- Over a field of characteristic zero, the catalogue's split simple Lie algebra of type `G₂` in
its Chevalley basis is the Lie algebra of the split form of `G₂`, by the isomorphism sending the
`a`-th basis element to the `a`-th matrix of `g2Matrix`. -/
noncomputable def splitG2LieEquiv (F : Type u) [Field F] [CharZero F] :
    SplitSimpleLieAlgebras .G2 F ≃ₗ⁅F⁆ (splitG2.{u, u} F).lieAlgebra F :=
  lieEquivOfCommutators (mul_self_of_lieCheck lieCheck_G2) (leibniz_of_lieCheck lieCheck_G2) _
    (fun c => (g2Matrix c).map (Int.cast : ℤ → F))
    (commutator_map_intCast _ (g2_tensor_cast F) g2Matrix g2Matrix_commutator)
    (g2_linearIndependent F) (g2_mem F)
    (exists_sum_eq_of_finrank _ _ (g2_linearIndependent F) (g2_mem F)
      ((finrank_lieAlgebra_splitG2 F).trans dim_G2.symm))

/-- The isomorphism `splitG2LieEquiv` sends the `a`-th element of the Chevalley basis to the
`a`-th matrix of `g2Matrix`. -/
theorem splitG2LieEquiv_basis (F : Type u) [Field F] [CharZero F] (a : Fin (dim .G2)) :
    ((splitG2LieEquiv F (SplitSimpleLieAlgebras.basis .G2 F a) :
      (splitG2.{u, u} F).lieAlgebra F) : Matrix (Fin 8) (Fin 8) F) =
        (g2Matrix a).map (Int.cast : ℤ → F) :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the split form of `G₂` is the catalogue's split simple Lie algebra of type
`G₂`. -/
noncomputable def lieAlgebraEquiv_splitG2_catalogue (F : Type u) [Field F] [CharZero F] :
    (splitG2.{u, u} F).lieAlgebra F ≃ₗ⁅F⁆ SplitSimpleLieAlgebras .G2 F :=
  (splitG2LieEquiv F).symm

/-- The inverse of `lieAlgebraEquiv_splitG2_catalogue` sends the `a`-th element of the Chevalley
basis to the `a`-th matrix of `g2Matrix`. -/
theorem lieAlgebraEquiv_splitG2_catalogue_symm_basis (F : Type u) [Field F] [CharZero F]
    (a : Fin (dim .G2)) :
    (((lieAlgebraEquiv_splitG2_catalogue F).symm (SplitSimpleLieAlgebras.basis .G2 F a) :
      (splitG2.{u, u} F).lieAlgebra F) : Matrix (Fin 8) (Fin 8) F) =
        (g2Matrix a).map (Int.cast : ℤ → F) :=
  splitG2LieEquiv_basis F a

end OpenTanuki.AlgebraicGroups
