import Catalogue.Support.CliffordLie

/-! The orthogonal Lie algebras `so_n(F)` and their maps: O000201 (Orthogonal Lie algebras), M000451
(Orthogonal Lie bracket), M000701 (Orthogonal Lie algebra Killing form), and M000951 (Orthogonal Lie
algebra p-map).

The Lie algebra `so_n(F)` is given by its structure constants in the basis `A_ij := E_ij - E_ji`,
`i < j`, in lexicographic order of `(i, j)` (`OrthogonalLieAlgebras.pair n k` is the `k`-th pair):
the coordinates of the commutators `[A_a, A_b]`, which are the entries above the diagonal. Every
alternating matrix, skew-symmetric with zero diagonal, is the combination of the `A_ij` with these
coordinates (`OrthogonalLieAlgebras.sum_coord_smul_basisMatrix`), so the map to `M_n(F)` sending the
`k`-th basis element to `A_{pair n k}` carries the bracket to the commutator `XY - YX`, which makes
`so_n(F)` a Lie algebra of dimension `n(n-1)/2`.

The record describes `so_n(F)` as the alternating matrices, those with `Xᵀ = -X` and zeros on the
diagonal, which are the span of the `A_ij`. The record takes `n ≥ 2`; the definitions also cover
`n < 2`. The Killing form, with values vectors with one coordinate, is Mathlib's
`killingForm`, and the `p`-map takes the odd characteristic `p` of `F` as a parameter and gives the
coordinates of the matrix power `x^p` of the generic element as polynomials in its coordinates. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The pairs `(i, j)` with `i < j` of indices of `n × n` matrices, in lexicographic order. -/
def OrthogonalLieAlgebras.pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i < j).map fun j => (i, j)

namespace OrthogonalLieAlgebras


variable {n : ℕ}

/-- The pairs listed are those with `i < j`. -/
theorem mem_pairs {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by
  obtain ⟨i, j⟩ := p
  simp [pairs]

/-- The pairs are listed without repetition. -/
theorem nodup_pairs (n : ℕ) : (pairs n).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange n).filter _).map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun]
  intro p hp hq
  simp only [List.mem_map, List.mem_filter] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hq
  exact hij (congrArg Prod.fst h).symm

/-- There are `n(n-1)/2` pairs. -/
theorem length_pairs (n : ℕ) : (pairs n).length = n * (n - 1) / 2 := by
  rw [← List.toFinset_card_of_nodup (nodup_pairs n)]
  have hset : (pairs n).toFinset = univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
    ext p; simp [mem_pairs]
  have hswap : (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => by simpa using hp)
      (fun p _ q _ h => by simpa using h) (fun q hq => ⟨q.swap, by simpa using hq, by simp⟩)
  have hoff : (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card +
      (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = n * n - n := by
    rw [← Finset.card_union_of_disjoint]
    · have : (univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
          (univ.filter fun p : Fin n × Fin n => p.2 < p.1) = (univ : Finset (Fin n)).offDiag := by
        ext p
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_offDiag, ne_eq]
        constructor
        · rintro (h | h) <;> exact fun e => by rw [e] at h; exact lt_irrefl _ h
        · intro h; exact lt_or_gt_of_ne h
      rw [this, Finset.offDiag_card]
      simp
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
  rw [hset]
  rw [hswap] at hoff
  have : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub_one]
  omega


end OrthogonalLieAlgebras

/-- The `k`-th pair `(i, j)` with `i < j` in lexicographic order, for `k < n(n-1)/2`. -/
def OrthogonalLieAlgebras.pair (n : ℕ) (k : Fin (n * (n - 1) / 2)) : Fin n × Fin n :=
  (OrthogonalLieAlgebras.pairs n)[(k : ℕ)]'(by rw [OrthogonalLieAlgebras.length_pairs]; exact k.2)

/-- The basis matrices `A_ij := E_ij - E_ji` of `so_n`, `i < j`, in lexicographic order of
`(i, j)`, with entries in a commutative ring `R`. -/
def OrthogonalLieAlgebras.basisMatrix (n : ℕ) (R : Type*) [CommRing R]
    (k : Fin (n * (n - 1) / 2)) : Matrix (Fin n) (Fin n) R :=
  Matrix.single (OrthogonalLieAlgebras.pair n k).1 (OrthogonalLieAlgebras.pair n k).2 1 -
    Matrix.single (OrthogonalLieAlgebras.pair n k).2 (OrthogonalLieAlgebras.pair n k).1 1

/-- The coordinates of an alternating matrix in the basis `A_ij` of `so_n`: its entries above the
diagonal, in lexicographic order. -/
def OrthogonalLieAlgebras.coord (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R →ₗ[R] (Fin (n * (n - 1) / 2) → R) where
  toFun M k := M (OrthogonalLieAlgebras.pair n k).1 (OrthogonalLieAlgebras.pair n k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace OrthogonalLieAlgebras

variable {n : ℕ}

/-- The `k`-th pair `(i, j)` has `i < j`. -/
theorem pair_lt (k : Fin (n * (n - 1) / 2)) : (pair n k).1 < (pair n k).2 :=
  mem_pairs.mp (List.getElem_mem _)

/-- Distinct indices give distinct pairs. -/
theorem pair_injective : Function.Injective (pair n) := fun _ _ h =>
  Fin.ext ((nodup_pairs n).getElem_inj_iff.mp h)

/-- Every pair `(i, j)` with `i < j` is listed. -/
theorem exists_pair {i j : Fin n} (h : i < j) : ∃ k, pair n k = (i, j) := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_pairs (p := (i, j))).mpr h)
  exact ⟨⟨k, by rw [← length_pairs]; exact hk⟩, hget⟩

variable {R : Type*} [CommRing R]

/-- The coordinates are entries above the diagonal. -/
@[simp] theorem coord_apply (M : Matrix (Fin n) (Fin n) R) (k : Fin (n * (n - 1) / 2)) :
    coord n R M k = M (pair n k).1 (pair n k).2 := rfl

/-- The coordinates of the basis matrices are the Kronecker delta. -/
theorem coord_basisMatrix (c k : Fin (n * (n - 1) / 2)) :
    coord n R (basisMatrix n R c) k = if k = c then 1 else 0 := by
  simp only [coord_apply, basisMatrix, Matrix.sub_apply, Matrix.single_apply]
  have h1 := Fin.lt_def.mp (pair_lt (n := n) k)
  have h2 := Fin.lt_def.mp (pair_lt (n := n) c)
  by_cases hkc : k = c
  · subst hkc
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  · have hne : ¬(((pair n c).1 : ℕ) = (pair n k).1 ∧ ((pair n c).2 : ℕ) = (pair n k).2) :=
      fun e => hkc (pair_injective (Prod.ext (Fin.ext e.1.symm) (Fin.ext e.2.symm)))
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp_all

/-- An alternating matrix is the combination of the basis matrices with its coordinates. -/
theorem sum_coord_smul_basisMatrix (M : Matrix (Fin n) (Fin n) R) (hM : M.transpose = -M)
    (hd : ∀ i, M i i = 0) : ∑ c, coord n R M c • basisMatrix n R c = M := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coord_apply, basisMatrix,
    Matrix.sub_apply, Matrix.single_apply]
  have hval : ∀ c, ((pair n c).1 : ℕ) < (pair n c).2 := fun c => Fin.lt_def.mp (pair_lt c)
  rcases lt_trichotomy p q with h | h | h
  · obtain ⟨k, hk⟩ := exists_pair h
    have hp := Fin.lt_def.mp h
    rw [Finset.sum_eq_single k]
    · rw [hk]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
    · intro c _ hc
      have hne : pair n c ≠ (p, q) := fun e => hc (pair_injective (e.trans hk.symm))
      have hc' := hval c
      have hne' : ¬(((pair n c).1 : ℕ) = p ∧ ((pair n c).2 : ℕ) = q) := fun e =>
        hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
    · simp
  · subst h
    rw [hd]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc' := hval c
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  · obtain ⟨k, hk⟩ := exists_pair h
    have hp := Fin.lt_def.mp h
    have hMqp : M p q = -M q p := by
      have := congrFun (congrFun hM q) p
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      exact this
    rw [Finset.sum_eq_single k]
    · rw [hk, hMqp]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
    · intro c _ hc
      have hne : pair n c ≠ (q, p) := fun e => hc (pair_injective (e.trans hk.symm))
      have hc' := hval c
      have hne' : ¬(((pair n c).1 : ℕ) = q ∧ ((pair n c).2 : ℕ) = p) := fun e =>
        hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp_all
    · simp

/-- The basis matrices are skew-symmetric. -/
theorem basisMatrix_transpose (k : Fin (n * (n - 1) / 2)) :
    (basisMatrix n R k).transpose = -basisMatrix n R k := by
  simp [basisMatrix, Matrix.transpose_sub, Matrix.transpose_single]

/-- The basis matrices have zero diagonal. -/
theorem basisMatrix_diag (k : Fin (n * (n - 1) / 2)) (i : Fin n) : basisMatrix n R k i i = 0 := by
  simp only [basisMatrix, Matrix.sub_apply, Matrix.single_apply]
  have := Fin.lt_def.mp (pair_lt (n := n) k)
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp_all

/-- The commutator of two alternating matrices is alternating. -/
theorem commutator_alternating (A B : Matrix (Fin n) (Fin n) R) (hA : A.transpose = -A)
    (hB : B.transpose = -B) :
    (A * B - B * A).transpose = -(A * B - B * A) ∧ ∀ i, (A * B - B * A) i i = 0 := by
  refine ⟨by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
    noncomm_ring, fun i => ?_⟩
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := congrFun (congrFun hA k) i
  have h2 := congrFun (congrFun hB k) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2
  rw [h1, h2]
  ring


end OrthogonalLieAlgebras

/-- The structure constants of `so_n(R)` in the basis `A_ij`, `i < j`: `T a b c` is the coordinate
at `A_c` of the commutator `[A_a, A_b] = A_a A_b - A_b A_a`, its entry at the `c`-th pair. -/
def OrthogonalLieAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor (n * (n - 1) / 2) (n * (n - 1) / 2) (n * (n - 1) / 2) R :=
  fun a b c => OrthogonalLieAlgebras.coord n R
    (OrthogonalLieAlgebras.basisMatrix n R a * OrthogonalLieAlgebras.basisMatrix n R b -
      OrthogonalLieAlgebras.basisMatrix n R b * OrthogonalLieAlgebras.basisMatrix n R a) c

/-- The orthogonal Lie algebra `so_n(F)` of alternating `n × n` matrices over a field `F`, with the
bracket `[X, Y] := XY - YX` as product, in the basis `A_ij := E_ij - E_ji`, `i < j`, in
lexicographic order. -/
abbrev OrthogonalLieAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (OrthogonalLieAlgebras.tensor n F)

/-- The basis `A_ij`, `i < j` in lexicographic order of `(i, j)`, of `so_n(F)`. -/
noncomputable def OrthogonalLieAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n * (n - 1) / 2)) F (OrthogonalLieAlgebras n F) :=
  StructAlg.basis

namespace OrthogonalLieAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The structure constants express the commutators of the basis matrices. -/
theorem tensor_commutator (a b : Fin (n * (n - 1) / 2)) :
    ∑ c, tensor n R a b c • basisMatrix n R c =
      basisMatrix n R a * basisMatrix n R b - basisMatrix n R b * basisMatrix n R a := by
  obtain ⟨h1, h2⟩ := commutator_alternating _ _ (basisMatrix_transpose (R := R) a)
    (basisMatrix_transpose (R := R) b)
  exact sum_coord_smul_basisMatrix _ h1 h2

/-- The basis matrices are linearly independent over every commutative ring. -/
theorem basisMatrix_linearIndependent : LinearIndependent R (basisMatrix n R) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro g h hgh
  funext k
  have key : ∀ g : Fin (n * (n - 1) / 2) → R,
      coord n R (Fintype.linearCombination R (basisMatrix n R) g) k = g k := by
    intro g
    rw [Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, coord_basisMatrix, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← key g, ← key h, hgh]

/-- A ring homomorphism commutes with the coordinates. -/
theorem map_coord {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n * (n - 1) / 2)) : f (coord n R M k) = coord n S (M.map f) k := rfl

end OrthogonalLieAlgebras

/-- `so_n(F)` is a Lie ring whose bracket is its product. -/
instance OrthogonalLieAlgebras.instLieRing (n : ℕ) (F : Type*) [Field F] :
    LieRing (OrthogonalLieAlgebras n F) :=
  StructAlg.lieRing
    (StructAlg.mul_self_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator
      OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator
      OrthogonalLieAlgebras.basisMatrix_linearIndependent)

/-- `so_n(F)` is a Lie algebra over `F`. -/
instance OrthogonalLieAlgebras.instLieAlgebra (n : ℕ) (F : Type*) [Field F] :
    LieAlgebra F (OrthogonalLieAlgebras n F) :=
  StructAlg.lieAlgebra
    (StructAlg.mul_self_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator
      OrthogonalLieAlgebras.basisMatrix_linearIndependent)
    (StructAlg.leibniz_of_commutator (OrthogonalLieAlgebras.basisMatrix n F)
      OrthogonalLieAlgebras.tensor_commutator
      OrthogonalLieAlgebras.basisMatrix_linearIndependent)

/-- The bracket of `so_n(F)`, the bilinear map `(x, y) ↦ [x, y]`. -/
noncomputable def orthogonalLieBracket (n : ℕ) (F : Type*) [Field F] :
    OrthogonalLieAlgebras n F →ₗ[F] OrthogonalLieAlgebras n F →ₗ[F] OrthogonalLieAlgebras n F :=
  LinearMap.mul F (OrthogonalLieAlgebras n F)

/-- The bracket map of `so_n(F)` is the Lie bracket. -/
theorem orthogonalLieBracket_apply {n : ℕ} {F : Type*} [Field F]
    (x y : OrthogonalLieAlgebras n F) : orthogonalLieBracket n F x y = ⁅x, y⁆ :=
  rfl

/-- The Killing form `κ(x, y) := tr(ad_x ad_y)` of `so_n(F)`, as a bilinear map to vectors with one
coordinate. It is defined for every `n` and every field; the record takes `n ≥ 3` and a field of
characteristic `0`. -/
noncomputable def orthogonalLieKillingForm (n : ℕ) (F : Type*) [Field F] :
    OrthogonalLieAlgebras n F →ₗ[F] OrthogonalLieAlgebras n F →ₗ[F] (Fin 1 → F) :=
  (killingForm F (OrthogonalLieAlgebras n F)).compr₂ (LinearMap.pi fun _ => LinearMap.id)

/-- The Killing form of `so_n(F)` computed in the basis: `κ(x, y) = ∑ c, (x (y e_c))_c`. -/
theorem orthogonalLieKillingForm_apply {n : ℕ} {F : Type*} [Field F]
    (x y : OrthogonalLieAlgebras n F) :
    orthogonalLieKillingForm n F x y 0 =
      ∑ c, (x * (y * (StructAlg.equivFun.symm (Pi.single c 1) : OrthogonalLieAlgebras n F))) c :=
  StructAlg.killingForm_eq _ _ x y

/-- The `p`-map `x^[p] := x^p` of `so_n(F)` over a field `F` of odd characteristic `p`: the
coordinates given by `OrthogonalLieAlgebras.coord`, its entries above the diagonal, of the `p`-th
matrix power of the generic alternating matrix `x = ∑_k x_k A_k`, as polynomials in the
coordinates `x_k`. The record notes that `x^p` is again alternating for odd `p`; this is not proved
here. -/
noncomputable def orthogonalLiePMap (n p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (F : Type*) [Field F]
    [CharP F p] : Fin (n * (n - 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2)) F :=
  OrthogonalLieAlgebras.coord n _
    ((∑ k, (X k : MvPolynomial (Fin (n * (n - 1) / 2)) F) •
      OrthogonalLieAlgebras.basisMatrix n (MvPolynomial (Fin (n * (n - 1) / 2)) F) k) ^ p)

/-- Evaluating the `p`-map at the coordinates `v` of `x` gives the coordinates of `x^p`. -/
theorem eval_orthogonalLiePMap {n p : ℕ} [Fact p.Prime] {hp : p ≠ 2} {F : Type*} [Field F]
    [CharP F p] (v : Fin (n * (n - 1) / 2) → F) (k : Fin (n * (n - 1) / 2)) :
    eval v (orthogonalLiePMap n p hp F k) =
      OrthogonalLieAlgebras.coord n F
        ((∑ c, v c • OrthogonalLieAlgebras.basisMatrix n F c) ^ p) k := by
  rw [orthogonalLiePMap, OrthogonalLieAlgebras.map_coord, ← RingHom.mapMatrix_apply, map_pow,
    map_sum]
  have h : ∀ c, (eval v).mapMatrix ((X c : MvPolynomial (Fin (n * (n - 1) / 2)) F) •
      OrthogonalLieAlgebras.basisMatrix n (MvPolynomial (Fin (n * (n - 1) / 2)) F) c) =
        v c • OrthogonalLieAlgebras.basisMatrix n F c := by
    intro c
    ext a b
    simp [OrthogonalLieAlgebras.basisMatrix, Matrix.single_apply]
  simp only [h]

end Catalogue
