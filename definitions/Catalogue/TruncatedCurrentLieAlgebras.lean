import Catalogue.SplitSimpleLieAlgebras

/-! The truncated current Lie algebras of split simple type and their bracket: O000203 (Truncated
current Lie algebras of split simple type) and M000453 (Truncated current Lie bracket).

Let `𝔤 := 𝔤_Φ(F)` be the split simple Lie algebra of the Cartan type `Φ` (record O000202), with its
Chevalley basis `b_1, …, b_N`, `N := dim Φ`, as in `Catalogue.SplitSimpleLieAlgebras`. The algebra
`𝔤 ⊗ F[t]/(t^ℓ)` is given by its structure constants in the basis of the elements `b_i ⊗ t^j`,
`0 ≤ j < ℓ`, ordered first by `j` and then by `i`: the element `b_{i+1} ⊗ t^j` has the index
`j N + i` (from `0`), which is `finProdFinEquiv (j, i)`. The bracket is
`[b_i ⊗ t^j, b_k ⊗ t^m] := [b_i, b_k] ⊗ t^{j+m}`, which is `0` when `j + m ≥ ℓ`.

When the structure constants of `𝔤` are alternating and satisfy the Jacobi equations, so do those
of `𝔤 ⊗ F[t]/(t^ℓ)` (`TruncatedCurrentLieAlgebras.currentTensor_lie`), which gives the `LieRing`
and `LieAlgebra` instances for the Cartan types whose instances exist in
`Catalogue.SplitSimpleLieAlgebras`: `A_1`, `A_2`, `A_3`, `B_2`, `B_3`, `C_3`, and `G_2`. For the
other types the instances are missing, as they are for `𝔤`. The record takes `ℓ ≥ 1`; the
definitions make sense for every `ℓ`, and `ℓ = 0` gives the zero algebra. As for `𝔤`, the record's
field of characteristic zero is kept as a parameter, and the structure constants are defined over
every commutative ring. -/

namespace Catalogue

open OpenTanuki Module SplitSimpleLieAlgebras

/-- The structure constants of the current algebra `L ⊗ R[t]/(t^ℓ)` of an algebra `L` with
structure constants `T` in a basis `b_1, …, b_N`, in the basis of the elements `b_{i+1} ⊗ t^j` with
indices `finProdFinEquiv (j, i) = j N + i`: `[b_i ⊗ t^j, b_k ⊗ t^m] := [b_i, b_k] ⊗ t^{j+m}`, which
is `0` when `j + m ≥ ℓ`. -/
def TruncatedCurrentLieAlgebras.currentTensor {R : Type*} [CommRing R] {N : ℕ} (T : Tensor N N N R)
    (ℓ : ℕ) : Tensor (ℓ * N) (ℓ * N) (ℓ * N) R :=
  fun a b c =>
    if ((finProdFinEquiv.symm a).1 : ℕ) + (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm c).1
    then T (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm c).2
    else 0

/-- The structure constants of `𝔤_Φ ⊗ R[t]/(t^ℓ)` over a commutative ring `R`, in the basis
`b_i ⊗ t^j` ordered first by `j` and then by `i`, with `b_1, …, b_N` the Chevalley basis of
`𝔤_Φ`: `[b_i ⊗ t^j, b_k ⊗ t^m] := [b_i, b_k] ⊗ t^{j+m}`, which is `0` when `j + m ≥ ℓ`. -/
def TruncatedCurrentLieAlgebras.tensor (Φ : CartanType) (ℓ : ℕ) (R : Type*) [CommRing R] :
    Tensor (ℓ * dim Φ) (ℓ * dim Φ) (ℓ * dim Φ) R :=
  TruncatedCurrentLieAlgebras.currentTensor (SplitSimpleLieAlgebras.tensor Φ R) ℓ

/-- The truncated current Lie algebra `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` of the split simple Lie algebra of the
Cartan type `Φ` over a field `F` of characteristic zero: the algebra with basis `b_i ⊗ t^j`,
`0 ≤ j < ℓ`, ordered first by `j` and then by `i`, and the bracket
`[b_i ⊗ t^j, b_k ⊗ t^m] := [b_i, b_k] ⊗ t^{j+m} mod t^ℓ` as product. -/
abbrev TruncatedCurrentLieAlgebras (Φ : CartanType) (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    Type _ :=
  StructAlg F (TruncatedCurrentLieAlgebras.tensor Φ ℓ F)

/-- The basis `b_i ⊗ t^j` of `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)`, ordered first by `j` and then by `i`, the
element `b_{i+1} ⊗ t^j` having the index `j N + i` with `N := dim Φ`. -/
noncomputable def TruncatedCurrentLieAlgebras.basis (Φ : CartanType) (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : Basis (Fin (ℓ * dim Φ)) F (TruncatedCurrentLieAlgebras Φ ℓ F) :=
  StructAlg.basis

/-- The bracket of `𝔤_Φ(F) ⊗ F[t]/(t^ℓ)`, the bilinear map `(x, y) ↦ [x, y]`, the product of the
algebra. -/
noncomputable def truncatedCurrentLieBracket (Φ : CartanType) (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] :
    TruncatedCurrentLieAlgebras Φ ℓ F →ₗ[F] TruncatedCurrentLieAlgebras Φ ℓ F →ₗ[F]
      TruncatedCurrentLieAlgebras Φ ℓ F :=
  LinearMap.mul F (TruncatedCurrentLieAlgebras Φ ℓ F)

namespace TruncatedCurrentLieAlgebras

/-- The structure constants at the indices of `b_{i+1} ⊗ t^j`, `b_{k+1} ⊗ t^m`, `b_{o+1} ⊗ t^n`. -/
theorem currentTensor_apply {R : Type*} [CommRing R] {N : ℕ} (T : Tensor N N N R) (ℓ : ℕ)
    (p q r : Fin ℓ × Fin N) :
    currentTensor T ℓ (finProdFinEquiv p) (finProdFinEquiv q) (finProdFinEquiv r) =
      if (p.1 : ℕ) + q.1 = r.1 then T p.2 q.2 r.2 else 0 := by
  simp only [currentTensor, Equiv.symm_apply_apply]

/-- For `ℓ = 1` the structure constants are those of `𝔤_Φ`: the algebra is `𝔤_Φ` itself. -/
theorem tensor_one (Φ : CartanType) (R : Type*) [CommRing R] (i k o : Fin (dim Φ)) :
    tensor Φ 1 R (finProdFinEquiv (0, i)) (finProdFinEquiv (0, k)) (finProdFinEquiv (0, o)) =
      SplitSimpleLieAlgebras.tensor Φ R i k o := by
  simp only [tensor, currentTensor_apply, Fin.val_zero, add_zero, ↓reduceIte]

/-- A sum over the pairs `y = (j, k)` of a product whose first factor vanishes unless `j = u`. -/
theorem sum_prod_ite {R : Type*} [CommRing R] {ℓ N : ℕ} (u : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : P u → u < ℓ) (A B : Fin N → R) :
    ∑ y : Fin ℓ × Fin N, (if u = (y.1 : ℕ) then A y.2 else 0) * (if P y.1 then B y.2 else 0) =
      if P u then ∑ k, A k * B k else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hu : u < ℓ
  · rw [Finset.sum_eq_single ⟨u, hu⟩ (fun j _ hj => Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]) (by simp)]
    by_cases h : P u
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (show u = ((⟨u, hu⟩ : Fin ℓ) : ℕ) from rfl),
        ite_eq_left (show P ((⟨u, hu⟩ : Fin ℓ) : ℕ) from h)]
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right (show ¬P ((⟨u, hu⟩ : Fin ℓ) : ℕ) from h), mul_zero]
  · rw [ite_eq_right (fun h => hu (hP h))]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (fun h => hu (by rw [h]; exact j.2)), zero_mul]

/-- When the structure constants `T` of `L` are alternating and satisfy the Jacobi equations, so
are and do those of `L ⊗ R[t]/(t^ℓ)`. -/
theorem currentTensor_lie {R : Type*} [CommRing R] {N : ℕ} {T : Tensor N N N R} (ℓ : ℕ)
    (hdiag : ∀ a c, T a a c = 0) (hanti : ∀ a b c, T a b c = -T b a c)
    (hjac : ∀ a b c e, ∑ m, T b c m * T a m e = ∑ m, T a b m * T m c e + ∑ m, T a c m * T b m e) :
    (∀ a c, currentTensor T ℓ a a c = 0) ∧
      (∀ a b c, currentTensor T ℓ a b c = -currentTensor T ℓ b a c) ∧
      (∀ a b c e, ∑ m, currentTensor T ℓ b c m * currentTensor T ℓ a m e =
        ∑ m, currentTensor T ℓ a b m * currentTensor T ℓ m c e +
          ∑ m, currentTensor T ℓ a c m * currentTensor T ℓ b m e) := by
  refine ⟨fun a c => ?_, fun a b c => ?_, fun a b c e => ?_⟩
  · obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨r, rfl⟩ := finProdFinEquiv.surjective c
    rw [currentTensor_apply, hdiag, ite_self]
  · obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨r, rfl⟩ := finProdFinEquiv.surjective c
    rw [currentTensor_apply, currentTensor_apply, add_comm (q.1 : ℕ), hanti]
    split_ifs <;> simp
  · obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨r, rfl⟩ := finProdFinEquiv.surjective c
    obtain ⟨s, rfl⟩ := finProdFinEquiv.surjective e
    simp only [← Equiv.sum_comp finProdFinEquiv, currentTensor_apply]
    have hs : (s.1 : ℕ) < ℓ := s.1.2
    rw [sum_prod_ite ((q.1 : ℕ) + r.1) (fun x => (p.1 : ℕ) + x = s.1) (fun h => by omega)
        (fun k => T q.2 r.2 k) (fun k => T p.2 k s.2),
      sum_prod_ite ((p.1 : ℕ) + q.1) (fun x => x + (r.1 : ℕ) = s.1) (fun h => by omega)
        (fun k => T p.2 q.2 k) (fun k => T k r.2 s.2),
      sum_prod_ite ((p.1 : ℕ) + r.1) (fun x => (q.1 : ℕ) + x = s.1) (fun h => by omega)
        (fun k => T p.2 r.2 k) (fun k => T q.2 k s.2)]
    by_cases h : (p.1 : ℕ) + (q.1 + r.1) = s.1
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hjac p.2 q.2 r.2 s.2
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the structure constants of
`𝔤_Φ ⊗ R[t]/(t^ℓ)` are alternating and satisfy the Jacobi equations. -/
theorem tensor_lie_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) (ℓ : ℕ) (R : Type*)
    [CommRing R] :
    (∀ a c, tensor t ℓ R a a c = 0) ∧ (∀ a b c, tensor t ℓ R a b c = -tensor t ℓ R b a c) ∧
      (∀ a b c e, ∑ m, tensor t ℓ R b c m * tensor t ℓ R a m e =
        ∑ m, tensor t ℓ R a b m * tensor t ℓ R m c e +
          ∑ m, tensor t ℓ R a c m * tensor t ℓ R b m e) :=
  currentTensor_lie ℓ (SplitSimpleLieAlgebras.tensor_lie_of_lieCheck h R).1
    (SplitSimpleLieAlgebras.tensor_lie_of_lieCheck h R).2.1
    (SplitSimpleLieAlgebras.tensor_lie_of_lieCheck h R).2.2

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the bracket of
`𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` is alternating. -/
theorem mul_self_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) {ℓ : ℕ} {F : Type*} [Field F]
    [CharZero F] (x : TruncatedCurrentLieAlgebras t ℓ F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun i j k => (tensor_lie_of_lieCheck h ℓ F).2.1 j i k)
    (tensor_lie_of_lieCheck h ℓ F).1 x

/-- For a Cartan type whose brackets pass `SplitSimpleLie.lieCheck`, the bracket of
`𝔤_Φ(F) ⊗ F[t]/(t^ℓ)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz_of_lieCheck {t : CartanType}
    (h : SplitSimpleLie.lieCheck (dim t) (bracketBasis t) = true) {ℓ : ℕ} {F : Type*} [Field F]
    [CharZero F] (x y z : TruncatedCurrentLieAlgebras t ℓ F) :
    x * (y * z) = x * y * z + y * (x * z) :=
  StructAlg.leibniz_of_tensor (tensor_lie_of_lieCheck h ℓ F).2.2 x y z

end TruncatedCurrentLieAlgebras

/-- `𝔤_{A_1}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingA1 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.A 1) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A1)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A1)

/-- `𝔤_{A_1}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraA1 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.A 1) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A1)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A1)

/-- `𝔤_{A_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingA2 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.A 2) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A2)

/-- `𝔤_{A_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraA2 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.A 2) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A2)

/-- `𝔤_{A_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingA3 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.A 3) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A3)

/-- `𝔤_{A_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraA3 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.A 3) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_A3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_A3)

/-- `𝔤_{B_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingB2 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.B 2) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_B2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_B2)

/-- `𝔤_{B_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraB2 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.B 2) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_B2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_B2)

/-- `𝔤_{B_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingB3 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.B 3) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_B3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_B3)

/-- `𝔤_{B_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraB3 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.B 3) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_B3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_B3)

/-- `𝔤_{C_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingC3 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras (.C 3) ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_C3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_C3)

/-- `𝔤_{C_3}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraC3 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras (.C 3) ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_C3)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_C3)

/-- `𝔤_{G_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie ring whose bracket is its product. -/
instance TruncatedCurrentLieAlgebras.instLieRingG2 (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    LieRing (TruncatedCurrentLieAlgebras .G2 ℓ F) :=
  StructAlg.lieRing (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_G2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_G2)

/-- `𝔤_{G_2}(F) ⊗ F[t]/(t^ℓ)` is a Lie algebra over `F`. -/
instance TruncatedCurrentLieAlgebras.instLieAlgebraG2 (ℓ : ℕ) (F : Type*) [Field F]
    [CharZero F] : LieAlgebra F (TruncatedCurrentLieAlgebras .G2 ℓ F) :=
  StructAlg.lieAlgebra (TruncatedCurrentLieAlgebras.mul_self_of_lieCheck lieCheck_G2)
    (TruncatedCurrentLieAlgebras.leibniz_of_lieCheck lieCheck_G2)

end Catalogue
