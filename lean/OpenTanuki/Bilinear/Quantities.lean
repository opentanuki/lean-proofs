import OpenTanuki.Algebra.Structure
import OpenTanuki.Border.Transform
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! The border rank of a bilinear map `f : M → N → P` over a field and its numbers of products
over a commutative ring, defined without a choice of bases.

The border rank of `f` is the border rank of its coordinate tensor in any bases. A change of
bases transforms the coordinate tensor by invertible matrices on the three modes, and border
rank does not increase under linear maps on the modes, so the value does not depend on the
bases. Border rank is at most rank.

The coordinate polynomials of `f` in bases `bM`, `bN`, and `bP` are the outputs
`∑ i j, T i j o * x i * y j` of its coordinate tensor `T` on two blocks of variables. Another
choice of bases substitutes linear forms for the variables and takes linear combinations of the
outputs. Linear operations cost no products, so the number of products of a straight-line
program and of a quadratic algorithm for the coordinate polynomials does not depend on the
bases. Over every commutative ring with the strong rank condition the product counts lie
between half the rank and the rank, and a program for the coordinate polynomials in any bases
performs at least as many operations as the least number of products.

For a bilinear map `(x, y) ↦ T.eval x y` between coordinate spaces the coordinate tensor in
the standard bases is `T`, and for the multiplication of an algebra with a basis `b` it is the
structure tensor of `b`. In both cases every quantity equals the corresponding quantity of the
tensor. -/

namespace OpenTanuki

open Module MvPolynomial Finset

/-! ### Coordinate tensors in standard bases -/

section Coordinates

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The coordinate tensor of a bilinear map between coordinate spaces that evaluates `T` is `T`
in the standard bases. -/
theorem bilinearTensor_basisFun_of_eval (T : Tensor m n k R)
    (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) (hf : ∀ x y, f x y = T.eval x y) :
    bilinearTensor (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin k)) f =
      T := by
  funext i j o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, hf, Tensor.eval_single]

end Coordinates

/-! ### Border rank -/

section BorderRank

variable {F : Type*} [Field F] {m n k m' n' k' d r : ℕ}
variable {M N P M' N' P' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [AddCommGroup M'] [Module F M'] [AddCommGroup N'] [Module F N']
  [AddCommGroup P'] [Module F P']

/-- Composition with linear maps never raises the border rank of the coordinate tensor. -/
theorem borderRank_bilinearTensor_comp_le (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (bM' : Basis (Fin m') F M') (bN' : Basis (Fin n') F N')
    (bP' : Basis (Fin k') F P') (f : M →ₗ[F] N →ₗ[F] P) (f' : M' →ₗ[F] N' →ₗ[F] P')
    (g₁ : M' →ₗ[F] M) (g₂ : N' →ₗ[F] N) (h : P →ₗ[F] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) :
    borderRank (bilinearTensor bM' bN' bP' f') ≤ borderRank (bilinearTensor bM bN bP f) := by
  rw [bilinearTensor_comp bM bN bP bM' bN' bP' f f' g₁ g₂ h hf]
  exact borderRank_transform_le _ _ _ _

/-- The border rank of the coordinate tensor does not depend on the bases. -/
theorem borderRank_bilinearTensor_eq (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (bM' : Basis (Fin m') F M) (bN' : Basis (Fin n') F N)
    (bP' : Basis (Fin k') F P) (f : M →ₗ[F] N →ₗ[F] P) :
    borderRank (bilinearTensor bM' bN' bP' f) = borderRank (bilinearTensor bM bN bP f) :=
  le_antisymm
    (borderRank_bilinearTensor_comp_le bM bN bP bM' bN' bP' f f LinearMap.id LinearMap.id
      LinearMap.id fun _ _ => rfl)
    (borderRank_bilinearTensor_comp_le bM' bN' bP' bM bN bP f f LinearMap.id LinearMap.id
      LinearMap.id fun _ _ => rfl)

variable [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- The border rank of a bilinear map between finite-dimensional vector spaces. -/
noncomputable def bilinearBorderRank (f : M →ₗ[F] N →ₗ[F] P) : ℕ :=
  borderRank (bilinearTensor (Module.finBasis F M) (Module.finBasis F N) (Module.finBasis F P) f)

/-- The border rank of a bilinear map is the border rank of its coordinate tensor in any
bases. -/
theorem bilinearBorderRank_eq (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P) :
    bilinearBorderRank f = borderRank (bilinearTensor bM bN bP f) :=
  borderRank_bilinearTensor_eq bM bN bP _ _ _ f

/-- Border rank is at most rank. -/
theorem bilinearBorderRank_le_bilinearRank (f : M →ₗ[F] N →ₗ[F] P) :
    bilinearBorderRank f ≤ bilinearRank f :=
  borderRank_le_tensorRank _

/-- A border rank bound of a bilinear map is a border rank bound of its coordinate tensor in any
bases. -/
theorem bilinearBorderRank_le_iff (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P) :
    bilinearBorderRank f ≤ r ↔ BorderRankLE (bilinearTensor bM bN bP f) r := by
  rw [bilinearBorderRank_eq bM bN bP f, borderRank_le_iff]

/-- A decomposition of the coordinate tensor bounds the border rank. -/
theorem bilinearBorderRank_le_of_decomposition (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P)
    (D : Decomposition (bilinearTensor bM bN bP f) r) : bilinearBorderRank f ≤ r := by
  rw [bilinearBorderRank_eq bM bN bP f]
  exact borderRank_le_of_decomposition D

variable [Module.Finite F M'] [Module.Finite F N'] [Module.Finite F P']

/-- A bilinear map obtained from `f` by composition with linear maps has border rank at most
that of `f`. -/
theorem bilinearBorderRank_comp_le (f : M →ₗ[F] N →ₗ[F] P) (f' : M' →ₗ[F] N' →ₗ[F] P')
    (g₁ : M' →ₗ[F] M) (g₂ : N' →ₗ[F] N) (h : P →ₗ[F] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) : bilinearBorderRank f' ≤ bilinearBorderRank f :=
  borderRank_bilinearTensor_comp_le _ _ _ _ _ _ f f' g₁ g₂ h hf

/-- Isomorphic bilinear maps have equal border rank. -/
theorem bilinearBorderRank_congr (f : M →ₗ[F] N →ₗ[F] P) (f' : M' →ₗ[F] N' →ₗ[F] P')
    (eM : M ≃ₗ[F] M') (eN : N ≃ₗ[F] N') (eP : P ≃ₗ[F] P')
    (hf : ∀ x y, f' (eM x) (eN y) = eP (f x y)) : bilinearBorderRank f' = bilinearBorderRank f := by
  rw [bilinearBorderRank_eq ((Module.finBasis F M).map eM) ((Module.finBasis F N).map eN)
    ((Module.finBasis F P).map eP) f', bilinearTensor_congr _ _ _ f f' eM eN eP hf]
  rfl

/-- The border rank of a bilinear map between coordinate spaces that evaluates `T` is the border
rank of `T`. -/
theorem bilinearBorderRank_of_eval (T : Tensor m n k F)
    (f : (Fin m → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin k → F)) (hf : ∀ x y, f x y = T.eval x y) :
    bilinearBorderRank f = borderRank T := by
  rw [bilinearBorderRank_eq (Pi.basisFun F (Fin m)) (Pi.basisFun F (Fin n))
    (Pi.basisFun F (Fin k)), bilinearTensor_basisFun_of_eval T f hf]

variable {A : Type*} [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A]
  [IsScalarTower F A A] [Module.Finite F A]

/-- The border rank of the multiplication of an algebra is the border rank of its structure
tensor in any basis. -/
theorem bilinearBorderRank_mul_eq (b : Basis (Fin d) F A) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (structureTensor b) :=
  bilinearBorderRank_eq b b b _

end BorderRank

/-! ### Products of straight-line programs and quadratic algorithms -/

namespace StraightLine

variable {R : Type*} [CommRing R] {n n' m l d d' r : ℕ}

/-- The instruction that reads the wires `e i` in place of the wires `i`. -/
def Instr.mapWires (e : Fin m → Fin l) : Instr R m → Instr R l
  | .const c => .const c
  | .add i j => .add (e i) (e j)
  | .sub i j => .sub (e i) (e j)
  | .smul c i => .smul c (e i)
  | .mul i j => .mul (e i) (e j)

/-- Renaming the wires that an instruction reads renames the values it reads. -/
theorem Instr.eval_mapWires {A : Type*} [CommRing A] [Algebra R A] (e : Fin m → Fin l)
    (v : Fin l → A) (ins : Instr R m) : (ins.mapWires e).eval v = ins.eval (v ∘ e) := by
  cases ins <;> rfl

omit [CommRing R] in
/-- Renaming the wires that an instruction reads keeps its weight. -/
theorem Instr.cost_mapWires (w : Costs) (e : Fin m → Fin l) (ins : Instr R m) :
    (ins.mapWires e).cost w = ins.cost w := by
  cases ins <;> rfl

/-- Running `P` on chosen wires `w` of a program `Q`: some program extends `Q` by the
instructions of `P`, at the cost of `Q` plus the cost of `P`, and carries every value of `P`
on a wire. -/
theorem Program.exists_extend (wt : Costs) {A : Type*} [CommRing A] [Algebra R A]
    (x : Fin n' → A) {l₀ : ℕ} (Q : Program R n' l₀) (w : Fin n → Fin l₀) (P : Program R n m) :
    ∃ (l : ℕ) (Q' : Program R n' l) (e : Fin m → Fin l), Q'.cost wt = Q.cost wt + P.cost wt ∧
      ∀ i, Q'.run x (e i) = P.run (fun j => Q.run x (w j)) i := by
  induction P with
  | input => exact ⟨l₀, Q, w, by simp only [Program.cost, Nat.add_zero], fun _ => rfl⟩
  | step P ins ih =>
    obtain ⟨l, Q', e, hc, he⟩ := ih
    refine ⟨l + 1, Q'.step (ins.mapWires e),
      Fin.snoc (α := fun _ => Fin (l + 1)) (fun i => Fin.castSucc (e i)) (Fin.last l), ?_, ?_⟩
    · simp only [Program.cost, hc, Instr.cost_mapWires, Nat.add_assoc]
    · have hv : Q'.run x ∘ e = P.run (fun j => Q.run x (w j)) := funext he
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Program.run, Fin.snoc_last, Instr.eval_mapWires, hv]
      · simp only [Program.run, Fin.snoc_castSucc, he]

/-- Substituting linear forms for the variables and taking linear combinations of the outputs
costs no products. -/
theorem ComputableWithin.subst {f : Fin d → MvPolynomial (Fin n) R} {c : ℕ}
    (hf : ComputableWithin Costs.multiplicative f c) (L : Fin n → MvPolynomial (Fin n') R)
    (hL : ∀ i, L i ∈ Submodule.span R (Set.range X)) (g : Fin d' → MvPolynomial (Fin n') R)
    (hg : ∀ o, g o ∈ Submodule.span R (Set.range fun o => aeval L (f o))) :
    ComputableWithin Costs.multiplicative g c := by
  let P₀ : Program R n' n' := .input
  obtain ⟨l₀, S₀, w, hS₀, hw⟩ := P₀.exists_append_outputs L hL
  obtain ⟨m, P, outs, hP, hc⟩ := hf
  obtain ⟨l, Q, e, hQ, he⟩ := Program.exists_extend Costs.multiplicative
    (X : Fin n' → MvPolynomial (Fin n') R) (P₀.append S₀) w P
  have hval (o : Fin d) : aeval L (f o) ∈ Q.valueSpan := by
    apply Submodule.subset_span
    refine ⟨e (outs o), ?_⟩
    rw [he, ← hP.run_eq]
    congr 1
    funext j
    exact hw j
  have hg' (o : Fin d') : g o ∈ Q.valueSpan := by
    refine Submodule.span_le.mpr ?_ (hg o)
    rintro _ ⟨o, rfl⟩
    exact hval o
  obtain ⟨l', S, outs', hS, hcomp⟩ := Q.exists_append_outputs g hg'
  refine ⟨l', Q.append S, outs', hcomp, ?_⟩
  rw [Program.cost_append, hS, Nat.add_zero, hQ, Program.cost_append, hS₀]
  simpa only [P₀, Program.cost, Nat.zero_add] using hc

/-- Substituting linear forms for the variables and taking linear combinations of the outputs
of a quadratic algorithm gives a quadratic algorithm with the same products. -/
theorem QuadraticWithin.subst {f : Fin d → MvPolynomial (Fin n) R} (hf : QuadraticWithin f r)
    (L : Fin n → MvPolynomial (Fin n') R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (g : Fin d' → MvPolynomial (Fin n') R)
    (hg : ∀ o, g o ∈ Submodule.span R (Set.range fun o => aeval L (f o))) :
    QuadraticWithin g r := by
  obtain ⟨a, b, ha, hb, hspan⟩ := hf
  refine ⟨fun t => aeval L (a t), fun t => aeval L (b t), fun t => ?_, fun t => ?_, fun o => ?_⟩
  · simpa only [mul_one] using (ha t).aeval L hL
  · simpa only [mul_one] using (hb t).aeval L hL
  · refine Submodule.span_le.mpr ?_ (hg o)
    rintro _ ⟨o, rfl⟩
    have h := Submodule.mem_map_of_mem (f := (aeval L).toLinearMap) (hspan o)
    rw [Submodule.map_span, ← Set.range_comp] at h
    simp only [Function.comp_def, AlgHom.toLinearMap_apply, map_mul] at h
    exact h

end StraightLine

section Polynomials

open StraightLine

variable {R : Type*} [CommRing R] {m n k m' n' k' r : ℕ}

private theorem sum_comm_five {β α₁ α₂ α₃ α₄ α₅ : Type*} [AddCommMonoid β] [Fintype α₁]
    [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype α₅] (f : α₁ → α₂ → α₃ → α₄ → α₅ → β) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ c, ∑ d, ∑ b, ∑ a, f a b c d e :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := sum_comm
    _ = ∑ e, ∑ a, ∑ c, ∑ b, ∑ d, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ a, ∑ c, ∑ d, ∑ b, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ c, ∑ a, ∑ d, ∑ b, f a b c d e := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ c, ∑ d, ∑ a, ∑ b, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ c, ∑ d, ∑ b, ∑ a, f a b c d e :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- The linear forms that `Tensor.transform` substitutes for the two blocks of variables. -/
noncomputable def Tensor.transformSubst (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) : Fin (m + n) → MvPolynomial (Fin (m' + n')) R :=
  Fin.append (fun i => ∑ i', C (P i' i) * X (Fin.castAdd n' i'))
    (fun j => ∑ j', C (Q j' j) * X (Fin.natAdd m' j'))

theorem Tensor.transformSubst_isHomogeneous (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (i : Fin (m + n)) :
    (Tensor.transformSubst P Q i).IsHomogeneous 1 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Tensor.transformSubst, Fin.append_left]
    exact IsHomogeneous.sum _ _ _ fun i' _ => isHomogeneous_C_mul_X _ _
  · simp only [Tensor.transformSubst, Fin.append_right]
    exact IsHomogeneous.sum _ _ _ fun j' _ => isHomogeneous_C_mul_X _ _

/-- The coordinate polynomials of `T.transform P Q S` are linear combinations, with the
coefficients of `S`, of the coordinate polynomials of `T` after the substitution
`Tensor.transformSubst P Q`. -/
theorem Tensor.bilinearPolynomial_transform (T : Tensor m n k R) (P : Matrix (Fin m') (Fin m) R)
    (Q : Matrix (Fin n') (Fin n) R) (S : Matrix (Fin k') (Fin k) R) (o' : Fin k') :
    (T.transform P Q S).bilinearPolynomial o' =
      ∑ o, S o' o • aeval (Tensor.transformSubst P Q) (T.bilinearPolynomial o) := by
  simp only [Tensor.transformSubst, Tensor.aeval_bilinearPolynomial]
  simp only [Tensor.bilinearPolynomial, Tensor.eval, Tensor.transform_apply, algebraMap_eq,
    smul_eq_C_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine (sum_comm_five _).trans
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

/-- The coordinate polynomials of `T.transform P Q S` lie in the span of the coordinate
polynomials of `T` after a linear substitution. -/
theorem Tensor.bilinearPolynomial_transform_mem (T : Tensor m n k R)
    (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R)
    (S : Matrix (Fin k') (Fin k) R) (o' : Fin k') :
    (T.transform P Q S).bilinearPolynomial o' ∈ Submodule.span R
      (Set.range fun o => aeval (Tensor.transformSubst P Q) (T.bilinearPolynomial o)) := by
  rw [Tensor.bilinearPolynomial_transform]
  exact Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)

/-- A decomposition of length `r` gives a quadratic algorithm with `r` products. -/
theorem Tensor.quadraticWithin_of_decomposition {T : Tensor m n k R} (D : Decomposition T r) :
    QuadraticWithin T.bilinearPolynomial r := by
  let a (t : Fin r) : MvPolynomial (Fin (m + n)) R := ∑ i, C (D.a t i) * X (Fin.castAdd n i)
  let b (t : Fin r) : MvPolynomial (Fin (m + n)) R := ∑ j, C (D.b t j) * X (Fin.natAdd m j)
  refine ⟨a, b, fun t => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _,
    fun t => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, fun o => ?_⟩
  have he : T.bilinearPolynomial o = ∑ t, D.c t o • (a t * b t) := by
    unfold Tensor.bilinearPolynomial
    rw [(D.map C).eval_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [dot, Decomposition.map, a, b, Algebra.smul_def, algebraMap_eq]
    exact mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Some quadratic algorithm computes the coordinate polynomials of a tensor. -/
theorem Tensor.exists_quadraticWithin_bilinearPolynomial (T : Tensor m n k R) :
    ∃ r, QuadraticWithin T.bilinearPolynomial r :=
  ⟨_, Tensor.quadraticWithin_of_decomposition (Classical.choice (hasDecomposition_tensorRank T))⟩

/-- A quadratic algorithm needs at least as many products as a straight-line program. -/
theorem Tensor.multiplicativeComplexity_le_quadraticComplexity (T : Tensor m n k R) :
    multiplicativeComplexity T.bilinearPolynomial ≤ quadraticComplexity T.bilinearPolynomial := by
  obtain ⟨r, hr⟩ := T.exists_quadraticWithin_bilinearPolynomial
  have h : QuadraticWithin T.bilinearPolynomial (quadraticComplexity T.bilinearPolynomial) :=
    Nat.sInf_mem (s := {r | QuadraticWithin T.bilinearPolynomial r}) ⟨r, hr⟩
  exact (complexity_le_iff ⟨_, h.computableWithin⟩).mpr h.computableWithin

/-- A quadratic algorithm for a tensor needs at most its rank of products. -/
theorem Tensor.quadraticComplexity_le_tensorRank (T : Tensor m n k R) :
    quadraticComplexity T.bilinearPolynomial ≤ tensorRank T :=
  quadraticComplexity_le
    (Tensor.quadraticWithin_of_decomposition (Classical.choice (hasDecomposition_tensorRank T)))

/-- Linear maps on the three modes never raise the number of products of a straight-line
program. -/
theorem Tensor.multiplicativeComplexity_transform_le (T : Tensor m n k R)
    (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R)
    (S : Matrix (Fin k') (Fin k) R) :
    multiplicativeComplexity (T.transform P Q S).bilinearPolynomial ≤
      multiplicativeComplexity T.bilinearPolynomial := by
  have hT : ComputableWithin Costs.multiplicative T.bilinearPolynomial
      (multiplicativeComplexity T.bilinearPolynomial) :=
    Nat.sInf_mem (T.exists_computableWithin_bilinearPolynomial Costs.multiplicative)
  exact (complexity_le_iff ((T.transform P Q S).exists_computableWithin_bilinearPolynomial _)).mpr
    (hT.subst _ (fun i => by
      rw [← homogeneousSubmodule_one_eq_span_X]
      exact Tensor.transformSubst_isHomogeneous P Q i) _
      (Tensor.bilinearPolynomial_transform_mem T P Q S))

/-- Linear maps on the three modes never raise the number of products of a quadratic
algorithm. -/
theorem Tensor.quadraticComplexity_transform_le (T : Tensor m n k R)
    (P : Matrix (Fin m') (Fin m) R) (Q : Matrix (Fin n') (Fin n) R)
    (S : Matrix (Fin k') (Fin k) R) :
    quadraticComplexity (T.transform P Q S).bilinearPolynomial ≤
      quadraticComplexity T.bilinearPolynomial := by
  have hT : QuadraticWithin T.bilinearPolynomial (quadraticComplexity T.bilinearPolynomial) :=
    Nat.sInf_mem T.exists_quadraticWithin_bilinearPolynomial
  exact quadraticComplexity_le (hT.subst _ (Tensor.transformSubst_isHomogeneous P Q) _
    (Tensor.bilinearPolynomial_transform_mem T P Q S))

variable {M N P M' N' P' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup P'] [Module R P']

/-- Composition with linear maps never raises the number of products of a straight-line
program for the coordinate polynomials. -/
theorem multiplicativeComplexity_bilinearTensor_comp_le (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M')
    (bN' : Basis (Fin n') R N') (bP' : Basis (Fin k') R P') (f : M →ₗ[R] N →ₗ[R] P)
    (f' : M' →ₗ[R] N' →ₗ[R] P') (g₁ : M' →ₗ[R] M) (g₂ : N' →ₗ[R] N) (h : P →ₗ[R] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) :
    multiplicativeComplexity (bilinearTensor bM' bN' bP' f').bilinearPolynomial ≤
      multiplicativeComplexity (bilinearTensor bM bN bP f).bilinearPolynomial := by
  rw [bilinearTensor_comp bM bN bP bM' bN' bP' f f' g₁ g₂ h hf]
  exact Tensor.multiplicativeComplexity_transform_le _ _ _ _

/-- Composition with linear maps never raises the number of products of a quadratic algorithm
for the coordinate polynomials. -/
theorem quadraticComplexity_bilinearTensor_comp_le (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M')
    (bN' : Basis (Fin n') R N') (bP' : Basis (Fin k') R P') (f : M →ₗ[R] N →ₗ[R] P)
    (f' : M' →ₗ[R] N' →ₗ[R] P') (g₁ : M' →ₗ[R] M) (g₂ : N' →ₗ[R] N) (h : P →ₗ[R] P')
    (hf : ∀ x y, f' x y = h (f (g₁ x) (g₂ y))) :
    quadraticComplexity (bilinearTensor bM' bN' bP' f').bilinearPolynomial ≤
      quadraticComplexity (bilinearTensor bM bN bP f).bilinearPolynomial := by
  rw [bilinearTensor_comp bM bN bP bM' bN' bP' f f' g₁ g₂ h hf]
  exact Tensor.quadraticComplexity_transform_le _ _ _ _

/-- The number of products of a straight-line program for the coordinate polynomials does not
depend on the bases. -/
theorem multiplicativeComplexity_bilinearTensor_eq (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M)
    (bN' : Basis (Fin n') R N) (bP' : Basis (Fin k') R P) (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearTensor bM' bN' bP' f).bilinearPolynomial =
      multiplicativeComplexity (bilinearTensor bM bN bP f).bilinearPolynomial :=
  le_antisymm
    (multiplicativeComplexity_bilinearTensor_comp_le bM bN bP bM' bN' bP' f f LinearMap.id
      LinearMap.id LinearMap.id fun _ _ => rfl)
    (multiplicativeComplexity_bilinearTensor_comp_le bM' bN' bP' bM bN bP f f LinearMap.id
      LinearMap.id LinearMap.id fun _ _ => rfl)

/-- The number of products of a quadratic algorithm for the coordinate polynomials does not
depend on the bases. -/
theorem quadraticComplexity_bilinearTensor_eq (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (bM' : Basis (Fin m') R M)
    (bN' : Basis (Fin n') R N) (bP' : Basis (Fin k') R P) (f : M →ₗ[R] N →ₗ[R] P) :
    quadraticComplexity (bilinearTensor bM' bN' bP' f).bilinearPolynomial =
      quadraticComplexity (bilinearTensor bM bN bP f).bilinearPolynomial :=
  le_antisymm
    (quadraticComplexity_bilinearTensor_comp_le bM bN bP bM' bN' bP' f f LinearMap.id
      LinearMap.id LinearMap.id fun _ _ => rfl)
    (quadraticComplexity_bilinearTensor_comp_le bM' bN' bP' bM bN bP f f LinearMap.id
      LinearMap.id LinearMap.id fun _ _ => rfl)

variable [StrongRankCondition R] [Module.Free R M] [Module.Finite R M] [Module.Free R N]
  [Module.Finite R N] [Module.Free R P] [Module.Finite R P]

/-- The coordinate polynomials of a bilinear map in the bases `Module.finBasis`: the output `o`
is `∑ i j, T i j o * X i * X (finrank M + j)` for the coordinate tensor `T`. -/
noncomputable def bilinearPolynomials (f : M →ₗ[R] N →ₗ[R] P) :
    Fin (finrank R P) → MvPolynomial (Fin (finrank R M + finrank R N)) R :=
  (bilinearTensor (Module.finBasis R M) (Module.finBasis R N) (Module.finBasis R P)
    f).bilinearPolynomial

/-- The number of products of a straight-line program for the coordinate polynomials of a
bilinear map is that for its coordinate tensor in any bases. -/
theorem multiplicativeComplexity_bilinearPolynomials (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) =
      multiplicativeComplexity (bilinearTensor bM bN bP f).bilinearPolynomial :=
  multiplicativeComplexity_bilinearTensor_eq bM bN bP _ _ _ f

/-- The number of products of a quadratic algorithm for the coordinate polynomials of a
bilinear map is that for its coordinate tensor in any bases. -/
theorem quadraticComplexity_bilinearPolynomials (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) :
    quadraticComplexity (bilinearPolynomials f) =
      quadraticComplexity (bilinearTensor bM bN bP f).bilinearPolynomial :=
  quadraticComplexity_bilinearTensor_eq bM bN bP _ _ _ f

/-- Some straight-line program computes the coordinate polynomials of a bilinear map. -/
theorem exists_computableWithin_bilinearPolynomials (f : M →ₗ[R] N →ₗ[R] P) (w : Costs) :
    ∃ c, ComputableWithin w (bilinearPolynomials f) c :=
  Tensor.exists_computableWithin_bilinearPolynomial _ w

/-- Some quadratic algorithm computes the coordinate polynomials of a bilinear map. -/
theorem exists_quadraticWithin_bilinearPolynomials (f : M →ₗ[R] N →ₗ[R] P) :
    ∃ r, QuadraticWithin (bilinearPolynomials f) r :=
  Tensor.exists_quadraticWithin_bilinearPolynomial _

/-- A straight-line program for a bilinear map needs at most its rank of products. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_bilinearRank (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) ≤ bilinearRank f :=
  multiplicativeComplexity_bilinearPolynomial_le _

/-- A quadratic algorithm for a bilinear map needs at most its rank of products. -/
theorem quadraticComplexity_bilinearPolynomials_le_bilinearRank (f : M →ₗ[R] N →ₗ[R] P) :
    quadraticComplexity (bilinearPolynomials f) ≤ bilinearRank f :=
  Tensor.quadraticComplexity_le_tensorRank _

/-- A straight-line program for a bilinear map with `C` products gives a decomposition of
length `2 C`. -/
theorem bilinearRank_le_two_mul_multiplicativeComplexity (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ 2 * multiplicativeComplexity (bilinearPolynomials f) :=
  tensorRank_le_twice_multiplicativeComplexity _

/-- A quadratic algorithm needs at least as many products as a straight-line program. -/
theorem multiplicativeComplexity_le_quadraticComplexity_bilinearPolynomials
    (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) ≤
      quadraticComplexity (bilinearPolynomials f) :=
  Tensor.multiplicativeComplexity_le_quadraticComplexity _

/-- A quadratic algorithm for a bilinear map with `C` products gives a decomposition of length
`2 C`. -/
theorem bilinearRank_le_two_mul_quadraticComplexity (f : M →ₗ[R] N →ₗ[R] P) :
    bilinearRank f ≤ 2 * quadraticComplexity (bilinearPolynomials f) :=
  (bilinearRank_le_two_mul_multiplicativeComplexity f).trans
    (Nat.mul_le_mul_left 2 (multiplicativeComplexity_le_quadraticComplexity_bilinearPolynomials f))

/-- A decomposition of the coordinate tensor in any bases gives a straight-line program with as
many products. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_of_decomposition (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P)
    (D : Decomposition (bilinearTensor bM bN bP f) r) :
    multiplicativeComplexity (bilinearPolynomials f) ≤ r := by
  rw [multiplicativeComplexity_bilinearPolynomials bM bN bP f]
  exact complexity_le_iff ⟨r, computableWithin_of_decomposition D⟩ |>.mpr
    (computableWithin_of_decomposition D)

/-- A decomposition of the coordinate tensor in any bases gives a quadratic algorithm with as
many products. -/
theorem quadraticComplexity_bilinearPolynomials_le_of_decomposition (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P)
    (D : Decomposition (bilinearTensor bM bN bP f) r) :
    quadraticComplexity (bilinearPolynomials f) ≤ r := by
  rw [quadraticComplexity_bilinearPolynomials bM bN bP f]
  exact quadraticComplexity_le (Tensor.quadraticWithin_of_decomposition D)

/-- A program for the coordinate polynomials in any bases performs at least as many operations as
the number of products of a bilinear map. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_totalComplexity (bM : Basis (Fin m) R M)
    (bN : Basis (Fin n) R N) (bP : Basis (Fin k) R P) (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) ≤
      totalComplexity (bilinearTensor bM bN bP f).bilinearPolynomial := by
  rw [multiplicativeComplexity_bilinearPolynomials bM bN bP f]
  exact Tensor.multiplicativeComplexity_le_totalComplexity _

/-- Half a lower bound on the rank, rounded up, bounds the number of products from below. -/
theorem le_multiplicativeComplexity_bilinearPolynomials_of_le_bilinearRank
    (f : M →ₗ[R] N →ₗ[R] P) {r : ℕ} (h : r ≤ bilinearRank f) :
    (r + 1) / 2 ≤ multiplicativeComplexity (bilinearPolynomials f) := by
  have h2 := bilinearRank_le_two_mul_multiplicativeComplexity f
  omega

/-- The number of products of a straight-line program for a bilinear map between coordinate
spaces that evaluates `T` is that for `T`. -/
theorem multiplicativeComplexity_bilinearPolynomials_of_eval (T : Tensor m n k R)
    (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) (hf : ∀ x y, f x y = T.eval x y) :
    multiplicativeComplexity (bilinearPolynomials f) =
      multiplicativeComplexity T.bilinearPolynomial := by
  rw [multiplicativeComplexity_bilinearPolynomials (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n))
    (Pi.basisFun R (Fin k)), bilinearTensor_basisFun_of_eval T f hf]

/-- The number of products of a quadratic algorithm for a bilinear map between coordinate
spaces that evaluates `T` is that for `T`. -/
theorem quadraticComplexity_bilinearPolynomials_of_eval (T : Tensor m n k R)
    (f : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin k → R)) (hf : ∀ x y, f x y = T.eval x y) :
    quadraticComplexity (bilinearPolynomials f) = quadraticComplexity T.bilinearPolynomial := by
  rw [quadraticComplexity_bilinearPolynomials (Pi.basisFun R (Fin m)) (Pi.basisFun R (Fin n))
    (Pi.basisFun R (Fin k)), bilinearTensor_basisFun_of_eval T f hf]

variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A] {d : ℕ}

/-- The number of products of a straight-line program for the multiplication of an algebra is
that for its structure tensor in any basis. -/
theorem multiplicativeComplexity_bilinearPolynomials_mul (b : Basis (Fin d) R A) :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul R A)) =
      multiplicativeComplexity (structureTensor b).bilinearPolynomial :=
  multiplicativeComplexity_bilinearPolynomials b b b _

/-- The number of products of a quadratic algorithm for the multiplication of an algebra is that
for its structure tensor in any basis. -/
theorem quadraticComplexity_bilinearPolynomials_mul (b : Basis (Fin d) R A) :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul R A)) =
      quadraticComplexity (structureTensor b).bilinearPolynomial :=
  quadraticComplexity_bilinearPolynomials b b b _

end Polynomials

/-! ### Border rank and products -/

section Field

open StraightLine

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Border rank is at most twice the number of products. -/
theorem bilinearBorderRank_le_two_mul_multiplicativeComplexity (f : M →ₗ[F] N →ₗ[F] P) :
    bilinearBorderRank f ≤ 2 * multiplicativeComplexity (bilinearPolynomials f) :=
  (bilinearBorderRank_le_bilinearRank f).trans (bilinearRank_le_two_mul_multiplicativeComplexity f)

/-- Half a lower bound on the border rank, rounded up, bounds the number of products from
below. -/
theorem le_multiplicativeComplexity_bilinearPolynomials_of_le_bilinearBorderRank
    (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ} (h : r ≤ bilinearBorderRank f) :
    (r + 1) / 2 ≤ multiplicativeComplexity (bilinearPolynomials f) := by
  have h2 := bilinearBorderRank_le_two_mul_multiplicativeComplexity f
  omega

end Field

end OpenTanuki
