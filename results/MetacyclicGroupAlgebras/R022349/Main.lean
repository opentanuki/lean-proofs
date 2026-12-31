import Catalogue.MetacyclicGroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.Strassen
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed


/-! Over every algebraically closed field `R` whose characteristic does not divide `2m`, the group
algebra `R[G]` of the metacyclic group `G := ⟨a, b | a^m = 1, b^2 = a^t, b a b⁻¹ = a^r⟩` of order
`2m` needs exactly `(7m - 3 gcd(m, r - 1))/2` products in a quadratic algorithm. The lower bound is the Alder-Strassen bound
`2 |G| - k(G)` with `2 k(G) = m + 3 gcd(m, r - 1)`, from the count of commuting pairs. For the upper
bound, take a decomposition `R[G] ≅ ∏ M_{d_i}(R)`. Every element is `a^k` or `a^k b`, so by the
Cayley-Hamilton theorem the image of a block of size `d` is spanned by `M^j` and `M^j S` for
`j < d`, where `M` and `S` are the images of `a` and `b`, and `d^2 ≤ 2d`. The `2 gcd(m, r - 1)`
linear characters `a ↦ ζ`, `b ↦ ±β`, with `ζ^(gcd(m, r - 1)) = 1` and `β^2 = ζ^t`, are the entries of
distinct blocks of size `1`. Multiplying blockwise, with Strassen's seven products for `M_2(R)`,
gives a bilinear algorithm of that length. -/

namespace MetacyclicGroupAlgebras.R022349
open OpenTanuki Catalogue Module MetacyclicGroups

variable {F : Type} [Field F]

/-- By the Cayley-Hamilton theorem every power of a `d × d` matrix `M` is a combination of
`1, M, …, M^(d-1)`. -/
theorem pow_mem_span {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) F) (k : ℕ) :
    M ^ k ∈ Submodule.span F (Set.range fun j : Fin d => M ^ (j : ℕ)) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hdeg : M.charpoly.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : M.charpoly ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdeg
    exact hd hdeg.symm
  have hlt := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) (Matrix.charpoly_monic M) hne
  rw [hdeg] at hlt
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hlt]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

/-- Let `G` be a group whose elements are all of the form `a^k` or `a^k b`. Every block of a
Wedderburn decomposition of `F[G]` has size at most `2`: the images of the `a^k` lie in the span
of the first `d` powers of the image `M` of `a`, and those of the `a^k b` in the span of the
`M^j S` for the image `S` of `b`, so `d^2 ≤ 2d`. -/
theorem block_le_two {G : Type} [Group G] (a b : G)
    (hG : ∀ g : G, ∃ k : ℕ, g = a ^ k ∨ g = a ^ k * b) {d : ℕ} [NeZero d]
    (φ : MonoidAlgebra F G →ₐ[F] Matrix (Fin d) (Fin d) F)
    (hφ : Function.Surjective φ) : d ≤ 2 := by
  classical
  set M := φ (MonoidAlgebra.of F G a) with hM
  set S := φ (MonoidAlgebra.of F G b) with hS
  let v : Fin d ⊕ Fin d → Matrix (Fin d) (Fin d) F :=
    Sum.elim (fun j => M ^ (j : ℕ)) (fun j => M ^ (j : ℕ) * S)
  let V := Submodule.span F (Set.range v)
  have hW : Submodule.span F (Set.range fun j : Fin d => M ^ (j : ℕ)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
  have hSW : Submodule.map (LinearMap.mulRight F S)
      (Submodule.span F (Set.range fun j : Fin d => M ^ (j : ℕ))) ≤ V := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  have hg : ∀ g, φ (MonoidAlgebra.of F G g) ∈ V := by
    intro g
    obtain ⟨k, rfl | rfl⟩ := hG g
    · rw [map_pow, map_pow, ← hM]
      exact hW (pow_mem_span M k)
    · rw [map_mul, map_mul, map_pow, map_pow, ← hM, ← hS]
      exact hSW ⟨M ^ k, pow_mem_span M k, rfl⟩
  have hle : LinearMap.range φ.toLinearMap ≤ V := by
    rw [LinearMap.range_eq_map, ← (MonoidAlgebra.basis G F).span_eq,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have hb : (MonoidAlgebra.basis G F) g = MonoidAlgebra.of F _ g := by
      simp [MonoidAlgebra.basis_apply]
    rw [AlgHom.toLinearMap_apply, hb]
    exact hg g
  have htop : V = ⊤ := by
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr (show Function.Surjective φ.toLinearMap from hφ)]
    exact hle
  have hfin := finrank_range_le_card (R := F) v
  change finrank F V ≤ _ at hfin
  rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_sum, Fintype.card_fin,
    Module.finrank_self] at hfin
  have hd := NeZero.pos d
  nlinarith

/-- The entry of block `j` of a product of matrix algebras, when that block has size `1`. -/
noncomputable def entry {t : ℕ} {d : Fin t → ℕ} (j : Fin t)
    (y : (i : Fin t) → Matrix (Fin (d i)) (Fin (d i)) F) : F :=
  if h : d j = 1 then y j ⟨0, by omega⟩ ⟨0, by omega⟩ else 0

/-- An algebra homomorphism from a product of matrix algebras to `F` is the entry of a block of
size `1`: it takes the value `1` on exactly one of the block units, and a block of size at least
`2` has no homomorphism to `F`, since its matrix units `E_ab` with `a ≠ b` square to zero. -/
theorem eq_entry_of_algHom {t : ℕ} {d : Fin t → ℕ}
    (ψ : ((i : Fin t) → Matrix (Fin (d i)) (Fin (d i)) F) →ₐ[F] F) :
    ∃ j, d j = 1 ∧ ∀ y, ψ y = entry j y := by
  classical
  let E : Fin t → ((i : Fin t) → Matrix (Fin (d i)) (Fin (d i)) F) := fun j => Pi.single j 1
  have hsum : ∑ j, E j = 1 := Finset.univ_sum_single 1
  have h1 : ∑ j, ψ (E j) = 1 := by rw [← map_sum, hsum, map_one]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ j, ψ (E j) ≠ 0)
  have hEE : E j * E j = E j := by simp only [E, ← Pi.single_mul, mul_one]
  have hψj : ψ (E j) = 1 := by
    have h := congrArg ψ hEE
    rw [map_mul] at h
    exact (mul_left_eq_self₀.mp h).resolve_right hj
  have hred : ∀ y, ψ y = ψ (Pi.single j (y j)) := by
    intro y
    have : y * E j = Pi.single j (y j) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [E]
      · simp [E, hi]
    rw [← this, map_mul, hψj, mul_one]
  have hdj : d j = 1 := by
    by_contra hne
    rcases Nat.lt_or_ge (d j) 2 with hlt | hge
    · have h0 : d j = 0 := by omega
      have hz : E j = 0 := by
        funext i
        by_cases hi : i = j
        · subst hi
          ext a
          exact absurd a.isLt (by omega)
        · simp [E, hi]
      rw [hz, map_zero] at hψj
      exact zero_ne_one hψj
    · let u : Fin (d j) → Fin (d j) → ((i : Fin t) → Matrix (Fin (d i)) (Fin (d i)) F) :=
        fun a b => Pi.single j (Matrix.single a b 1)
      have hu : ∀ a b c, u a b * u b c = u a c := by
        intro a b c
        simp only [u, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
      have hu0 : ∀ a b, a ≠ b → u a b * u a b = 0 := by
        intro a b hab
        simp only [u, ← Pi.single_mul]
        rw [Matrix.single_mul_single_of_ne (h := hab.symm), Pi.single_zero]
      have hz : ∀ a b, a ≠ b → ψ (u a b) = 0 := by
        intro a b hab
        have h := congrArg ψ (hu0 a b hab)
        rw [map_mul, map_zero] at h
        exact mul_self_eq_zero.mp h
      have hdiag : ∀ a, ψ (u a a) = 0 := by
        intro a
        obtain ⟨b, hb⟩ : ∃ b : Fin (d j), b ≠ a := by
          by_cases ha : (a : ℕ) = 0
          · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at ha; simp at ha⟩
          · exact ⟨⟨0, by omega⟩, fun h => ha (by rw [← h])⟩
        rw [← hu a b a, map_mul, hz a b hb.symm, zero_mul]
      have hE : E j = ∑ a, u a a := by
        simp only [E, u]
        rw [← Matrix.sum_single_one]
        exact map_sum (AddMonoidHom.single _ j) _ _
      rw [hE, map_sum, Finset.sum_eq_zero (fun a _ => hdiag a)] at hψj
      exact zero_ne_one hψj
  refine ⟨j, hdj, fun y => ?_⟩
  rw [hred y]
  have hy : Pi.single j (y j) = entry j y • E j := by
    funext i
    by_cases hi : i = j
    · subst hi
      have h0 : ∀ a : Fin (d i), a = ⟨0, by omega⟩ := fun a => Fin.ext (by have := a.isLt; omega)
      ext a b
      rw [h0 a, h0 b]
      simp [E, entry, hdj]
    · simp [E, hi]
  rw [hy, map_smul, hψj, smul_eq_mul, mul_one]

/-- Distinct homomorphisms `G →* F` give distinct blocks of size `1` in any decomposition of
`F[G]` into matrix algebras. -/
theorem card_le_card_linear {G : Type} [Group G] {t : ℕ} {d : Fin t → ℕ}
    (e : MonoidAlgebra F G ≃ₐ[F] ((i : Fin t) → Matrix (Fin (d i)) (Fin (d i)) F))
    {ι : Type} [Fintype ι] (χ : ι → G →* F) (hχ : Function.Injective χ) :
    Fintype.card ι ≤ (Finset.univ.filter fun i => d i = 1).card := by
  classical
  have hex : ∀ a, ∃ j, d j = 1 ∧ ∀ y,
      ((MonoidAlgebra.lift F F G (χ a)).comp e.symm.toAlgHom) y = entry j y :=
    fun a => eq_entry_of_algHom _
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := by
    intro a b hab
    apply hχ
    ext g
    have ha := hf2 a (e (MonoidAlgebra.of F G g))
    have hb := hf2 b (e (MonoidAlgebra.of F G g))
    change (MonoidAlgebra.lift F F G (χ a)) (e.symm (e (MonoidAlgebra.of F G g))) = _ at ha
    change (MonoidAlgebra.lift F F G (χ b)) (e.symm (e (MonoidAlgebra.of F G g))) = _ at hb
    rw [AlgEquiv.symm_apply_apply, MonoidAlgebra.lift_of] at ha hb
    rw [ha, hb, hab]
  calc Fintype.card ι = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card (fun j hj => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
      simp [hf1 a])

section Metacyclic

theorem gen_pow {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)]
    (k : ℕ) : (⟨1, 0⟩ : MetacyclicGroups m 2 r t) ^ k = ⟨(k : ZMod m), 0⟩ := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext <;> simp [one_def]
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp [mul_i, carry]
    · simp [mul_j]

theorem gen_cases {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] (g : MetacyclicGroups m 2 r t) :
    ∃ k : ℕ, g = (⟨1, 0⟩ : MetacyclicGroups m 2 r t) ^ k ∨
      g = (⟨1, 0⟩ : MetacyclicGroups m 2 r t) ^ k * ⟨0, 1⟩ := by
  obtain ⟨i, j⟩ := g
  refine ⟨i.val, ?_⟩
  rw [gen_pow, ZMod.natCast_zmod_val]
  fin_cases j
  · left; rfl
  · right
    ext
    · simp [mul_i, carry]
    · simp [mul_j]

/-- `x ↦ ζ^(x.val)` on `ZMod m`. -/
noncomputable def zpowv {m : ℕ} (ζ : F) (x : ZMod m) : F := ζ ^ x.val

theorem pow_val_mod {m : ℕ} (ζ : F) (hζ : ζ ^ m = 1) (n : ℕ) : ζ ^ (n % m) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m]
  rw [pow_add, pow_mul, hζ, one_pow, mul_one]

theorem zpowv_add {m : ℕ} [NeZero m] (ζ : F) (hζ : ζ ^ m = 1) (x y : ZMod m) :
    zpowv ζ (x + y) = zpowv ζ x * zpowv ζ y := by
  unfold zpowv
  rw [ZMod.val_add, pow_val_mod ζ hζ, pow_add]

theorem zpowv_mul_r {m r : ℕ} [NeZero m] (ζ : F) (hζ : ζ ^ m = 1) (hζr : ζ ^ r = ζ) (x : ZMod m) :
    zpowv ζ ((r : ZMod m) * x) = zpowv ζ x := by
  unfold zpowv
  rw [ZMod.val_mul, ZMod.val_natCast, pow_val_mod ζ hζ, pow_mul, pow_val_mod ζ hζ, hζr]

theorem zpowv_pow_mul_r {m r : ℕ} [NeZero m] (ζ : F) (hζ : ζ ^ m = 1) (hζr : ζ ^ r = ζ) (k : ℕ)
    (x : ZMod m) : zpowv ζ ((r : ZMod m) ^ k * x) = zpowv ζ x := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, zpowv_mul_r ζ hζ hζr, ih]

/-- The linear character `a^i b^j ↦ ζ^i β^j` of the metacyclic group, for an `m`-th root of unity
`ζ` with `ζ^r = ζ` and `β^2 = ζ^t`. -/
noncomputable def metaChar {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] (ζ β : F) (hζ : ζ ^ m = 1) (hζr : ζ ^ r = ζ)
    (hβ : β ^ 2 = zpowv ζ (t : ZMod m)) : MetacyclicGroups m 2 r t →* F where
  toFun g := zpowv ζ g.i * β ^ (g.j : ℕ)
  map_one' := by simp [one_def, zpowv]
  map_mul' := by
    rintro ⟨xi, xj⟩ ⟨yi, yj⟩
    show zpowv ζ (xi + (r : ZMod m) ^ (xj : ℕ) * yi + carry m 2 t xj yj) *
        β ^ ((xj + yj : Fin 2) : ℕ) = zpowv ζ xi * β ^ (xj : ℕ) * (zpowv ζ yi * β ^ (yj : ℕ))
    rw [zpowv_add ζ hζ, zpowv_add ζ hζ, zpowv_pow_mul_r ζ hζ hζr]
    fin_cases xj <;> fin_cases yj <;> simp [carry, zpowv]
    all_goals first
      | ring1
      | rw [show ζ ^ xi.val * β * (ζ ^ yi.val * β) = ζ ^ xi.val * ζ ^ yi.val * β ^ 2 by ring, hβ,
          zpowv, ZMod.val_natCast]

theorem metaChar_apply {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] (ζ β : F) (hζ : ζ ^ m = 1) (hζr : ζ ^ r = ζ)
    (hβ : β ^ 2 = zpowv ζ (t : ZMod m)) (g : MetacyclicGroups m 2 r t) :
    metaChar ζ β hζ hζr hβ g = zpowv ζ g.i * β ^ (g.j : ℕ) := rfl

/-- The signs `1` and `-1`. -/
def sgn (δ : Fin 2) : F := if δ = 0 then 1 else -1

theorem sgn_mul_self (δ : Fin 2) : (sgn δ : F) * sgn δ = 1 := by
  unfold sgn
  split_ifs <;> ring

theorem neg_one_ne_one' (h2 : (2 : F) ≠ 0) : (-1 : F) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h

/-- Over an algebraically closed field `R` in which `2` and `m` are nonzero, the metacyclic group
has `2 gcd(m, r - 1)` linear characters `a ↦ ζ`, `b ↦ ±β`, where `ζ` runs over the
`gcd(m, r - 1)`-th roots of unity and `β^2 = ζ^t`; so any decomposition of `R[G]` into matrix
algebras has at least that many blocks of size `1`. -/
theorem card_lin_meta {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] (R : Type) [Field R] [IsAlgClosed R] (h2 : (2 : R) ≠ 0)
    (hm : (m : R) ≠ 0) {l : ℕ} {d : Fin l → ℕ}
    (e : MonoidAlgebra R (MetacyclicGroups m 2 r t) ≃ₐ[R]
      ((i : Fin l) → Matrix (Fin (d i)) (Fin (d i)) R)) :
    2 * Nat.gcd m (r - 1) ≤ (Finset.univ.filter fun i => d i = 1).card := by
  classical
  set g := Nat.gcd m (r - 1) with hgdef
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos m)
  have hgR : NeZero (g : R) := ⟨fun h => hm (by
    obtain ⟨k, hk⟩ := hgm
    rw [hk]
    push_cast
    rw [h, zero_mul])⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R g
  have hcard : (Polynomial.nthRootsFinset g (1 : R)).card = g := hω.card_nthRootsFinset
  have hm1 : r = 0 → m = 1 := by
    intro hr0
    have h := (Fact.out : (r : ZMod m) ^ 2 = 1)
    rw [hr0, Nat.cast_zero, zero_pow two_ne_zero] at h
    have : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one h
    exact ZMod.subsingleton_iff.mp this
  have hprop : ∀ ζ ∈ Polynomial.nthRootsFinset g (1 : R), ζ ^ g = 1 ∧ ζ ^ m = 1 ∧ ζ ^ r = ζ := by
    intro ζ hζ
    have hζg : ζ ^ g = 1 := (Polynomial.mem_nthRootsFinset hg0 1).mp hζ
    refine ⟨hζg, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hgm
      rw [hk, pow_mul, hζg, one_pow]
    · rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · have hg1 : g = 1 := by rw [hgdef, hm1 hr0, Nat.gcd_one_left]
        rw [hg1, pow_one] at hζg
        rw [hζg, one_pow]
      · obtain ⟨k, hk⟩ : g ∣ r - 1 := Nat.gcd_dvd_right _ _
        calc ζ ^ r = ζ ^ (r - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel hr0]
          _ = ζ := by rw [hk, pow_mul, hζg, one_pow, one_mul]
  have hsq : ∀ ζ : R, ∃ β : R, β ^ 2 = zpowv ζ (t : ZMod m) :=
    fun ζ => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose β hβ using hsq
  have hβs : ∀ (ζ : R) (δ : Fin 2), (sgn δ * β ζ) ^ 2 = zpowv ζ (t : ZMod m) := by
    intro ζ δ
    rw [mul_pow, sq (sgn δ), sgn_mul_self, one_mul, hβ]
  let χ : (Polynomial.nthRootsFinset g (1 : R)) × Fin 2 → MetacyclicGroups m 2 r t →* R :=
    fun x => metaChar x.1.1 (sgn x.2 * β x.1.1) (hprop _ x.1.2).2.1 (hprop _ x.1.2).2.2
      (hβs x.1.1 x.2)
  have hinj : Function.Injective χ := by
    rintro ⟨⟨ζ, hζ⟩, δ⟩ ⟨⟨ζ', hζ'⟩, δ'⟩ h
    have h1 := DFunLike.congr_fun h ⟨1, 0⟩
    have h3 := DFunLike.congr_fun h ⟨0, 1⟩
    simp only [χ, metaChar_apply, zpowv, ZMod.val_zero, pow_zero, Fin.val_zero, Fin.val_one,
      pow_one, mul_one, one_mul] at h1 h3
    have hζζ : ζ = ζ' := by
      rcases Nat.lt_or_ge 1 m with hm2 | hm2
      · have : Fact (1 < m) := ⟨hm2⟩
        rw [ZMod.val_one] at h1
        simpa using h1
      · have hm' : m = 1 := by have := NeZero.pos m; omega
        have hg1 : g = 1 := by rw [hgdef, hm', Nat.gcd_one_left]
        have a1 := (hprop ζ hζ).1
        have a2 := (hprop ζ' hζ').1
        rw [hg1, pow_one] at a1 a2
        rw [a1, a2]
    subst hζζ
    have hne : β ζ ≠ 0 := by
      intro h0
      have := hβ ζ
      rw [h0, zero_pow two_ne_zero, zpowv] at this
      have hz : ζ ≠ 0 := by
        intro hz
        have := (hprop ζ hζ).1
        rw [hz, zero_pow hg0.ne'] at this
        exact zero_ne_one this
      exact pow_ne_zero _ hz this.symm
    have hδ : (sgn δ : R) = sgn δ' := mul_right_cancel₀ hne h3
    have hn := neg_one_ne_one' h2
    have hn' := hn.symm
    clear h h1 h3 hne
    have : δ = δ' := by
      fin_cases δ <;> fin_cases δ' <;> simp_all [sgn]
    rw [this]
  have := card_le_card_linear e χ hinj
  rw [Fintype.card_prod, Fintype.card_coe, hcard, Fintype.card_fin] at this
  omega

end Metacyclic

theorem carry_comm {m t : ℕ} (j j' : Fin 2) : carry m 2 t j j' = carry m 2 t j' j := by
  unfold carry; rw [add_comm]

theorem commute_iff {m r t : ℕ} [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)]
    (x y : MetacyclicGroups m 2 r t) :
    Commute x y ↔ x.i + (r : ZMod m) ^ (x.j : ℕ) * y.i = y.i + (r : ZMod m) ^ (y.j : ℕ) * x.i := by
  constructor
  · intro h
    have := congrArg MetacyclicGroups.i h.eq
    simp only [mul_i] at this
    rw [carry_comm] at this
    linear_combination this
  · intro h
    show x * y = y * x
    ext
    · simp only [mul_i]; rw [carry_comm]; linear_combination h
    · simp only [mul_j]; rw [add_comm]

theorem card_ker (m r : ℕ) [NeZero m] (hr : (r : ZMod m) ^ 2 = 1) :
    (Finset.univ.filter fun i : ZMod m => ((r : ZMod m) - 1) * i = 0).card = Nat.gcd m (r - 1) := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod m) (r - 1)
  rw [Nat.card_zmod] at h
  rw [← h, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h01 : (0 : ZMod m) = 1 := by simpa using hr
    have : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one h01
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · rw [Nat.cast_sub hr0, Nat.cast_one]

theorem card_commute (m r t : ℕ) [NeZero m] [hr : Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] :
    Nat.card {p : MetacyclicGroups m 2 r t × MetacyclicGroups m 2 r t // Commute p.1 p.2} =
      m * m + 3 * (m * Nat.gcd m (r - 1)) := by
  classical
  have hg := card_ker m r hr.out
  have hshift : ∀ i : ZMod m,
      (Finset.univ.filter fun i' : ZMod m => ((r : ZMod m) - 1) * (i' - i) = 0).card =
        Nat.gcd m (r - 1) := by
    intro i
    rw [← hg]
    refine Finset.card_bij (fun i' _ => i' - i) (fun i' hi' => by simpa using hi')
      (fun a _ b _ h => by simpa using h) (fun c hc => ⟨c + i, by simpa using hc, by ring⟩)
  have e00 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i) ↔ True := by
    intro i i'; simp only [Fin.val_zero, pow_zero, one_mul, iff_true]; ring
  have e01 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * i = 0 := by
    intro i i'; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    constructor <;> intro h <;> linear_combination -h
  have e10 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((0 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * i' = 0 := by
    intro i i'; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
    constructor <;> intro h <;> linear_combination h
  have e11 : ∀ i i' : ZMod m, (i + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i' =
      i' + (r : ZMod m) ^ ((1 : Fin 2) : ℕ) * i) ↔ ((r : ZMod m) - 1) * (i' - i) = 0 := by
    intro i i'; simp only [Fin.val_one, pow_one]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [commute_iff]
  have hre : ∀ g : MetacyclicGroups m 2 r t → ℕ,
      ∑ x, g x = ∑ i : ZMod m, (g ⟨i, 0⟩ + g ⟨i, 1⟩) := by
    intro g
    rw [← Fintype.sum_equiv equivProd.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rfl
  rw [hre]
  simp only [hre, e00, e01, e10, e11, ite_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
  have s1 : (∑ x : ZMod m, if ((r : ZMod m) - 1) * x = 0 then 1 else 0) = Nat.gcd m (r - 1) := by
    rw [← Finset.card_filter]; exact hg
  have s2 : ∀ x : ZMod m, (∑ x_1 : ZMod m, if ((r : ZMod m) - 1) * (x_1 - x) = 0 then 1 else 0) =
      Nat.gcd m (r - 1) := fun x => by rw [← Finset.card_filter]; exact hshift x
  rw [← Finset.mul_sum, s1, Finset.sum_congr rfl fun x _ => s2 x, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

theorem card_G (m r t : ℕ) [NeZero m] : Nat.card (MetacyclicGroups m 2 r t) = m * 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem two_mul_card_conj (m r t : ℕ) [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] :
    2 * Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) = m + 3 * Nat.gcd m (r - 1) := by
  have h := card_comm_eq_card_conjClasses_mul_card (MetacyclicGroups m 2 r t)
  rw [card_commute, card_G] at h
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : m * (m + 3 * Nat.gcd m (r - 1)) = m * (2 * Nat.card (ConjClasses (MetacyclicGroups m 2 r t))) := by
    rw [mul_add, ← mul_assoc, mul_comm m 3, mul_assoc]
    linarith
  exact (Nat.eq_of_mul_eq_mul_left hm this).symm

theorem value_le (m r t : ℕ) [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)]
    (q : ℕ) (hq : 2 * Nat.card (MetacyclicGroups m 2 r t) -
      Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) ≤ q) :
    ((((7 : ℚ) * (m : ℚ)) - ((3 : ℚ) * ((Nat.gcd m (r - 1) : ℕ) : ℚ))) / (2 : ℚ)) ≤ (q : ℚ) := by
  have hk := two_mul_card_conj m r t
  rw [card_G] at hq
  have hg : Nat.gcd m (r - 1) ≤ m := Nat.gcd_le_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hq' : ((2 * (m * 2) - Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) : ℕ) : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast hq
  rw [Nat.cast_sub (by omega)] at hq'
  have hk' : (2 : ℚ) * (Nat.card (ConjClasses (MetacyclicGroups m 2 r t)) : ℚ) =
      (m : ℚ) + 3 * (Nat.gcd m (r - 1) : ℚ) := by exact_mod_cast hk
  push_cast at hq'
  linarith

/-- Over an algebraically closed field `R` whose characteristic does not divide `2m`, the rank of
`R[G]` for the metacyclic group `G` of order `2m` satisfies `4 R + 6 gcd(m, r - 1) ≤ 14 m`: in a
decomposition `R[G] ≅ ∏ M_{d_i}(R)` every `d_i` is `1` or `2`, at least `2 gcd(m, r - 1)` blocks have
size `1`, and `M_2(R)` has rank at most `7`. -/
theorem rank_le_meta (m r t : ℕ) [NeZero m] [Fact ((r : ZMod m) ^ 2 = 1)]
    [Fact ((t : ZMod m) * r = t)] (R : Type) [Field R] [IsAlgClosed R]
    [Invertible (((2 * m) : ℕ) : R)] :
    4 * algebraRank R (MonoidAlgebra R (MetacyclicGroups m 2 r t)) + 6 * Nat.gcd m (r - 1) ≤
      14 * m := by
  classical
  have h2m : (((2 * m : ℕ)) : R) ≠ 0 := Invertible.ne_zero _
  have hcardG : Nat.card (MetacyclicGroups m 2 r t) = 2 * m := by rw [card_G, mul_comm]
  have : NeZero (Nat.card (MetacyclicGroups m 2 r t) : R) := ⟨by rw [hcardG]; exact h2m⟩
  have h2 : (2 : R) ≠ 0 := by
    intro h
    apply h2m
    push_cast
    rw [h, zero_mul]
  have hm : (m : R) ≠ 0 := by
    intro h
    apply h2m
    push_cast
    rw [h, mul_zero]
  obtain ⟨l, d, e, ρ, hd, hcard, -, -, hup⟩ :=
    exists_monoidAlgebra_fourier R (MetacyclicGroups m 2 r t)
  have hle2 : ∀ i, d i ≤ 2 := fun i =>
    block_le_two (⟨1, 0⟩ : MetacyclicGroups m 2 r t) ⟨0, 1⟩ gen_cases
      ((Pi.evalAlgHom R _ i).comp e.toAlgHom) (fun y => ⟨e.symm (Pi.single i y), by simp⟩)
  have hlin := card_lin_meta R h2 hm e
  have key : ∀ k : ℕ, k ≠ 0 → k ≤ 2 →
      4 * tensorRank (Tensor.matMul k k k : Tensor _ _ _ R) + 3 * (if k = 1 then 1 else 0) ≤
        7 * k ^ 2 := by
    intro k hk0 hk2
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · have h1 : tensorRank (Tensor.matMul 1 1 1 : Tensor _ _ _ R) ≤ 1 := tensorRank_le_mul_left _
      rw [ite_eq_left rfl]
      omega
    · have h7 : tensorRank (Tensor.matMul 2 2 2 : Tensor _ _ _ R) ≤ 7 := tensorRank_matMul_two_le
      rw [ite_eq_right (by norm_num)]
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => key (d i) (hd i).out (hle2 i))
  have hF : Fintype.card (MetacyclicGroups m 2 r t) = 2 * m := by
    rw [← Nat.card_eq_fintype_card, hcardG]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, ← hcard, hF] at hsum
  simp only [Nat.cast_id] at hsum
  omega

theorem main (m r t : ℕ) [NeZero m] [NeZero 2] [Fact ((r : ZMod m) ^ 2 = 1)] [Fact ((t : ZMod m) * r = t)] (R : Type) [Field R] [IsAlgClosed R] [Invertible (((2 * m) : ℕ) : R)] :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.metacyclicGroupAlgebraMultiplication m 2 r t R)) : ℕ) : ℚ) = ((((7 : ℚ) * (m : ℚ)) - ((3 : ℚ) * ((Nat.gcd m (r - 1) : ℕ) : ℚ))) / (2 : ℚ)) := by
  apply le_antisymm
  · have h := rank_le_meta m r t R
    have hr : OpenTanuki.bilinearRank (Catalogue.metacyclicGroupAlgebraMultiplication m 2 r t R) =
        algebraRank R (MonoidAlgebra R (MetacyclicGroups m 2 r t)) := rfl
    have hqc := quadraticComplexity_bilinearPolynomials_le_bilinearRank
      (Catalogue.metacyclicGroupAlgebraMultiplication m 2 r t R)
    rw [hr] at hqc
    have hq : (4 * (algebraRank R (MonoidAlgebra R (MetacyclicGroups m 2 r t)) : ℚ) +
        6 * ((Nat.gcd m (r - 1) : ℕ) : ℚ)) ≤ 14 * (m : ℚ) := by exact_mod_cast h
    have hqc' : ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials
        (Catalogue.metacyclicGroupAlgebraMultiplication m 2 r t R)) : ℕ) : ℚ) ≤
        (algebraRank R (MonoidAlgebra R (MetacyclicGroups m 2 r t)) : ℚ) := by exact_mod_cast hqc
    linarith
  · exact value_le m r t _
      (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (MetacyclicGroups m 2 r t))

end MetacyclicGroupAlgebras.R022349