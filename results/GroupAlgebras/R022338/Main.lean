import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.Strassen
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Over every algebraically closed field `R` whose characteristic does not divide `2N`, the group
algebra `R[D_N]` of the dihedral group of order `2N` needs exactly `(7N - 3 gcd(N, 2))/2` products in
a quadratic algorithm. The lower bound is the Alder-Strassen bound `2 |G| - k(G)` with `k(D_N) ≤ ⌊N/2⌋ + 3` and
`k(D_N) = (N + 3)/2` for odd `N`. For the upper bound, take a decomposition
`R[D_N] ≅ ∏ M_{d_i}(R)`. Every `d_i` is at most `2`: by the Cayley-Hamilton theorem the images of
the rotations lie in the span of `1, M, …, M^(d-1)` for the image `M` of `r`, and those of the
reflections in `S` times that span for the image `S` of `s`, so `d^2 ≤ 2d`. Each of the `2 gcd(N, 2)`
linear characters of `D_N` is the entry of its own block of size `1`. Multiplying blockwise, with
Strassen's seven products for `M_2(R)`, gives a bilinear algorithm of that length. -/

namespace GroupAlgebras.R022338
open OpenTanuki Catalogue Module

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

/-- Every block of a Wedderburn decomposition of `F[D_N]` has size at most `2`: the images of the
rotations lie in the span of the first `d` powers of the image `M` of `r`, and those of the
reflections in the span of `S M^j` for the image `S` of `s`, so `d^2 ≤ 2d`. -/
theorem block_le_two (N : ℕ) [NeZero N] {d : ℕ} [NeZero d]
    (φ : MonoidAlgebra F (DihedralGroup N) →ₐ[F] Matrix (Fin d) (Fin d) F)
    (hφ : Function.Surjective φ) : d ≤ 2 := by
  classical
  set M := φ (MonoidAlgebra.of F (DihedralGroup N) (DihedralGroup.r 1)) with hM
  set S := φ (MonoidAlgebra.of F (DihedralGroup N) (DihedralGroup.sr 0)) with hS
  let v : Fin d ⊕ Fin d → Matrix (Fin d) (Fin d) F :=
    Sum.elim (fun j => M ^ (j : ℕ)) (fun j => S * M ^ (j : ℕ))
  let V := Submodule.span F (Set.range v)
  have hW : Submodule.span F (Set.range fun j : Fin d => M ^ (j : ℕ)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
  have hSW : Submodule.map (LinearMap.mulLeft F S)
      (Submodule.span F (Set.range fun j : Fin d => M ^ (j : ℕ))) ≤ V := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  have hr : ∀ i : ZMod N, φ (MonoidAlgebra.of F _ (DihedralGroup.r i)) = M ^ i.val := by
    intro i
    rw [hM, ← map_pow, ← map_pow, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  have hg : ∀ g, φ (MonoidAlgebra.of F _ g) ∈ V := by
    intro g
    rcases g with i | i
    · rw [hr]
      exact hW (pow_mem_span M i.val)
    · have : (DihedralGroup.sr i : DihedralGroup N) = DihedralGroup.sr 0 * DihedralGroup.r i := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [this, map_mul, map_mul, hr, ← hS]
      exact hSW ⟨M ^ i.val, pow_mem_span M i.val, rfl⟩
  have hle : LinearMap.range φ.toLinearMap ≤ V := by
    rw [LinearMap.range_eq_map, ← (MonoidAlgebra.basis (DihedralGroup N) F).span_eq,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have hb : (MonoidAlgebra.basis (DihedralGroup N) F) g = MonoidAlgebra.of F _ g := by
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

/-- The linear character of `D_N` with `r i ↦ s i` and `sr i ↦ c s i`, for a character `s` of
`ZMod N` with values `±1` and a sign `c`. -/
def dihedralChar (N : ℕ) (s : ZMod N → F) (c : F) (hs : ∀ a b, s (a + b) = s a * s b)
    (hs0 : s 0 = 1) (hsq : ∀ a, s a * s a = 1) (hc : c * c = 1) : DihedralGroup N →* F where
  toFun g := match g with
    | .r i => s i
    | .sr i => c * s i
  map_one' := hs0
  map_mul' := by
    have hsub : ∀ a b, s (b - a) = s a * s b := by
      intro a b
      have h := hs (b - a) a
      rw [sub_add_cancel] at h
      calc s (b - a) = s (b - a) * (s a * s a) := by rw [hsq, mul_one]
        _ = s b * s a := by rw [← mul_assoc, ← h]
        _ = s a * s b := mul_comm _ _
    rintro (a | a) (b | b)
    · show s (a + b) = s a * s b
      exact hs a b
    · show c * s (b - a) = s a * (c * s b)
      rw [hsub]
      ring
    · show c * s (a + b) = c * s a * s b
      rw [hs]
      ring
    · show s (b - a) = c * s a * (c * s b)
      rw [hsub]
      linear_combination (-(s a * s b)) * hc

/-- `(-1)^(i.val)` on `ZMod N`. -/
noncomputable def sgnPow (N : ℕ) (i : ZMod N) : F := (-1) ^ i.val

/-- For even `N`, `i ↦ (-1)^(i.val)` is a character of `ZMod N`. -/
theorem sgnPow_add (N : ℕ) [NeZero N] (hN : 2 ∣ N) (a b : ZMod N) :
    (sgnPow N (a + b) : F) = sgnPow N a * sgnPow N b := by
  have key : ∀ x : ℕ, (-1 : F) ^ (x % N) = (-1) ^ x := by
    intro x
    conv_rhs => rw [← Nat.mod_add_div x N]
    have h1 : (-1 : F) ^ N = 1 := by
      obtain ⟨k, hk⟩ := hN
      rw [hk, pow_mul, neg_one_sq, one_pow]
    rw [pow_add, pow_mul, h1, one_pow, mul_one]
  unfold sgnPow
  rw [ZMod.val_add, key, pow_add]

theorem sgnPow_mul_self (N : ℕ) (a : ZMod N) : (sgnPow N a : F) * sgnPow N a = 1 := by
  unfold sgnPow
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem sgnPow_zero (N : ℕ) : (sgnPow N 0 : F) = 1 := by
  simp [sgnPow]

theorem dihedralChar_r (N : ℕ) (s : ZMod N → F) (c : F) (hs : ∀ a b, s (a + b) = s a * s b)
    (hs0 : s 0 = 1) (hsq : ∀ a, s a * s a = 1) (hc : c * c = 1) (i : ZMod N) :
    dihedralChar N s c hs hs0 hsq hc (DihedralGroup.r i) = s i := rfl

theorem dihedralChar_sr (N : ℕ) (s : ZMod N → F) (c : F) (hs : ∀ a b, s (a + b) = s a * s b)
    (hs0 : s 0 = 1) (hsq : ∀ a, s a * s a = 1) (hc : c * c = 1) (i : ZMod N) :
    dihedralChar N s c hs hs0 hsq hc (DihedralGroup.sr i) = c * s i := rfl

/-- The signs `1` and `-1`. -/
def sgn (δ : Fin 2) : F := if δ = 0 then 1 else -1

theorem sgn_mul_self (δ : Fin 2) : (sgn δ : F) * sgn δ = 1 := by
  unfold sgn
  split_ifs <;> ring

/-- The characters `r i ↦ 1`, `sr i ↦ ±1` of `D_N`. -/
def charOdd (N : ℕ) (δ : Fin 2) : DihedralGroup N →* F :=
  dihedralChar N (fun _ => 1) (sgn δ) (fun _ _ => (mul_one 1).symm) rfl (fun _ => mul_one 1)
    (sgn_mul_self δ)

/-- The characters `r i ↦ s(i)`, `sr i ↦ ±s(i)` of `D_N` for even `N`, with `s = 1` or
`s(i) = (-1)^i`. -/
noncomputable def charEven (N : ℕ) [NeZero N] (hN : 2 ∣ N) (x : Fin 2 × Fin 2) :
    DihedralGroup N →* F :=
  dihedralChar N (fun i => if x.1 = 0 then 1 else sgnPow N i) (sgn x.2)
    (fun a b => by by_cases h : x.1 = 0 <;> simp [h, sgnPow_add N hN])
    (by by_cases h : x.1 = 0 <;> simp [h, sgnPow_zero])
    (fun a => by by_cases h : x.1 = 0 <;> simp [h, sgnPow_mul_self])
    (sgn_mul_self x.2)

theorem neg_one_ne_one' (h2 : (2 : F) ≠ 0) : (-1 : F) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h

theorem charOdd_injective (N : ℕ) (h2 : (2 : F) ≠ 0) :
    Function.Injective (charOdd (F := F) N) := by
  intro x y h
  have h1 := DFunLike.congr_fun h (DihedralGroup.sr 0)
  simp only [charOdd, dihedralChar_sr, mul_one] at h1
  have hn := neg_one_ne_one' h2
  fin_cases x <;> fin_cases y <;> simp_all [sgn, eq_comm]

theorem charEven_injective (N : ℕ) [NeZero N] (hN : 2 ∣ N) (h2 : (2 : F) ≠ 0) :
    Function.Injective (charEven (F := F) N hN) := by
  have hN1 : Fact (1 < N) := ⟨by
    obtain ⟨k, hk⟩ := hN
    have := NeZero.ne N
    omega⟩
  intro x y h
  have h1 := DFunLike.congr_fun h (DihedralGroup.sr 0)
  have h3 := DFunLike.congr_fun h (DihedralGroup.r 1)
  simp only [charEven, dihedralChar_sr, dihedralChar_r] at h1 h3
  have hn := neg_one_ne_one' h2
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp_all [sgn, sgnPow, ZMod.val_one, eq_comm]

/-- Over an algebraically closed field `F` whose characteristic does not divide `2N`, the rank of
`F[D_N]` satisfies `4 R + 6 gcd(N, 2) ≤ 14 N`. In a decomposition `F[D_N] ≅ ∏ M_{d_i}(F)` every
`d_i` is `1` or `2`, at least `2 gcd(N, 2)` blocks have size `1` (one for each linear character),
and `M_2(F)` has rank at most `7`, so `4 R ≤ ∑ (7 d_i^2 - 3 [d_i = 1]) ≤ 14 N - 6 gcd(N, 2)`. -/
theorem rank_le (N : ℕ) [NeZero N] (R : Type) [Field R] [IsAlgClosed R]
    [Invertible (((2 * N) : ℕ) : R)] :
    4 * algebraRank R (MonoidAlgebra R (DihedralGroup N)) + 6 * Nat.gcd N 2 ≤ 14 * N := by
  classical
  have h2N : (((2 * N : ℕ)) : R) ≠ 0 := Invertible.ne_zero _
  have : NeZero (Nat.card (DihedralGroup N) : R) := ⟨by rw [DihedralGroup.nat_card]; exact h2N⟩
  have h2 : (2 : R) ≠ 0 := by
    intro h
    apply h2N
    push_cast
    rw [h, zero_mul]
  obtain ⟨t, d, e, ρ, hd, hcard, -, -, hup⟩ := exists_monoidAlgebra_fourier R (DihedralGroup N)
  have hle2 : ∀ i, d i ≤ 2 := fun i =>
    block_le_two N ((Pi.evalAlgHom R _ i).comp e.toAlgHom)
      (fun y => ⟨e.symm (Pi.single i y), by simp⟩)
  have hlin : 2 * Nat.gcd N 2 ≤ (Finset.univ.filter fun i => d i = 1).card := by
    rcases Nat.even_or_odd N with heven | hodd
    · have hN : 2 ∣ N := even_iff_two_dvd.mp heven
      have hg : Nat.gcd N 2 = 2 := Nat.gcd_eq_right hN
      have := card_le_card_linear e (charEven N hN) (charEven_injective N hN h2)
      rw [Fintype.card_prod, Fintype.card_fin] at this
      omega
    · have hg : Nat.gcd N 2 = 1 := by
        obtain ⟨m, hm⟩ := hodd
        rw [Nat.gcd_comm, Nat.gcd_rec, hm]
        norm_num [Nat.add_mod]
      have := card_le_card_linear e (charOdd N) (charOdd_injective N h2)
      rw [Fintype.card_fin] at this
      omega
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
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, ← hcard, DihedralGroup.card] at hsum
  simp only [Nat.cast_id] at hsum
  omega

/-- The dihedral group `D_N` has at most `⌊N/2⌋ + 3` conjugacy classes. -/
theorem card_conjClasses_dihedral_le (N : ℕ) [NeZero N] :
    Nat.card (ConjClasses (DihedralGroup N)) ≤ N / 2 + 1 + 2 := by
  classical
  let f : Fin (N / 2 + 1) ⊕ Fin 2 → ConjClasses (DihedralGroup N) := fun x =>
    match x with
    | Sum.inl k => ConjClasses.mk (DihedralGroup.r ((k : ℕ) : ZMod N))
    | Sum.inr b => ConjClasses.mk (DihedralGroup.sr ((b : ℕ) : ZMod N))
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    rcases g with i | i
    · have hi := ZMod.val_lt i
      by_cases h : i.val ≤ N / 2
      · refine ⟨Sum.inl ⟨i.val, by omega⟩, ?_⟩
        simp [f]
      · refine ⟨Sum.inl ⟨N - i.val, by omega⟩, ?_⟩
        simp only [f]
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        refine ⟨DihedralGroup.sr 0, ?_⟩
        rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
        congr 1
        have : ((N - i.val : ℕ) : ZMod N) = -i := by
          rw [Nat.cast_sub hi.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
        rw [this]
        ring
    · refine ⟨Sum.inr ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      simp only [f]
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨DihedralGroup.r (-((i.val / 2 : ℕ) : ZMod N)), ?_⟩
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1
      conv_rhs => rw [← ZMod.natCast_zmod_val i, ← Nat.div_add_mod i.val 2]
      push_cast
      ring
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin _), Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- The value `(7N - 3 gcd(N, 2))/2` is at most `2 |D_N| - k(D_N)`. -/
theorem value_le (N : ℕ) [NeZero N] (r : ℕ)
    (hb : 2 * Nat.card (DihedralGroup N) - Nat.card (ConjClasses (DihedralGroup N)) ≤ r) :
    ((((7 : ℚ) * (N : ℚ)) - ((3 : ℚ) * ((Nat.gcd N 2 : ℕ) : ℚ))) / (2 : ℚ)) ≤ (r : ℚ) := by
  have hk1 : Nat.card (ConjClasses (DihedralGroup N)) ≤ Nat.card (DihedralGroup N) :=
    Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
  rw [DihedralGroup.nat_card] at hb hk1
  have hb' : ((2 * (2 * N) - Nat.card (ConjClasses (DihedralGroup N)) : ℕ) : ℚ) ≤ (r : ℚ) := by
    exact_mod_cast hb
  rw [Nat.cast_sub (by omega)] at hb'
  push_cast at hb'
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | hodd
  · have hg : Nat.gcd N 2 = 2 := Nat.gcd_eq_right ⟨m, by omega⟩
    have hk := card_conjClasses_dihedral_le N
    have h2 : N / 2 = m := by omega
    rw [h2] at hk
    have hk' : (Nat.card (ConjClasses (DihedralGroup N)) : ℚ) ≤ (m : ℚ) + 3 := by
      exact_mod_cast (show Nat.card (ConjClasses (DihedralGroup N)) ≤ m + 3 by omega)
    have hN : (N : ℚ) = 2 * (m : ℚ) := by rw [hm]; push_cast; ring
    rw [hg, hN]
    rw [hN] at hb'
    push_cast
    linarith
  · obtain ⟨m, hm⟩ := hodd
    have hg : Nat.gcd N 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hm]
      norm_num [Nat.add_mod]
    have hk := DihedralGroup.card_conjClasses_odd (n := N) ⟨m, hm⟩
    have h2 : (N + 3) / 2 = m + 2 := by omega
    rw [h2] at hk
    have hk' : (Nat.card (ConjClasses (DihedralGroup N)) : ℚ) = (m : ℚ) + 2 := by
      rw [hk]; push_cast; ring
    have hN : (N : ℚ) = 2 * (m : ℚ) + 1 := by rw [hm]; push_cast; ring
    rw [hg, hN]
    rw [hN] at hb'
    push_cast
    linarith

theorem main (N : ℕ) [NeZero N] (R : Type) [Field R] [IsAlgClosed R] [Invertible (((2 * N) : ℕ) : R)] :
    ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.dihedralGroupAlgebraMultiplication N R)) : ℕ) : ℚ) = ((((7 : ℚ) * (N : ℚ)) - ((3 : ℚ) * ((Nat.gcd N 2 : ℕ) : ℚ))) / (2 : ℚ)) := by
  apply le_antisymm
  · have h := rank_le N R
    have hr : OpenTanuki.bilinearRank (Catalogue.dihedralGroupAlgebraMultiplication N R) =
        algebraRank R (MonoidAlgebra R (DihedralGroup N)) := rfl
    have hqc := quadraticComplexity_bilinearPolynomials_le_bilinearRank
      (Catalogue.dihedralGroupAlgebraMultiplication N R)
    rw [hr] at hqc
    have hq : (4 * (algebraRank R (MonoidAlgebra R (DihedralGroup N)) : ℚ) +
        6 * ((Nat.gcd N 2 : ℕ) : ℚ)) ≤ 14 * (N : ℚ) := by exact_mod_cast h
    have hqc' : ((OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials
        (Catalogue.dihedralGroupAlgebraMultiplication N R)) : ℕ) : ℚ) ≤
        (algebraRank R (MonoidAlgebra R (DihedralGroup N)) : ℚ) := by exact_mod_cast hqc
    linarith
  · exact value_le N _ (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (DihedralGroup N))

end GroupAlgebras.R022338