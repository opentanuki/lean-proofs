import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoordinateProducts

/-! Over every field `F`, the contracted multiplication of the Brandt semigroup algebra
`F[B(G, n)]`, the product of `M_n(F[G])` on the `n² s` coordinates `x_{i,g,j}` for a group `G` with
an enumeration `e` of its `s` elements, has tensor rank at least `n² s`. Every basis vector
`[(i, g, l)]` is the product of the two basis vectors `[(i, 1, 1)]` and `[(1, g, l)]`, and this
product has no other nonzero coordinate, so the values of the map span the whole space. The index of
`(i, g, j)` is `(i s + e g) n + j`, and the lemmas below read the three digits back. -/

namespace BrandtSemigroupAlgebras.R008130

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Every number `x` is `(x / (s n)) s n + (x / n % s) n + x % n`. -/
theorem decomp (x s n : ℕ) : x = (x / (s * n) * s + x / n % s) * n + x % n := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.div_add_mod (x / n) s
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm n s] at h2
  have h3 : x / n = x / (s * n) * s + x / n % s := by rw [Nat.mul_comm (x / (s * n)) s]; exact h2.symm
  calc x = n * (x / n) + x % n := h1.symm
    _ = n * (x / (s * n) * s + x / n % s) + x % n := by rw [← h3]
    _ = (x / (s * n) * s + x / n % s) * n + x % n := by ring

/-- Dividing `(i s + g) n + j` by `n`, for `j < n`, gives `i s + g`. -/
theorem enc_div {i g j s n : ℕ} (hj : j < n) : ((i * s + g) * n + j) / n = i * s + g := by
  rw [Nat.mul_comm _ n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

/-- The remainder of `(i s + g) n + j` modulo `n`, for `j < n`, is `j`. -/
theorem enc_mod {i g j s n : ℕ} (hj : j < n) : ((i * s + g) * n + j) % n = j := by
  rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- The middle digit of `(i s + g) n + j`, for `g < s` and `j < n`, is `g`. -/
theorem enc_mid {i g j s n : ℕ} (hg : g < s) (hj : j < n) : ((i * s + g) * n + j) / n % s = g := by
  rw [enc_div hj, Nat.mul_comm i s, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]

/-- The top digit of `(i s + g) n + j`, for `g < s` and `j < n`, is `i`. -/
theorem enc_top {i g j s n : ℕ} (hg : g < s) (hj : j < n) : ((i * s + g) * n + j) / (s * n) = i := by
  rw [Nat.mul_comm s n, ← Nat.div_div_eq_div_mul, enc_div hj, Nat.mul_comm i s,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]

/-- The number `(i s + g) n + j` is an index below `n s n` when `i < n`, `g < s`, and `j < n`. -/
theorem enc_lt {i g j s n : ℕ} (hi : i < n) (hg : g < s) (hj : j < n) : (i * s + g) * n + j < n * s * n := by
  have h1 : i * s + g + 1 ≤ n * s := by nlinarith
  calc (i * s + g) * n + j < (i * s + g) * n + n := by omega
    _ = (i * s + g + 1) * n := by ring
    _ ≤ n * s * n := Nat.mul_le_mul_right n h1

/-- Over every field `F`, the contracted multiplication of `F[B(G, n)]`, for a group `G` with an
enumeration `e : G ≃ Fin s`, has tensor rank at least `n s n`. -/
theorem main (G : Type*) [Group G] {s : ℕ} (e : G ≃ Fin s) (n : ℕ) (F : Type*) [Field F] :
    n * s * n ≤ bilinearRank (brandtSemigroupContractedMultiplication G e n F) := by
  rcases Nat.eq_zero_or_pos (n * s * n) with h0 | hpos
  · exact h0.trans_le (Nat.zero_le _)
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have hsn : ∀ o : Fin (n * s * n), (o : ℕ) / (s * n) < n := fun o =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq o.2 (by ring))
  have he1 := (e 1).2
  let w : Fin (n * s * n) → Fin (n * s * n) × Fin (n * s * n) := fun o =>
    (⟨((o : ℕ) / (s * n) * s + e 1) * n + 0, enc_lt (hsn o) he1 hn⟩,
      ⟨(0 * s + (o : ℕ) / n % s) * n + (o : ℕ) % n,
        enc_lt hn (Nat.mod_lt _ hs) (Nat.mod_lt _ hn)⟩)
  have key : ∀ o o' : Fin (n * s * n),
      brandtContractedTensor G e n F (w o).1 (w o).2 o' = if o' = o then 1 else 0 := by
    intro o o'
    simp only [brandtContractedTensor, w, enc_top he1 hn, enc_mid he1 hn, enc_mod hn,
      enc_top (Nat.mod_lt _ hs) (Nat.mod_lt (o : ℕ) hn), enc_mid (Nat.mod_lt _ hs) (Nat.mod_lt (o : ℕ) hn),
      enc_mod (Nat.mod_lt (o : ℕ) hn)]
    simp only [he1, Nat.mod_lt _ hs, and_self, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply, Fin.mk.injEq,
      true_and]
    refine if_congr ⟨fun ⟨h1, h2, h3⟩ => Fin.ext ?_, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
      rfl rfl
    rw [decomp (o' : ℕ) s n, decomp (o : ℕ) s n, h1, h2, h3]
  show n * s * n ≤ bilinearRank (tensorBilin (brandtContractedTensor G e n F))
  refine le_bilinearRank_tensorBilin_third _ w (fun _ => 0) (fun o => ?_) (fun o o' hne hz => ?_)
  · rw [key]
    simp
  · rw [key] at hz
    simp [hne] at hz

end BrandtSemigroupAlgebras.R008130
