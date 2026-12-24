import Catalogue.ZassenhausAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the Zassenhaus algebras `W(1; r)` that the record O000216 asserts, for a
prime `p`, a field `K` with `q = p^r` elements listed by `e : K ≃ Fin q`, and a field `F`
containing `K`, in the basis `e_α`, `α ∈ K`.

* The bracket `[e_α, e_β] = (β - α) e_{α+β}` is a Lie bracket (`isLie`).
* For `p ≥ 3`, `W(1; r)` is simple (`isSimpleLie`). In `K`, and hence in `F`, `2 ≠ 0`
  (`two_ne_zero_of_three_le`). Bracketing with `e_0` multiplies `e_β` by `β`, and these
  eigenvalues are distinct, so for an element `x` of an ideal and an index `γ` with `x_γ ≠ 0`,
  `[e_0, x] - γ x` lies in the ideal and has the nonzero coordinates of `x` except at `γ`
  (`lie_basis_zero_apply`); repeating this leaves a nonzero multiple of a single basis element
  `e_β`. Then `[e_{-β}, e_β] = 2β e_0` gives `e_0` when `β ≠ 0`, and `[e_γ, e_0] = -γ e_γ` gives
  every other basis element. -/

namespace Catalogue

open OpenTanuki Properties

namespace ZassenhausAlgebras

variable {p r : ℕ} [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] {e : K ≃ Fin (p ^ r)}
  {F : Type*} [Field F] [Algebra K F]

/-- The bracket of `W(1; r)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (p r : ℕ) [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] (e : K ≃ Fin (p ^ r))
    (F : Type*) [Field F] [Algebra K F] : IsLie (ZassenhausAlgebras p r e F) :=
  isLie_of_leibniz (mul_self e F) (leibniz e F)

/-- The bracket of two basis elements: `[e_α, e_β] = (β - α) e_{α+β}`, with `e_α` at the index
`e α`. -/
theorem lie_basis (α β : K) :
    (⁅basis p r e F (e α), basis p r e F (e β)⁆ : ZassenhausAlgebras p r e F) =
      algebraMap K F (β - α) • basis p r e F (e (α + β)) := by
  refine StructAlg.ext fun k => ?_
  change (basis p r e F (e α) * basis p r e F (e β)) k = _
  rw [basis, StructAlg.basis_mul_basis_apply, tensor_eq, StructAlg.smul_apply,
    StructAlg.basis_apply]
  simp only [Equiv.symm_apply_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

/-- The coordinates of `[e_0, x]`: `[e_0, x]_γ = γ x_γ`. -/
theorem lie_basis_zero_apply (x : ZassenhausAlgebras p r e F) (k : Fin (p ^ r)) :
    (⁅basis p r e F (e 0), x⁆ : ZassenhausAlgebras p r e F) k =
      algebraMap K F (e.symm k) * x k := by
  change (basis p r e F (e 0) * x) k = _
  have hT : ∀ m, tensor e F (e 0) m k = if m = k then algebraMap K F (e.symm k) else 0 := by
    intro m
    rw [tensor_eq, Equiv.symm_apply_apply, zero_add, Equiv.apply_symm_apply, sub_zero]
    by_cases h : m = k
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [basis, StructAlg.basis_mul_apply_eq_sum]
  simp [hT]

omit [DecidableEq K] in
/-- For `p ≥ 3`, `2 ≠ 0` in a field with `p^r` elements. -/
theorem two_ne_zero_of_three_le (hp : 3 ≤ p) (e : K ≃ Fin (p ^ r)) : (2 : K) ≠ 0 := by
  intro h2
  have : Fintype K := Fintype.ofEquiv _ e.symm
  -- the additive order of `1` is the characteristic, divides `2`, and divides `|K| = p^r`
  have hchar := CharP.addOrderOf_one K
  have hdvd2 : addOrderOf (1 : K) ∣ 2 :=
    (CharP.cast_eq_zero_iff K (addOrderOf (1 : K)) 2).mp (by exact_mod_cast h2)
  have hcard : addOrderOf (1 : K) ∣ p ^ r := by
    have := addOrderOf_dvd_card (x := (1 : K))
    rwa [Fintype.card_congr e, Fintype.card_fin] at this
  have hne1 : addOrderOf (1 : K) ≠ 1 := fun h => one_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have h2' : addOrderOf (1 : K) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h | h
    · exact absurd h hne1
    · exact h
  rw [h2'] at hcard
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).mp
    (Nat.prime_two.dvd_of_dvd_pow hcard)
  omega

open Classical in
/-- An ideal with a nonzero element contains a basis element: induction on the number of nonzero
coordinates. -/
private theorem exists_basis_mem (I : LieIdeal F (ZassenhausAlgebras p r e F)) :
    ∀ m : ℕ, ∀ x ∈ I, x ≠ 0 → (Finset.univ.filter fun k => x k ≠ 0).card ≤ m →
      ∃ b, basis p r e F b ∈ I := by
  intro m
  induction m with
  | zero =>
    intro x _ hx0 hcard
    exfalso
    apply hx0
    refine StructAlg.ext fun k => ?_
    by_contra hk
    have : k ∈ Finset.univ.filter fun k => x k ≠ 0 := by simpa using hk
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at this
    simp at this
  | succ m ih =>
    intro x hx hx0 hcard
    obtain ⟨g, hg⟩ : ∃ g, x g ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (StructAlg.ext h)
    by_cases hone : ∀ k, k ≠ g → x k = 0
    · -- `x = x_g e_g`
      refine ⟨g, lieIdeal_mem_of_smul_mem I hg ?_⟩
      convert hx using 1
      refine StructAlg.ext fun k => ?_
      rw [StructAlg.smul_apply, basis, StructAlg.basis_apply]
      by_cases hk : k = g
      · subst hk; simp
      · rw [ite_eq_right (Ne.symm hk), mul_zero, hone k hk]
    · push Not at hone
      obtain ⟨b, hbg, hb⟩ := hone
      set y := ⁅basis p r e F (e 0), x⁆ - algebraMap K F (e.symm g) • x with hy
      have hyI : y ∈ I := I.sub_mem (I.lie_mem hx) (I.smul_mem _ hx)
      have hyk : ∀ k, y k = (algebraMap K F (e.symm k) - algebraMap K F (e.symm g)) * x k := by
        intro k
        rw [hy, StructAlg.sub_apply, lie_basis_zero_apply, StructAlg.smul_apply]
        ring
      have hne : ∀ k, k ≠ g → algebraMap K F (e.symm k) - algebraMap K F (e.symm g) ≠ 0 := by
        intro k hk h
        apply hk
        have := (algebraMap K F).injective (sub_eq_zero.mp h)
        exact e.symm.injective this
      refine ih y hyI (fun h => ?_) ?_
      · have := congrFun h b
        rw [hyk] at this
        exact mul_ne_zero (hne b hbg) hb this
      · have hsub : (Finset.univ.filter fun k => y k ≠ 0) ⊆
            (Finset.univ.filter fun k => x k ≠ 0).erase g := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
          rw [hyk] at hk
          refine ⟨fun h => ?_, fun h => hk (by rw [h, mul_zero])⟩
          subst h
          exact hk (by rw [sub_self, zero_mul])
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [hg])] at this
        omega

/-- For `p ≥ 3`, `W(1; r)` is simple: its bracket is not zero, and its only ideals are `0` and
`W(1; r)`. -/
theorem isSimpleLie (p r : ℕ) [Fact p.Prime] (hp : 3 ≤ p) {K : Type*} [Field K] [DecidableEq K]
    (e : K ≃ Fin (p ^ r)) (F : Type*) [Field F] [Algebra K F] :
    IsSimpleLie F (ZassenhausAlgebras p r e F) := by
  have h2 := two_ne_zero_of_three_le hp e
  have hinj := (algebraMap K F).injective
  refine isSimpleLie_of_mem ⟨basis p r e F (e 0), basis p r e F (e 1), ?_⟩ fun I x hx hx0 => ?_
  · rw [lie_basis, sub_zero, map_one, one_smul, zero_add]
    exact (basis p r e F).ne_zero _
  obtain ⟨b, hb⟩ := exists_basis_mem I _ x hx hx0 le_rfl
  -- `e_0 ∈ I`
  have h0 : basis p r e F (e 0) ∈ I := by
    set β := e.symm b
    have hb' : basis p r e F (e β) ∈ I := by rwa [Equiv.apply_symm_apply]
    by_cases hβ : β = 0
    · rwa [hβ] at hb'
    · have := I.lie_mem (x := basis p r e F (e (-β))) hb'
      rw [lie_basis, neg_add_cancel, sub_neg_eq_add] at this
      refine lieIdeal_mem_of_smul_mem I ?_ this
      rw [Ne, ← map_zero (algebraMap K F)]
      intro h
      have := hinj h
      rw [← two_mul] at this
      exact mul_ne_zero h2 hβ this
  refine lieIdeal_eq_top_of_basis (basis p r e F) I fun k => ?_
  set γ := e.symm k
  rw [show k = e γ from (e.apply_symm_apply k).symm]
  by_cases hγ : γ = 0
  · rwa [hγ]
  · have := I.lie_mem (x := basis p r e F (e γ)) h0
    rw [lie_basis, add_zero, zero_sub] at this
    refine lieIdeal_mem_of_smul_mem I ?_ this
    rw [Ne, ← map_zero (algebraMap K F)]
    intro h
    exact hγ (neg_eq_zero.mp (hinj h))

end ZassenhausAlgebras

end Catalogue
