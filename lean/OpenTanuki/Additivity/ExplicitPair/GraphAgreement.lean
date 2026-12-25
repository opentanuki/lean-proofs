import OpenTanuki.Additivity.ExplicitPair.Signature
import OpenTanuki.Coding.ExactNodes
import OpenTanuki.Coding.AgreeingColumns
import OpenTanuki.Coding.AgreementLemma

/-!
# The explicit pair: matching rows of the signature matrices

The signature matrix of attachment `i` has `t_i` rows and `p = n_i` columns, with entries
`V_bg = ζ_b^g` at the nodes `ζ_b = B_sig^{E_sig^b}`, where `E_sig = p u + 1`,
`B_sig = 2 (p u)! + 1` and `u = u_i` is the local right width. A vector `r ∈ K^p` matches row `b`
with received value `l_b` when `V_b r = l_b`. This module proves two properties of these rows,
over every field of characteristic zero, for at most `u` pairwise distinct vectors `r_c` with
matching row sets `E_c`. Write `S = ∑ c, |E_c|`, `R = |⋃ c, E_c|` and `O = S - R`.
- The overlap bound: `O ≤ (g - 1) p - 1` for `g ≥ 2` vectors.
- The rank formula: the equations `V_b r'_c = V_b r'_{c'}` for `b ∈ E_c ∩ E_{c'}` have rank `O`.

Both hold at generic nodes by the list-decoding theorem for generic Reed-Solomon codes. They pass
to the nodes `ζ_b` because every relevant minor is an integer polynomial in the nodes with degrees
less than `E_sig` and coefficient sum less than `B_sig`, so the radix lemma keeps it nonzero (see
`OpenTanuki.Coding.radix_matchingNodes`).

With these properties, the graph agreement lemma holds at the signature nodes of each attachment.
Let the matrix `M` have algebraically independent entries over a field containing the signature,
let `U` be a row space whose basis matrix has every `κ` columns independent and depends on at
most `θ` parameters, and let `ρ` be the rank of the leakage matrix `E_bc = M_bc (V_b r_c - l_b)`
modulo `U`. If the width check holds for `ρ`, then some `n` columns have the same right vector
`r_c`. The prefix test, one step of the proof, is also stated separately.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Matrix Module OpenTanuki.Coding

namespace Explicit

universe u

/-- Row `b` of the signature matrix of attachment `i` applied to a coefficient vector `x` is the
value at the node `ζ_b` of the polynomial with coefficients `x`. -/
theorem sig_mulVec_eq_evalVec (K : Type*) [Field K] (i : Fin 3) (x : Fin (explicitShape.n i) → K)
    (b : Fin (explicitShape.t i)) :
    ((explicitParamsIn K).V i *ᵥ x) b =
      evalVec (fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : K)) b x := by
  simp only [Matrix.mulVec, dotProduct, explicitParamsIn_V, evalVec]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

theorem sigE_bound (i : Fin 3) : (width i - 1) * (explicitShape.n i - 1) < sigE i := by
  have h : (width i - 1) * (explicitShape.n i - 1) ≤ width i * explicitShape.n i :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  unfold sigE
  rw [Nat.mul_comm (explicitShape.n i)]
  omega

theorem sigB_bound (i : Fin 3) : (width i * explicitShape.n i).factorial < sigB i := by
  unfold sigB
  rw [Nat.mul_comm (width i)]
  omega

/-- The signature nodes are matching nodes. Over a field `K` of characteristic zero, the nodes
`ζ_b = B_sig^{E_sig^b}` of attachment `i`, with `E_sig = p u + 1` and `B_sig = 2 (p u)! + 1`, are
matching nodes for degree less than `p = n_i` and at most `u = u_i` polynomials. That is, for
pairwise distinct vectors `r_c ∈ K^p` (`c ∈ κ`, `|κ| ≤ u`) with matching row sets `E_c`, the
overlap bound and the rank formula for the matching equations hold. -/
theorem sig_matchingNodes (K : Type u) [Field K] [CharZero K] (i : Fin 3) :
    MatchingNodes (fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : K)) (explicitShape.n i)
      (width i) :=
  radix_matchingNodes K (fun b : Fin (explicitShape.t i) => (b : ℕ)) Fin.val_injective
    (sigE_bound i) (sigB_bound i)

/-- The overlap bound at the signature nodes. Let `K` be a field of characteristic zero and `i` an
attachment, with signature matrix `V` of size `t × p` and local right width `u`. Let `r_c`
(`c ∈ κ`, `2 ≤ |κ| ≤ u`) be pairwise distinct vectors in `K^p`, let `l ∈ K^t`, and let `E_c` be
sets of rows `b` with `V_b r_c = l_b`. Write `S = ∑ c, |E_c|` and `R = |⋃ c, E_c|`. Then the
overlap `O = S - R` satisfies `O ≤ (|κ| - 1) p - 1`. -/
theorem sig_overlap (K : Type*) [Field K] [CharZero K] (i : Fin 3) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (h2 : 2 ≤ Fintype.card κ) (hu : Fintype.card κ ≤ width i)
    (r : κ → Fin (explicitShape.n i) → K) (hr : Function.Injective r)
    (l : Fin (explicitShape.t i) → K) (E : κ → Finset (Fin (explicitShape.t i)))
    (hE : ∀ c, ∀ b ∈ E c, ((explicitParamsIn K).V i *ᵥ r c) b = l b) :
    ∑ c, (E c).card + 1 ≤ (Finset.univ.biUnion E).card + (Fintype.card κ - 1) * explicitShape.n i :=
  radix_overlap K (fun b : Fin (explicitShape.t i) => (b : ℕ)) Fin.val_injective (sigE_bound i)
    (sigB_bound i) h2 hu r hr l E fun c b hb => by
      rw [← hE c b hb, sig_mulVec_eq_evalVec]
      rfl

/-- The rank of the matching equations at the signature nodes. Let `K` be a field of
characteristic zero and `i` an attachment, with signature matrix `V` of size `t × p` and local
right width `u`. Let `r_c` (`c ∈ κ`, `|κ| ≤ u`) be pairwise distinct vectors in `K^p`, let
`l ∈ K^t`, and let `E_c` be sets of rows `b` with `V_b r_c = l_b`. Write `S = ∑ c, |E_c|` and
`R = |⋃ c, E_c|`. Then the families `r'` of vectors in `K^p` with `V_b r'_c = V_b r'_{c'}` whenever
`b ∈ E_c ∩ E_{c'}` form a space of dimension `|κ| p - (S - R)`: the matching equations have rank
`S - R`. -/
theorem sig_rank_matching (K : Type*) [Field K] [CharZero K] (i : Fin 3) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hu : Fintype.card κ ≤ width i) (r : κ → Fin (explicitShape.n i) → K)
    (hr : Function.Injective r) (l : Fin (explicitShape.t i) → K)
    (E : κ → Finset (Fin (explicitShape.t i)))
    (hE : ∀ c, ∀ b ∈ E c, ((explicitParamsIn K).V i *ᵥ r c) b = l b) :
    finrank K (matchSolVec (fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : K))
        (explicitShape.n i) E) + ∑ c, (E c).card =
      (Finset.univ.biUnion E).card + Fintype.card κ * explicitShape.n i :=
  radix_rank K (fun b : Fin (explicitShape.t i) => (b : ℕ)) Fin.val_injective (sigE_bound i)
    (sigB_bound i) hu r hr l E fun c b hb => by
      rw [← hE c b hb, sig_mulVec_eq_evalVec]
      rfl

/-- The prefix test at the signature nodes of attachment `i`. Let `k ⊆ K` be fields of
characteristic zero, and let `M` be a `t × u` matrix over `K` whose entries are algebraically
independent over `k`, where `t = t_i` and `u = u_i`. Let `U` be a `κ × u` matrix over `K`, with
`κ ≤ u`, in which every `κ` columns are linearly independent and whose entries generate a field of
transcendence degree at most `θ` over `k`. Let `r_c ∈ K^p` and `l ∈ K^t`, with `p = n_i`, and let
`E_bc = M_bc (V_b r_c - l_b)` be the leakage matrix. Suppose that `n - 1 ≤ κ` and that no `n`
columns have the same right vector. Let `Pre` be a set of `w` columns, each matching at least
`T(w)` rows of a set `Out`. Then every vector `λ` supported on `Pre` with `E λ = 0` and `U λ = 0`
is zero. -/
theorem sig_prefix_independent {k : Type*} {K : Type u} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] [DecidableEq K] (i : Fin 3) {κ θ n : ℕ}
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2))
    (U : Matrix (Fin κ) (Fin (width i)) K) (hκu : κ ≤ width i)
    (hU : ∀ e : Fin κ → Fin (width i), Function.Injective e → (U.submatrix id e).det ≠ 0)
    (hθ : Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun q : Fin κ × Fin (width i) => U q.1 q.2)) ≤ θ)
    (r : Fin (width i) → Fin (explicitShape.n i) → K) (l : Fin (explicitShape.t i) → K)
    (Out : Finset (Fin (explicitShape.t i))) (hκn : n - 1 ≤ κ)
    (hgroups : ∀ c, (Finset.univ.filter fun c' => r c' = r c).card ≤ n - 1)
    (Pre : Finset (Fin (width i)))
    (hmatch : ∀ c ∈ Pre, prefixThreshold (explicitShape.n i) n κ θ Pre.card ≤
      ((Out.filter fun b => ((explicitParamsIn K).V i *ᵥ r c) b = l b).card : ℤ))
    (lam : Fin (width i) → K) (hsupp : ∀ c ∉ Pre, lam c = 0)
    (hEl : (Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b)) *ᵥ lam = 0)
    (hUl : U *ᵥ lam = 0) : lam = 0 := by
  have hζ : MatchingNodes
      (fun b : Fin (explicitShape.t i) => algebraMap k K ((sigNode i b : ℕ) : k))
      (explicitShape.n i) (width i) := by
    simpa only [map_natCast] using sig_matchingNodes K i
  have hev : ∀ c b, ((explicitParamsIn K).V i *ᵥ r c) b =
      evalVec (fun b : Fin (explicitShape.t i) => algebraMap k K ((sigNode i b : ℕ) : k)) b
        (r c) := by
    intro c b
    rw [sig_mulVec_eq_evalVec]
    simp only [map_natCast]
  refine prefix_independent (fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : k)) hζ M hM U
    hκu hU hθ r l Out hκn
    hgroups Pre (fun c hc => ?_) lam hsupp ?_ hUl
  · simpa only [hev] using hmatch c hc
  · simpa only [leakage, hev] using hEl

/-- The graph agreement lemma at the signature nodes of attachment `i`. Let `k ⊆ K` be fields of
characteristic zero, and let `M` be a `t × u` matrix over `K` whose entries are algebraically
independent over `k`, where `t = t_i` and `u = u_i`. Let `U` be a `κ × u` matrix over `K` in which
every `κ` columns are linearly independent and whose entries generate a field of transcendence
degree at most `θ` over `k`, with `2 ≤ n ≤ u` and `n - 1 ≤ κ ≤ u`. Let `r_c ∈ K^p` and `l ∈ K^t`
be arbitrary, with `p = n_i`, and let `E_bc = M_bc (V_b r_c - l_b)` be the leakage matrix. If the
width check holds for the rank `ρ` of `E` modulo the row space of `U`, then some `n` columns have
the same right vector. -/
theorem sig_graph_agreement {k : Type*} {K : Type u} [Field k] [CharZero k] [Field K]
    [CharZero K] [Algebra k K] [DecidableEq K] (i : Fin 3) {n κ θ : ℕ} (hn : 2 ≤ n)
    (hnu : n ≤ width i) (hκn : n - 1 ≤ κ) (hκu : κ ≤ width i)
    (M : Matrix (Fin (explicitShape.t i)) (Fin (width i)) K)
    (hM : AlgebraicIndependent k (fun q : Fin (explicitShape.t i) × Fin (width i) => M q.1 q.2))
    (U : Matrix (Fin κ) (Fin (width i)) K)
    (hU : ∀ e : Fin κ → Fin (width i), Function.Injective e → (U.submatrix id e).det ≠ 0)
    (hθ : Algebra.trdeg k (IntermediateField.adjoin k
      (Set.range fun q : Fin κ × Fin (width i) => U q.1 q.2)) ≤ θ)
    (r : Fin (width i) → Fin (explicitShape.n i) → K) (l : Fin (explicitShape.t i) → K)
    (hcheck : AgreementCheck.Check (explicitShape.t i) (width i) (explicitShape.n i) n κ θ
      ((Matrix.fromRows (Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b))
        U).rank - κ)) :
    ∃ c, n ≤ (Finset.univ.filter fun c' => r c' = r c).card := by
  have hζ : MatchingNodes
      (fun b : Fin (explicitShape.t i) => algebraMap k K ((sigNode i b : ℕ) : k))
      (explicitShape.n i) (width i) := by
    simpa only [map_natCast] using sig_matchingNodes K i
  have hinj : Function.Injective fun b : Fin (explicitShape.t i) =>
      algebraMap k K ((sigNode i b : ℕ) : k) := by
    simpa only [map_natCast] using sigNode_cast_injective K i
  have hleak : leakage (fun b : Fin (explicitShape.t i) => algebraMap k K ((sigNode i b : ℕ) : k))
      M r l = Matrix.of fun b c => M b c * (((explicitParamsIn K).V i *ᵥ r c) b - l b) := by
    ext b c
    simp only [leakage, Matrix.of_apply, sig_mulVec_eq_evalVec, map_natCast]
  refine graph_agreement (fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : k)) hζ hinj
    (n_le_t i) hn hnu hκn hκu M hM U hU hθ r l ?_
  rw [hleak]
  exact hcheck

end Explicit

end OpenTanuki.Additivity.ExplicitPair
