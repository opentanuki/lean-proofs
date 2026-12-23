import Catalogue.Maps.TemperleyLiebAntiInvolution
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The Brauer algebras and their maps: O000259 (Brauer algebras), M000509 (Brauer multiplication),
M000804 (Brauer algebra squaring), M000805 (Brauer algebra commutator), and M000902 (Brauer algebra
anti-involution).

A Brauer diagram on `n` strands is a perfect matching of `n` top and `n` bottom points. As for the
Temperley-Lieb algebras of `Catalogue.TemperleyLiebAlgebras`, a diagram is stored as the list whose
entry `x` is the point matched with `x`, where the points `0, …, n - 1` are the top points `1, …, n`
and `n, …, 2n - 1` the bottom points `1', …, n'`, both from left to right. As in the record, the
diagrams are ordered lexicographically by these lists, that is, by the partners of
`1, …, n, 1', …, n'` in turn, so that the first diagram matches `1` with `2`. The product stacks two
diagrams with `TemperleyLiebAlgebras.stack` and counts the closed loops with
`TemperleyLiebAlgebras.loops`, which apply to all perfect matchings. No ring or algebra instance is
given, since the associativity of this product is not proved; the tests check products for `n = 2`
and `n = 3`. -/

namespace Catalogue

open OpenTanuki Module Nat

namespace BrauerAlgebras

/-- The perfect matchings of the points `l`, each written as a list of pairs: the first point of
`l` is matched in turn with each later point, in the order of `l`, and the remaining points are
matched recursively, for at most `f` steps of recursion. -/
def matchingsAux : ℕ → List ℕ → List (List (ℕ × ℕ))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | f + 1, p :: rest =>
    (List.range rest.length).flatMap fun i =>
      (matchingsAux f (rest.eraseIdx i)).map ((p, rest.getD i 0) :: ·)

/-- The list whose entry `x` is the point matched with `x` by the matching `m` of the points
`0, …, k - 1`. -/
def partnerList (k : ℕ) (m : List (ℕ × ℕ)) : List ℕ :=
  (List.range k).map fun x =>
    match m.find? (fun e => decide (e.1 = x ∨ e.2 = x)) with
    | some e => if e.1 = x then e.2 else e.1
    | none => x

/-- The Brauer diagrams on `n` strands, the perfect matchings of the points `0, …, 2n - 1`, as
lists of partners in lexicographic order. -/
def diagrams (n : ℕ) : List (List ℕ) :=
  (matchingsAux n (List.range (2 * n))).map (partnerList (2 * n))

/-- The basis diagram with index `a` of `B_n(δ)`. -/
def diagram (n a : ℕ) : List ℕ :=
  (diagrams n).getD a []

/-- The structure constants of `B_n(δ)` in the basis of diagrams: `d_a d_b := δ^κ(d_a, d_b) d_c`,
where `d_c := d_a ∘ d_b` is the diagram obtained by stacking `d_a` above `d_b` and `κ(d_a, d_b)`
is the number of closed loops formed in the middle. -/
def tensor (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Tensor (2 * n - 1)‼ (2 * n - 1)‼ (2 * n - 1)‼ F :=
  fun a b c =>
    if TemperleyLiebAlgebras.stack n (diagram n a) (diagram n b) = diagram n c then
      δ ^ TemperleyLiebAlgebras.loops n (diagram n a) (diagram n b)
    else 0

end BrauerAlgebras

/-- The Brauer algebra `B_n(δ)` over a field `F` with loop parameter `δ`: the algebra with the basis
of Brauer diagrams on `n` strands, in which `d₁ d₂ := δ^κ(d₁, d₂) d₁ ∘ d₂` for the diagram `d₁ ∘ d₂`
obtained by stacking `d₁` above `d₂` and the number `κ(d₁, d₂)` of closed loops formed. The record
takes `n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev BrauerAlgebras (n : ℕ) (F : Type*) [Field F] (δ : F) : Type _ :=
  StructAlg F (BrauerAlgebras.tensor n F δ)

/-- The basis of diagrams of `B_n(δ)`, in the lexicographic order of their lists of partners. -/
noncomputable def BrauerAlgebras.basis (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Basis (Fin (2 * n - 1)‼) F (BrauerAlgebras n F δ) :=
  StructAlg.basis

namespace BrauerAlgebras

/-- There are `(2m - 1)!!` perfect matchings of `2m` points. -/
theorem length_matchingsAux {f : ℕ} {l : List ℕ} {m : ℕ} (hl : l.length = 2 * m) (hf : m ≤ f) :
    (matchingsAux f l).length = (2 * m - 1)‼ := by
  induction f generalizing l m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hf
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    rfl
  | succ f ih =>
    cases l with
    | nil =>
      obtain rfl : m = 0 := by simp at hl; omega
      rfl
    | cons p rest =>
      have hm : 1 ≤ m := by simp at hl; omega
      have hrest : rest.length = 2 * m - 1 := by simp at hl; omega
      simp only [matchingsAux, List.length_flatMap, List.length_map]
      rw [List.map_congr_left (g := fun _ => (2 * (m - 1) - 1)‼) fun i hi => by
        rw [ih (m := m - 1) (by rw [List.length_eraseIdx_of_lt (List.mem_range.mp hi)]; omega)
          (by omega)]]
      rw [List.map_const', List.sum_replicate, List.length_range, hrest, smul_eq_mul]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1 - 1) - 1 = 2 * k - 1 by omega,
        doubleFactorial_add_one]

/-- There are `(2n - 1)!!` Brauer diagrams on `n` strands, the dimension of `B_n(δ)`. -/
theorem length_diagrams (n : ℕ) : (diagrams n).length = (2 * n - 1)‼ := by
  rw [diagrams, List.length_map, length_matchingsAux (m := n) (by simp) le_rfl]

/-- The index `a` of a basis diagram of `B_n(δ)`, given as a natural number below the number of
diagrams, which for small `n` is checked by `decide`. -/
def index (n a : ℕ) (h : a < (diagrams n).length := by decide) : Fin (2 * n - 1)‼ :=
  ⟨a, length_diagrams n ▸ h⟩

/-- The product of two basis diagrams `d_a d_b` is `δ^κ d_c` when stacking `d_a` above `d_b`
gives `d_c` with `κ` closed loops. For small `n` every hypothesis is checked by `decide`. -/
theorem basis_mul_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a b c κ : ℕ}
    (ha : a < (diagrams n).length) (hb : b < (diagrams n).length)
    (hc : c < (diagrams n).length)
    (hstack : TemperleyLiebAlgebras.stack n (diagram n a) (diagram n b) = diagram n c)
    (hκ : TemperleyLiebAlgebras.loops n (diagram n a) (diagram n b) = κ)
    (hinj : ∀ k < (diagrams n).length, diagram n k = diagram n c → k = c) :
    BrauerAlgebras.basis n F δ (index n a ha) * BrauerAlgebras.basis n F δ (index n b hb) =
      δ ^ κ • BrauerAlgebras.basis n F δ (index n c hc) := by
  refine StructAlg.ext fun k => ?_
  rw [BrauerAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply,
    StructAlg.basis_apply]
  by_cases hk : index n c hc = k
  · subst hk
    simp [tensor, index, hstack, hκ]
  · have hk' : (k : ℕ) ≠ c := fun h => hk (Fin.ext h.symm)
    have : TemperleyLiebAlgebras.stack n (diagram n a) (diagram n b) ≠ diagram n k := fun h =>
      hk' (hinj k (by rw [length_diagrams]; exact k.2) (h.symm.trans hstack))
    simp [tensor, index, this, Fin.ext_iff, Ne.symm hk']

end BrauerAlgebras

/-- Brauer multiplication, the bilinear map `(x, y) ↦ xy` of `B_n(δ)`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def brauerMultiplication (n : ℕ) (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras n F δ →ₗ[F] BrauerAlgebras n F δ →ₗ[F] BrauerAlgebras n F δ :=
  LinearMap.mul F (BrauerAlgebras n F δ)

/-- Brauer algebra squaring `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of diagrams as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def brauerSquaring (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin (2 * n - 1)‼ → MvPolynomial (Fin (2 * n - 1)‼) F :=
  diagonalPolynomial (BrauerAlgebras.basis n F δ) (BrauerAlgebras.basis n F δ)
    (LinearMap.mul F (BrauerAlgebras n F δ))

/-- The commutator of `B_n(δ)`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def brauerCommutator (n : ℕ) (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras n F δ →ₗ[F] BrauerAlgebras n F δ →ₗ[F] BrauerAlgebras n F δ :=
  LinearMap.mul F (BrauerAlgebras n F δ) - (LinearMap.mul F (BrauerAlgebras n F δ)).flip

/-- The anti-involution `x* := ∑_d x_d d*` of `B_n(δ)`: the linear map that sends each basis diagram
`d` to the sum of the basis diagrams equal to its mirror image `d*`, which exchanges the top and
bottom rows. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def brauerAntiInvolution (n : ℕ) (F : Type*) [Field F] (δ : F) :
    BrauerAlgebras n F δ →ₗ[F] BrauerAlgebras n F δ :=
  basisRelabel (BrauerAlgebras.basis n F δ) fun a c =>
    TemperleyLiebAlgebras.mirror n (BrauerAlgebras.diagram n a) == BrauerAlgebras.diagram n c

namespace BrauerAlgebras

/-- The anti-involution sends the basis diagram `d_a` to `d_c` when `d_a* = d_c`. For small `n`
every hypothesis is checked by `decide`. -/
theorem antiInvolution_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a c : ℕ}
    (ha : a < (diagrams n).length) (hc : c < (diagrams n).length)
    (h : TemperleyLiebAlgebras.mirror n (diagram n a) = diagram n c)
    (hinj : ∀ k < (diagrams n).length, diagram n k = diagram n c → k = c) :
    brauerAntiInvolution n F δ (BrauerAlgebras.basis n F δ (index n a ha)) =
      BrauerAlgebras.basis n F δ (index n c hc) := by
  refine basisRelabel_basis _ _ (by simpa [index] using h) fun c' hc' => ?_
  have hk := hinj c' (by rw [length_diagrams]; exact c'.2) ((beq_iff_eq.mp hc').symm.trans h)
  exact Fin.ext (by simpa [index] using hk)

end BrauerAlgebras

end Catalogue
