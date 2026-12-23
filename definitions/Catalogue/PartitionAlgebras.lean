import Catalogue.Maps.TemperleyLiebAntiInvolution
import Mathlib.Combinatorics.Enumerative.Bell

/-! The partition algebras and their maps: O000260 (Partition algebras), M000510 (Partition algebra
multiplication), M000806 (Partition algebra squaring), M000807 (Partition algebra commutator), and
M000903 (Partition algebra anti-involution).

A partition diagram on `n` strands is a set partition of the `2n` points `1, …, n, 1', …, n'`, which
in this order are the positions `0, …, 2n - 1`. A diagram is stored as its restricted growth string:
the list whose entry at a position is the number of its block, the blocks being numbered `0, 1, …`
in the order of their first points. As in the record, the diagrams are ordered lexicographically by
these strings, so that the first diagram has a single block. When `d₁` is placed above `d₂`, the
points `0, …, 3n - 1` are the top row of `d₁`, the middle row, and the bottom row of `d₂`, and each
point is labelled by the least point of its connected component. The number of diagrams is the Bell
number `B(2n)`, proved here for `n ≤ 3` (`length_diagrams_eq_bell`) and not in general. No ring or
algebra instance is given, since the associativity of this product is not proved; the tests check
selected products for `n = 2` and `n = 3`. -/

namespace Catalogue

open OpenTanuki Module

namespace PartitionAlgebras

/-- The restricted growth strings of length `k` that continue a string with `m` blocks: each entry
is the number of an earlier block or the new block `m`, in lexicographic order. -/
def rgsAux : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, m => (List.range (m + 1)).flatMap fun v => (rgsAux k (max m (v + 1))).map (v :: ·)

/-- The partition diagrams on `n` strands, the set partitions of the `2n` points
`1, …, n, 1', …, n'`, as restricted growth strings in lexicographic order. -/
def diagrams (n : ℕ) : List (List ℕ) :=
  rgsAux (2 * n) 0

/-- The basis diagram with index `a` of `P_n(δ)`. -/
def diagram (n a : ℕ) : List ℕ :=
  (diagrams n).getD a []

/-- The restricted growth string of a list of labels: each entry is replaced by the number of
distinct labels that first occur before it. -/
def normalize (l : List ℕ) : List ℕ :=
  let firsts := l.foldl (fun acc v => if v ∈ acc then acc else acc ++ [v]) []
  l.map fun v => firsts.idxOf v

/-- Whether the points `p` and `q` of the three rows lie in a common block of `d₁` (on the top and
middle rows, the points `0, …, 2n - 1`) or of `d₂` (on the middle and bottom rows, the points
`n, …, 3n - 1`). -/
def linked (n : ℕ) (d₁ d₂ : List ℕ) (p q : ℕ) : Bool :=
  (decide (p < 2 * n) && decide (q < 2 * n) && d₁.getD p 0 == d₁.getD q 0) ||
    (decide (n ≤ p) && decide (n ≤ q) && d₂.getD (p - n) 0 == d₂.getD (q - n) 0)

/-- The labels of the points `0, …, 3n - 1` of `d₁` placed above `d₂` after `f` rounds in which
each point takes the least label among the points linked to it, starting from the labels `p`. After
`3n` rounds each point is labelled by the least point of its connected component. -/
def components (n : ℕ) (d₁ d₂ : List ℕ) : ℕ → List ℕ
  | 0 => List.range (3 * n)
  | f + 1 =>
    let lab := components n d₁ d₂ f
    (List.range (3 * n)).map fun p =>
      ((List.range (3 * n)).filter fun q => linked n d₁ d₂ p q).foldl
        (fun m q => min m (lab.getD q 0)) (lab.getD p 0)

/-- The labels of the outer points of `d₁` placed above `d₂`, the top row of `d₁` and then the
bottom row of `d₂`. -/
def outerLabels (n : ℕ) (d₁ d₂ : List ℕ) : List ℕ :=
  let lab := components n d₁ d₂ (3 * n)
  (List.range n).map (fun p => lab.getD p 0) ++ (List.range n).map (fun p => lab.getD (2 * n + p) 0)

/-- The diagram `d₁ ∘ d₂` obtained by placing `d₁` above `d₂`: the partition of the outer points
induced by the connected components. -/
def stack (n : ℕ) (d₁ d₂ : List ℕ) : List ℕ :=
  normalize (outerLabels n d₁ d₂)

/-- The number `κ(d₁, d₂)` of connected components that lie entirely in the middle row when `d₁`
is placed above `d₂`: the middle points that are the least point of their component and label no
outer point. -/
def middleComponents (n : ℕ) (d₁ d₂ : List ℕ) : ℕ :=
  let lab := components n d₁ d₂ (3 * n)
  ((List.range n).filter fun j =>
    lab.getD (n + j) 0 == n + j && !((outerLabels n d₁ d₂).contains (n + j))).length

/-- The structure constants of `P_n(δ)` in the basis of diagrams: `d_a d_b := δ^κ(d_a, d_b) d_c`,
where `d_c := d_a ∘ d_b` and `κ(d_a, d_b)` is the number of connected components removed from the
middle row. -/
def tensor (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Tensor (diagrams n).length (diagrams n).length (diagrams n).length F :=
  fun a b c =>
    if stack n (diagram n a) (diagram n b) = diagram n c then
      δ ^ middleComponents n (diagram n a) (diagram n b)
    else 0

/-- The mirror image `d*` of a partition diagram `d`, which exchanges each point `i` with `i'`. -/
def mirror (n : ℕ) (d : List ℕ) : List ℕ :=
  normalize ((List.range (2 * n)).map fun x => d.getD (TemperleyLiebAlgebras.mirrorPoint n x) 0)

end PartitionAlgebras

/-- The partition algebra `P_n(δ)` over a field `F` with parameter `δ`: the algebra with the basis
of set partitions of the `2n` points `1, …, n, 1', …, n'`, in which `d₁ d₂ := δ^κ(d₁, d₂) d₁ ∘
d₂` for the partition `d₁ ∘ d₂` of the outer points obtained by placing `d₁` above `d₂` and the
number `κ(d₁, d₂)` of connected components removed from the middle row. The record takes `n ≥ 1`;
the definition also accepts `n = 0`. -/
abbrev PartitionAlgebras (n : ℕ) (F : Type*) [Field F] (δ : F) : Type _ :=
  StructAlg F (PartitionAlgebras.tensor n F δ)

/-- The basis of diagrams of `P_n(δ)`, in the lexicographic order of their restricted growth
strings. -/
noncomputable def PartitionAlgebras.basis (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Basis (Fin (PartitionAlgebras.diagrams n).length) F (PartitionAlgebras n F δ) :=
  StructAlg.basis

namespace PartitionAlgebras

private theorem bell_succ_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ i ∈ Finset.range (n + 1), n.choose i * Nat.bell (n - i) := by
  rw [Nat.bell_succ, Nat.range_succ_eq_Iic]

set_option maxRecDepth 100000 in
/-- For `n ≤ 3` the number of diagrams is the Bell number `B(2n)`: `2, 15, 203`. -/
theorem length_diagrams_eq_bell :
    (diagrams 1).length = Nat.bell 2 ∧ (diagrams 2).length = Nat.bell 4 ∧
      (diagrams 3).length = Nat.bell 6 := by
  have h : Nat.bell 2 = 2 ∧ Nat.bell 4 = 15 ∧ Nat.bell 6 = 203 := by
    simp [bell_succ_range, Finset.sum_range_succ, Nat.choose]
  rw [h.1, h.2.1, h.2.2]
  decide

/-- The index `a` of a basis diagram of `P_n(δ)`, given as a natural number below the number of
diagrams, which for small `n` is checked by `decide`. -/
def index (n a : ℕ) (h : a < (diagrams n).length := by decide) : Fin (diagrams n).length :=
  ⟨a, h⟩

/-- The product of two basis diagrams `d_a d_b` is `δ^κ d_c` when stacking `d_a` above `d_b`
gives `d_c` and removes `κ` components from the middle row. For small `n` every hypothesis is
checked by `decide`. -/
theorem basis_mul_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a b c κ : ℕ}
    (ha : a < (diagrams n).length) (hb : b < (diagrams n).length)
    (hc : c < (diagrams n).length)
    (hstack : stack n (diagram n a) (diagram n b) = diagram n c)
    (hκ : middleComponents n (diagram n a) (diagram n b) = κ)
    (hinj : ∀ k < (diagrams n).length, diagram n k = diagram n c → k = c) :
    PartitionAlgebras.basis n F δ (index n a ha) * PartitionAlgebras.basis n F δ (index n b hb) =
      δ ^ κ • PartitionAlgebras.basis n F δ (index n c hc) := by
  refine StructAlg.ext fun k => ?_
  rw [PartitionAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply,
    StructAlg.basis_apply]
  by_cases hk : index n c hc = k
  · subst hk
    simp [tensor, index, hstack, hκ]
  · have hk' : (k : ℕ) ≠ c := fun h => hk (Fin.ext h.symm)
    have : stack n (diagram n a) (diagram n b) ≠ diagram n k := fun h =>
      hk' (hinj k k.2 (h.symm.trans hstack))
    simp [tensor, index, this, Fin.ext_iff, Ne.symm hk']

end PartitionAlgebras

/-- Partition algebra multiplication, the bilinear map `(x, y) ↦ xy` of `P_n(δ)`. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def partitionAlgebraMultiplication (n : ℕ) (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras n F δ →ₗ[F] PartitionAlgebras n F δ →ₗ[F] PartitionAlgebras n F δ :=
  LinearMap.mul F (PartitionAlgebras n F δ)

/-- Partition algebra squaring `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of diagrams as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def partitionAlgebraSquaring (n : ℕ) (F : Type*) [Field F] (δ : F) :
    Fin (PartitionAlgebras.diagrams n).length →
      MvPolynomial (Fin (PartitionAlgebras.diagrams n).length) F :=
  diagonalPolynomial (PartitionAlgebras.basis n F δ) (PartitionAlgebras.basis n F δ)
    (LinearMap.mul F (PartitionAlgebras n F δ))

/-- The commutator of `P_n(δ)`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def partitionAlgebraCommutator (n : ℕ) (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras n F δ →ₗ[F] PartitionAlgebras n F δ →ₗ[F] PartitionAlgebras n F δ :=
  LinearMap.mul F (PartitionAlgebras n F δ) - (LinearMap.mul F (PartitionAlgebras n F δ)).flip

/-- The anti-involution `x* := ∑_d x_d d*` of `P_n(δ)`: the linear map that sends each basis diagram
`d` to the sum of the basis diagrams equal to its mirror image `d*`, which exchanges each point `i`
with `i'`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def partitionAlgebraAntiInvolution (n : ℕ) (F : Type*) [Field F] (δ : F) :
    PartitionAlgebras n F δ →ₗ[F] PartitionAlgebras n F δ :=
  basisRelabel (PartitionAlgebras.basis n F δ) fun a c =>
    PartitionAlgebras.mirror n (PartitionAlgebras.diagram n a) == PartitionAlgebras.diagram n c

namespace PartitionAlgebras

/-- The anti-involution sends the basis diagram `d_a` to `d_c` when `d_a* = d_c`. For small `n`
every hypothesis is checked by `decide`. -/
theorem antiInvolution_basis {n : ℕ} {F : Type*} [Field F] (δ : F) {a c : ℕ}
    (ha : a < (diagrams n).length) (hc : c < (diagrams n).length)
    (h : mirror n (diagram n a) = diagram n c)
    (hinj : ∀ k < (diagrams n).length, diagram n k = diagram n c → k = c) :
    partitionAlgebraAntiInvolution n F δ (PartitionAlgebras.basis n F δ (index n a ha)) =
      PartitionAlgebras.basis n F δ (index n c hc) := by
  refine basisRelabel_basis _ _ (by simpa [index] using h) fun c' hc' => ?_
  have hk := hinj c' c'.2 ((beq_iff_eq.mp hc').symm.trans h)
  exact Fin.ext (by simpa [index] using hk)

end PartitionAlgebras

end Catalogue
