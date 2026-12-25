import OpenTanuki.Tensor.Sum

/-!
# The explicit pair: the construction

This module defines, over an arbitrary commutative ring, the two tensors of an explicit pair whose
direct sum has smaller rank than the sum of their ranks. Every size and every free parameter is a
variable here; the specific integers come later.

Index the sides by `s ∈ {0, 1}`, the modes by `i ∈ {0, 1, 2}` and the terms by `h < q`. The base
space of mode `i` on each side has dimension `n i`, and `x s i h` is the factor of term `h` in mode
`i` on side `s`. The core of side `s` is `C^s = ∑ h, x s 0 h ⊗ x s 1 h ⊗ x s 2 h`. For each mode `i`
there is an attachment with slice mode `i`, a first matrix mode `j i` and a right matrix mode
`k i`, with `(j, k) = (2, 1), (2, 0), (0, 1)` for `i = 0, 1, 2`. The mixed slices of the opposite
side are the matrices `W^s_{ig} = ∑ h, (x (1 - s) i h)_g · x s (j i) h ⊗ x s (k i) h`.

Attachment `i` has a first auxiliary space `F_i` of dimension `t i` in mode `j i`, with basis
`f_b`, and a right auxiliary space `U_i` of dimension `r i` in mode `k i`. The local right space
`R^u`, with `u = n (k i) + r i`, stands for the base of mode `k i` together with `U_i`, and the
matrix `Q` of size `u × n (k i)` with entries `Q c d = (c + 1)^d` represents the inclusion of the
base. For a signature matrix `V` of size `t × n i` and a matrix `M` of size `t × u`, the attachment
matrices are `B_b = f_b ⊗ (-M_b)` and `D_gc = (W_g Qᵀ e_c + ∑ b, V b g M b c f_b) ⊗ e_c`. They are
placed in the ambient right mode by a matrix `Φ` of size `dim (k i) × u`, the coordinate change of
the local right space. Each matrix receives a private label coordinate in the slice mode.

The tensor of side `s` is `λ C^s` plus the three lists of extra slices, where `λ` is a scalar that
lets the placement `Φ` be integral. With the inverse coordinate change one takes `λ = 1`. The
integral placement uses adjugates instead. Write `d₀` and `d₁` for the determinants of the
Vandermonde matrices `Q₀` of the right modes 0 and 1. Then it takes `λ = d₀ d₁` and multiplies each
coordinate change by the determinant of the other mode.

In each mode the coordinates come in the order base, slice labels (first the labels `b`, then the
labels `(g, c)` in lexicographic order), first auxiliary spaces and right auxiliary spaces, and
each auxiliary class is ordered by attachment.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Finset Matrix

variable {R : Type*} [CommRing R]

/-! ## Coordinates -/

/-- A vector of one mode, assembled from its four blocks of coordinates in the order of the
construction: the base, the slice labels, the first auxiliary spaces and the right auxiliary
spaces. -/
def blocks {a b c d : ℕ} (x : Vec a R) (l : Vec b R) (f : Vec c R) (v : Vec d R) :
    Vec (a + b + c + d) R :=
  Fin.append (Fin.append (Fin.append x l) f) v

/-- A vector of the base of a mode, with zero coordinates in the other three blocks. -/
def baseVec {a b c d : ℕ} (x : Vec a R) : Vec (a + b + c + d) R := blocks x 0 0 0

/-- A vector of the slice labels of a mode, with zero coordinates in the other three blocks. -/
def labelVec {a b c d : ℕ} (l : Vec b R) : Vec (a + b + c + d) R := blocks 0 l 0 0

/-- A vector of the first auxiliary spaces of a mode, with zero coordinates elsewhere. -/
def firstVec {a b c d : ℕ} (f : Vec c R) : Vec (a + b + c + d) R := blocks 0 0 f 0

/-- A vector of the right auxiliary spaces of a mode, with zero coordinates elsewhere. -/
def rightVec {a b c d : ℕ} (v : Vec d R) : Vec (a + b + c + d) R := blocks 0 0 0 v

/-- The coordinate vector of the label of the matrix `B_b`. The `t` labels `b` come first. -/
def labelB {t m : ℕ} (b : Fin t) : Vec (t + m) R := Fin.append (Pi.single b 1) 0

/-- The coordinate vector of the label of the matrix `D_gc`. These labels follow the labels `b`,
in lexicographic order of `(g, c)`. -/
def labelD {t p u : ℕ} (g : Fin p) (c : Fin u) : Vec (t + p * u) R :=
  Fin.append 0 (Pi.single (finProdFinEquiv (g, c)) 1)

/-- The matrix `Q` of size `u × n` with entries `Q c d = (c + 1)^d`. It represents the inclusion
of a base of dimension `n` in a local right space of dimension `u`. -/
def localQ (u n : ℕ) : Matrix (Fin u) (Fin n) R := Matrix.of fun c d => ((c : ℕ) + 1 : R) ^ (d : ℕ)

/-- The opposite side `1 - s`. -/
def opp (s : Fin 2) : Fin 2 := 1 - s

/-! ## Sizes and parameters -/

/-- The sizes of the construction: the number `q` of shared terms, the base widths `n i`, the
first auxiliary widths `t i` and the right auxiliary widths `r i`. The local right width of
attachment `i` is `u i = n (k i) + r i`. -/
structure Shape where
  /-- The number of terms shared by the two cores. -/
  q : ℕ
  /-- The dimension of the base of mode `i`. -/
  n : Fin 3 → ℕ
  /-- The dimension of the first auxiliary space `F_i` of attachment `i`. -/
  t : Fin 3 → ℕ
  /-- The dimension of the right auxiliary space `U_i` of attachment `i`. -/
  r : Fin 3 → ℕ

namespace Shape

variable (S : Shape)

/-- The local right width of attachment 0, whose right mode is mode 1. -/
abbrev u₀ : ℕ := S.n 1 + S.r 0

/-- The local right width of attachment 1, whose right mode is mode 0. -/
abbrev u₁ : ℕ := S.n 0 + S.r 1

/-- The local right width of attachment 2, whose right mode is mode 1. -/
abbrev u₂ : ℕ := S.n 1 + S.r 2

/-- The number of slice labels of attachment 0, one for each matrix `B_b` and `D_gc`. -/
abbrev labels₀ : ℕ := S.t 0 + S.n 0 * S.u₀

/-- The number of slice labels of attachment 1. -/
abbrev labels₁ : ℕ := S.t 1 + S.n 1 * S.u₁

/-- The number of slice labels of attachment 2. -/
abbrev labels₂ : ℕ := S.t 2 + S.n 2 * S.u₂

/-- The number `H` of extra slices of one side. -/
def extra : ℕ := S.labels₀ + S.labels₁ + S.labels₂

/-- The dimension of mode 0: its base, the labels of attachment 0, the first auxiliary space of
attachment 2 and the right auxiliary space of attachment 1. -/
abbrev dim₀ : ℕ := S.n 0 + S.labels₀ + S.t 2 + S.r 1

/-- The dimension of mode 1: its base, the labels of attachment 1, no first auxiliary space, and
the right auxiliary spaces of attachments 0 and 2. -/
abbrev dim₁ : ℕ := S.n 1 + S.labels₁ + 0 + (S.r 0 + S.r 2)

/-- The dimension of mode 2: its base, the labels of attachment 2, the first auxiliary spaces of
attachments 0 and 1, and no right auxiliary space. -/
abbrev dim₂ : ℕ := S.n 2 + S.labels₂ + (S.t 0 + S.t 1) + 0

end Shape

/-- The free parameters of the construction over `R`: the core factors `x s i h`, the signature
matrices `V i` of size `t i × n i`, and the matrices `M` of size `t i × u i` of the three
attachments. Both sides use the same signatures and matrices `M`. -/
structure Params (S : Shape) (R : Type*) where
  /-- The factor in mode `i` of term `h` of the core of side `s`. -/
  x : Fin 2 → (i : Fin 3) → Fin S.q → Vec (S.n i) R
  /-- The signature matrix of attachment `i`. -/
  V : (i : Fin 3) → Matrix (Fin (S.t i)) (Fin (S.n i)) R
  /-- The matrix `M` of attachment 0. -/
  M₀ : Matrix (Fin (S.t 0)) (Fin S.u₀) R
  /-- The matrix `M` of attachment 1. -/
  M₁ : Matrix (Fin (S.t 1)) (Fin S.u₁) R
  /-- The matrix `M` of attachment 2. -/
  M₂ : Matrix (Fin (S.t 2)) (Fin S.u₂) R

/-- The placement of the local right spaces in the ambient right modes: a scalar `scale` for the
core and, for each attachment, a matrix `Φ` from the local right space to the ambient right mode.
The joint decomposition needs `Φ Q = scale · ι`, where `ι` is the inclusion of the base. -/
structure Placement (S : Shape) (R : Type*) where
  /-- The scalar multiplying the core. -/
  scale : R
  /-- The coordinate change of attachment 0, into mode 1. -/
  Φ₀ : Matrix (Fin S.dim₁) (Fin S.u₀) R
  /-- The coordinate change of attachment 1, into mode 0. -/
  Φ₁ : Matrix (Fin S.dim₀) (Fin S.u₁) R
  /-- The coordinate change of attachment 2, into mode 1. -/
  Φ₂ : Matrix (Fin S.dim₁) (Fin S.u₂) R

/-! ## The ambient vectors of each mode -/

namespace Shape

variable (S : Shape)

/-- The base of mode 0 in its ambient coordinates. -/
def base₀ (v : Vec (S.n 0) R) : Vec S.dim₀ R := baseVec v

/-- The base of mode 1 in its ambient coordinates. -/
def base₁ (v : Vec (S.n 1) R) : Vec S.dim₁ R := baseVec v

/-- The base of mode 2 in its ambient coordinates. -/
def base₂ (v : Vec (S.n 2) R) : Vec S.dim₂ R := baseVec v

/-- The basis vector `f_b` of the first auxiliary space of attachment 0, in mode 2. -/
def F₀ (b : Fin (S.t 0)) : Vec S.dim₂ R :=
  firstVec (Fin.append (Pi.single b 1) 0 : Vec (S.t 0 + S.t 1) R)

/-- The basis vector `f_b` of the first auxiliary space of attachment 1, in mode 2. -/
def F₁ (b : Fin (S.t 1)) : Vec S.dim₂ R :=
  firstVec (Fin.append 0 (Pi.single b 1) : Vec (S.t 0 + S.t 1) R)

/-- The basis vector `f_b` of the first auxiliary space of attachment 2, in mode 0. -/
def F₂ (b : Fin (S.t 2)) : Vec S.dim₀ R := firstVec (Pi.single b 1 : Vec (S.t 2) R)

/-- A vector of the right auxiliary space of attachment 0, in mode 1. -/
def U₀ (v : Vec (S.r 0) R) : Vec S.dim₁ R := rightVec (Fin.append v 0 : Vec (S.r 0 + S.r 2) R)

/-- A vector of the right auxiliary space of attachment 1, in mode 0. -/
def U₁ (v : Vec (S.r 1) R) : Vec S.dim₀ R := rightVec v

/-- A vector of the right auxiliary space of attachment 2, in mode 1. -/
def U₂ (v : Vec (S.r 2) R) : Vec S.dim₁ R := rightVec (Fin.append 0 v : Vec (S.r 0 + S.r 2) R)

end Shape

/-! ## Mixed slices and attachment matrices -/

/-- The mixed slice `W_g = ∑ h, (y h)_g · xj h ⊗ xk h`, a matrix with rows indexed by the first
matrix mode and columns by the right matrix mode. -/
def mixedSlice {q p a b : ℕ} (y : Fin q → Vec p R) (xj : Fin q → Vec a R) (xk : Fin q → Vec b R)
    (g : Fin p) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun β γ => ∑ h, y h g * xj h β * xk h γ

/-- The first factor `W_g Qᵀ e_c + ∑ b, V b g M b c f_b` of the attachment matrix `D_gc`. The
term `W_g Qᵀ e_c` lies in the base of the first matrix mode, placed by `baseJ`. -/
def leftD {p t u n a dJ : ℕ} (baseJ : Vec a R → Vec dJ R) (W : Fin p → Matrix (Fin a) (Fin n) R)
    (Q : Matrix (Fin u) (Fin n) R) (V : Matrix (Fin t) (Fin p) R) (M : Matrix (Fin t) (Fin u) R)
    (F : Fin t → Vec dJ R) (g : Fin p) (c : Fin u) : Vec dJ R :=
  baseJ (W g *ᵥ Q c) + ∑ b, (V b g * M b c) • F b

/-- The terms of one attachment in the local order of modes: slice mode, first matrix mode, right
matrix mode. The matrices `B_b` have first factors `leftB b` and right factors `rightB b`, the
matrices `D_gc` have first factors `leftD g c` and right factors `rightD c`, and the slice factors
are `labB b` and `labD g c`. -/
def localTerms {t p u dI dJ dK : ℕ} (labB : Fin t → Vec dI R) (labD : Fin p → Fin u → Vec dI R)
    (leftB : Fin t → Vec dJ R) (leftD : Fin p → Fin u → Vec dJ R) (rightB : Fin t → Vec dK R)
    (rightD : Fin u → Vec dK R) : Tensor dI dJ dK R :=
  ∑ b, Tensor.pure (labB b) (leftB b) (rightB b) +
    ∑ g, ∑ c, Tensor.pure (labD g c) (leftD g c) (rightD c)

namespace Params

variable {S : Shape} (P : Params S R) (L : Placement S R)

/-- The mixed slices `W^s_{0g}` of attachment 0, with rows in mode 2 and columns in mode 1. -/
def W₀ (s : Fin 2) (g : Fin (S.n 0)) : Matrix (Fin (S.n 2)) (Fin (S.n 1)) R :=
  mixedSlice (fun h => P.x (opp s) 0 h) (fun h => P.x s 2 h) (fun h => P.x s 1 h) g

/-- The mixed slices `W^s_{1g}` of attachment 1, with rows in mode 2 and columns in mode 0. -/
def W₁ (s : Fin 2) (g : Fin (S.n 1)) : Matrix (Fin (S.n 2)) (Fin (S.n 0)) R :=
  mixedSlice (fun h => P.x (opp s) 1 h) (fun h => P.x s 2 h) (fun h => P.x s 0 h) g

/-- The mixed slices `W^s_{2g}` of attachment 2, with rows in mode 0 and columns in mode 1. -/
def W₂ (s : Fin 2) (g : Fin (S.n 2)) : Matrix (Fin (S.n 0)) (Fin (S.n 1)) R :=
  mixedSlice (fun h => P.x (opp s) 2 h) (fun h => P.x s 0 h) (fun h => P.x s 1 h) g

/-- The core `C^s` of side `s`, in the base of the ambient modes. -/
def core (s : Fin 2) : Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  ∑ h, Tensor.pure (S.base₀ (P.x s 0 h)) (S.base₁ (P.x s 1 h)) (S.base₂ (P.x s 2 h))

/-- The extra slices of attachment 0 on side `s`: slice mode 0, first matrix mode 2, right matrix
mode 1. -/
def slices₀ (s : Fin 2) : Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  (localTerms (fun b => (labelVec (labelB b) : Vec S.dim₀ R))
    (fun g c => (labelVec (labelD g c) : Vec S.dim₀ R)) S.F₀
    (leftD S.base₂ (P.W₀ s) (localQ S.u₀ (S.n 1)) (P.V 0) P.M₀ S.F₀)
    (fun b => L.Φ₀ *ᵥ -P.M₀ b) (fun c => L.Φ₀ *ᵥ Pi.single c 1)).swap.cycle

/-- The extra slices of attachment 1 on side `s`: slice mode 1, first matrix mode 2, right matrix
mode 0. -/
def slices₁ (s : Fin 2) : Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  (localTerms (fun b => (labelVec (labelB b) : Vec S.dim₁ R))
    (fun g c => (labelVec (labelD g c) : Vec S.dim₁ R)) S.F₁
    (leftD S.base₂ (P.W₁ s) (localQ S.u₁ (S.n 0)) (P.V 1) P.M₁ S.F₁)
    (fun b => L.Φ₁ *ᵥ -P.M₁ b) (fun c => L.Φ₁ *ᵥ Pi.single c 1)).cycle.cycle

/-- The extra slices of attachment 2 on side `s`: slice mode 2, first matrix mode 0, right matrix
mode 1. -/
def slices₂ (s : Fin 2) : Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  (localTerms (fun b => (labelVec (labelB b) : Vec S.dim₂ R))
    (fun g c => (labelVec (labelD g c) : Vec S.dim₂ R)) S.F₂
    (leftD S.base₀ (P.W₂ s) (localQ S.u₂ (S.n 1)) (P.V 2) P.M₂ S.F₂)
    (fun b => L.Φ₂ *ᵥ -P.M₂ b) (fun c => L.Φ₂ *ᵥ Pi.single c 1)).cycle

/-- The tensor of side `s`: the scaled core `scale · C^s` plus the extra slices of the three
attachments. -/
def tensor (s : Fin 2) : Tensor S.dim₀ S.dim₁ S.dim₂ R :=
  L.scale • P.core s + P.slices₀ L s + P.slices₁ L s + P.slices₂ L s

end Params

end OpenTanuki.Additivity.ExplicitPair
