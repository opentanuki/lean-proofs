import Catalogue.Support.Combinatorial
import Mathlib.GroupTheory.Coxeter.Length

/-! The Iwahori-Hecke algebras of finite Coxeter groups and their maps: O000261 (Iwahori-Hecke
algebras of finite Coxeter groups), M000511 (Iwahori-Hecke multiplication), M000808 (Iwahori-Hecke
algebra squaring), M000809 (Iwahori-Hecke algebra commutator), M000904 (Iwahori-Hecke algebra
anti-involution), and M001003 (Iwahori-Hecke multiplication of type A).

A finite Coxeter system `(W, S)` is Mathlib's `CoxeterSystem M W` for a Coxeter matrix `M`, with its
length function `ℓ`, together with an enumeration `e : Fin d ≃ W` of the group, which gives the
basis `T_{e 0}, …, T_{e (d - 1)}`; the record orders the basis by the enumeration given with the
Coxeter system. The product is computed from the record's rules: `T_s` acts on a coefficient vector
`v = ∑_w v_w T_w` by `T_s T_w = T_{sw}` when `ℓ(sw) > ℓ(w)` and `T_s T_w = (q - 1) T_w + q
T_{sw}` when `ℓ(sw) < ℓ(w)`, and `T_x T_y := T_{s₁} ⋯ T_{s_k} T_y` for a reduced word `s₁ ⋯
s_k` of `x`, chosen by `Classical.choose`. That this does not depend on the reduced word, that
`T_x T_y = T_{xy}` when `ℓ(xy) = ℓ(x) + ℓ(y)` for all `x`, and that the product is associative are
the theorems behind the record's definition and are not proved here, so no ring or algebra instance
is given; the tests check the record's rules for `T_1` and `T_s` for every finite Coxeter system,
and products on the dihedral group of order `6`.

For the type A record M001003, `W` is the symmetric group `S_n` with the adjacent transpositions
`s_i = (i, i+1)`, whose Coxeter system is not in Mathlib. The algebra `H_n(q)` is defined directly:
a permutation `w` is its one-line notation `w(1) ⋯ w(n)`, the basis `T_w` is ordered
lexicographically by these words (the identity first), `ℓ(w)` is the number of inversions, and
`s_i w` exchanges the values `i` and `i + 1`. The structure constants are integer polynomials in
`q`, computed with the same rules by peeling off the least left descent, and evaluated at `q`. -/

namespace Catalogue

open OpenTanuki Module

namespace IwahoriHeckeAlgebras

/-- The action of `T_s` on the coefficient vector `v` of `∑_w v_w T_w`:
`(T_s v)_w = v_{sw} + (q - 1) v_w` when `ℓ(sw) < ℓ(w)` and `q v_{sw}` otherwise, from
`T_s T_w = T_{sw}` for `ℓ(sw) > ℓ(w)` and `T_s T_w = (q - 1) T_w + q T_{sw}` for `ℓ(sw) < ℓ(w)`. -/
noncomputable def simpleAction {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) {F : Type*} [Field F] (q : F) (s : B) (v : W → F) : W → F :=
  fun w => if cs.length (cs.simple s * w) < cs.length w then v (cs.simple s * w) + (q - 1) * v w
    else q * v (cs.simple s * w)

/-- A reduced word of `x`, chosen among those that exist. -/
noncomputable def reducedWord {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (x : W) : List B :=
  Classical.choose (cs.exists_isReduced x)

/-- The action of `T_x` on coefficient vectors, `T_{s₁} (T_{s₂} (⋯ (T_{s_k} v)))` for the chosen
reduced word `s₁ ⋯ s_k` of `x`. -/
noncomputable def leftAction {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) {F : Type*} [Field F] (q : F) (x : W) (v : W → F) : W → F :=
  (reducedWord cs x).foldr (simpleAction cs q) v

/-- The structure constants of `H_q(W)` in the basis `T_{e a}`: the coefficient of `T_{e c}` in
`T_{e a} T_{e b}`. -/
noncomputable def tensor {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] [DecidableEq W]
    (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F] (q : F) :
    Tensor d d d F :=
  fun a b c => leftAction cs q (e a) (Pi.single (e b) 1) (e c)

end IwahoriHeckeAlgebras

/-- The Iwahori-Hecke algebra `H_q(W)` of a finite Coxeter system `(W, S)` over a field `F` with
parameter `q`, with the elements of `W` enumerated by `e`: the algebra with basis `T_w` for `w ∈ W`
and product `T_x T_y := T_{s₁} (⋯ (T_{s_k} T_y))` for the chosen reduced word `s₁ ⋯ s_k` of `x`,
where `T_s T_w := T_{sw}` when `ℓ(sw) > ℓ(w)` and `T_s T_w := (q - 1) T_w + q T_{sw}` when
`ℓ(sw) < ℓ(w)`. -/
abbrev IwahoriHeckeAlgebras {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]
    (q : F) : Type _ :=
  StructAlg F (IwahoriHeckeAlgebras.tensor cs e F q)

/-- The basis `T_{e 0}, …, T_{e (d - 1)}` of `H_q(W)`. -/
noncomputable def IwahoriHeckeAlgebras.basis {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*)
    [Field F] (q : F) : Basis (Fin d) F (IwahoriHeckeAlgebras cs e F q) :=
  StructAlg.basis

/-- Iwahori-Hecke multiplication, the bilinear map `(x, y) ↦ xy` of `H_q(W)`. -/
noncomputable def iwahoriHeckeMultiplication {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*)
    [Field F] (q : F) :
    IwahoriHeckeAlgebras cs e F q →ₗ[F] IwahoriHeckeAlgebras cs e F q →ₗ[F]
      IwahoriHeckeAlgebras cs e F q :=
  LinearMap.mul F (IwahoriHeckeAlgebras cs e F q)

/-- Squaring in `H_q(W)`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `T_{e a}` as
polynomials in the coordinates of `x`. -/
noncomputable def iwahoriHeckeSquaring {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]
    (q : F) : Fin d → MvPolynomial (Fin d) F :=
  diagonalPolynomial (IwahoriHeckeAlgebras.basis cs e F q) (IwahoriHeckeAlgebras.basis cs e F q)
    (LinearMap.mul F (IwahoriHeckeAlgebras cs e F q))

/-- The commutator of `H_q(W)`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def iwahoriHeckeCommutator {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*) [Field F]
    (q : F) :
    IwahoriHeckeAlgebras cs e F q →ₗ[F] IwahoriHeckeAlgebras cs e F q →ₗ[F]
      IwahoriHeckeAlgebras cs e F q :=
  LinearMap.mul F (IwahoriHeckeAlgebras cs e F q) -
    (LinearMap.mul F (IwahoriHeckeAlgebras cs e F q)).flip

/-- The anti-involution `x* := ∑_w x_w T_{w⁻¹}` of `H_q(W)`: the linear map that sends `T_w` to the
sum of the basis elements `T_v` with `v = w⁻¹`, which is `T_{w⁻¹}`. -/
noncomputable def iwahoriHeckeAntiInvolution {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] [DecidableEq W] (cs : CoxeterSystem M W) {d : ℕ} (e : Fin d ≃ W) (F : Type*)
    [Field F] (q : F) : IwahoriHeckeAlgebras cs e F q →ₗ[F] IwahoriHeckeAlgebras cs e F q :=
  basisRelabel (IwahoriHeckeAlgebras.basis cs e F q) fun a c => decide (e c = (e a)⁻¹)

namespace IwahoriHeckeAlgebras

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
  (cs : CoxeterSystem M W) {F : Type*} [Field F] (q : F)

/-- The chosen reduced word of `1` is empty, so `T_1` acts as the identity. -/
theorem reducedWord_one : reducedWord cs (1 : W) = [] := by
  have h := Classical.choose_spec (cs.exists_isReduced (1 : W))
  have hl := h.1
  rw [CoxeterSystem.IsReduced, ← h.2, cs.length_one] at hl
  exact List.eq_nil_of_length_eq_zero hl.symm

/-- The chosen reduced word of a simple reflection `s` is a single letter `t` with `s_t = s`. -/
theorem reducedWord_simple (i : B) :
    ∃ t, reducedWord cs (cs.simple i) = [t] ∧ cs.simple t = cs.simple i := by
  have h := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  have hl := h.1
  rw [CoxeterSystem.IsReduced, ← h.2, cs.length_simple] at hl
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl.symm
  refine ⟨t, ht, ?_⟩
  have := h.2
  rw [ht, CoxeterSystem.wordProd_singleton] at this
  exact this.symm

/-- `T_1` acts as the identity. -/
theorem leftAction_one (v : W → F) : leftAction cs q 1 v = v := by
  rw [leftAction, reducedWord_one]
  rfl

/-- `T_s` acts by the record's rule for simple reflections. -/
theorem leftAction_simple (i : B) (v : W → F) :
    leftAction cs q (cs.simple i) v = simpleAction cs q i v := by
  obtain ⟨t, ht, hst⟩ := reducedWord_simple cs i
  rw [leftAction, ht, List.foldr_cons, List.foldr_nil]
  funext w
  simp only [simpleAction, hst]

end IwahoriHeckeAlgebras

/-! ### Type A -/

namespace IwahoriHeckeAlgebras.TypeA

/-- The permutations of `{1, …, n}` in one-line notation `w(1) ⋯ w(n)`, in lexicographic order. -/
def perms (n : ℕ) : List (List ℕ) :=
  (words (pid n) n).filter fun w => decide w.Nodup

/-- The length `ℓ(w)` of a permutation in one-line notation: its number of inversions, the pairs
of positions `a < b` with `w(a) > w(b)`. -/
def inversions (w : List ℕ) : ℕ :=
  ((List.range w.length).flatMap fun a => (List.range w.length).filter fun b =>
    a < b && w.getD b 0 < w.getD a 0).length

/-- The product `s_i w` of the adjacent transposition `s_i = (i, i+1)` and `w`: the values `i` and
`i + 1` of the one-line notation of `w` are exchanged. -/
def swapValues (i : ℕ) (w : List ℕ) : List ℕ :=
  w.map fun v => if v = i then i + 1 else if v = i + 1 then i else v

/-- The least left descent of `w`: the least `1 ≤ i < n` with `ℓ(s_i w) < ℓ(w)`, that is, with
`i + 1` before `i` in the one-line notation of `w`, or `none` for the identity. -/
def leftDescent (n : ℕ) (w : List ℕ) : Option ℕ :=
  (List.range' 1 (n - 1)).find? fun i => inversions (swapValues i w) < inversions w

/-- The sum of two integer polynomials in `q` given by their lists of coefficients. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], p => p
  | p, [] => p
  | a :: p, b :: p' => (a + b) :: padd p p'

/-- The product of an integer polynomial in `q` by `q - 1`. -/
def pmulQSubOne (p : List ℤ) : List ℤ :=
  padd (0 :: p) (p.map (- ·))

/-- The action of `T_{s_i}` on the vector `V` of polynomial coefficients of `∑_w V_w T_w`, indexed
by the permutations in order: `(T_s V)_w = V_{sw} + (q - 1) V_w` when `ℓ(sw) < ℓ(w)` and `q V_{sw}`
otherwise. -/
def simpleAction (n i : ℕ) (V : List (List ℤ)) : List (List ℤ) :=
  (perms n).map fun w =>
    let sw := swapValues i w
    let vsw := V.getD ((perms n).idxOf sw) []
    if inversions sw < inversions w then padd vsw (pmulQSubOne (V.getD ((perms n).idxOf w) []))
    else 0 :: vsw

/-- The action of `T_x` on coefficient vectors, `T_x V = T_{s_i} (T_{s_i x} V)` for the least left
descent `s_i` of `x`, so that `ℓ(x) = ℓ(s_i x) + 1`, for at most `f` steps. -/
def leftAction (n : ℕ) : ℕ → List ℕ → List (List ℤ) → List (List ℤ)
  | 0, _, V => V
  | f + 1, x, V =>
    match leftDescent n x with
    | none => V
    | some i => simpleAction n i (leftAction n f (swapValues i x) V)

/-- An integer polynomial without its trailing zero coefficients. -/
def trim (p : List ℤ) : List ℤ :=
  (p.reverse.dropWhile (· == 0)).reverse

/-- The coefficient of `T_{w_c}` in `T_{w_a} T_{w_b}` as the list of coefficients of an integer
polynomial in `q`, for the permutations `w_a`, `w_b`, `w_c` at positions `a`, `b`, `c`. -/
def structurePoly (n a b c : ℕ) : List ℤ :=
  trim ((leftAction n (n * n) ((perms n).getD a [])
    ((perms n).map fun w => if w = (perms n).getD b [] then [1] else [])).getD c [])

/-- The structure constants of `H_n(q)` in the basis `T_w`: the polynomials `structurePoly`
evaluated at `q`. -/
def tensor (n : ℕ) (F : Type*) [Field F] (q : F) :
    Tensor (perms n).length (perms n).length (perms n).length F :=
  fun a b c => ((structurePoly n a b c).mapIdx fun k (t : ℤ) => (t : F) * q ^ k).sum

end IwahoriHeckeAlgebras.TypeA

/-- The type A Iwahori-Hecke algebra `H_n(q) := H_q(S_n)` over a field `F`, for the symmetric
group `S_n` generated by the adjacent transpositions: the algebra with basis `T_w` for the
permutations `w`, with the structure constants given by the record's rules. -/
abbrev IwahoriHeckeAlgebras.TypeA.Algebra (n : ℕ) (F : Type*) [Field F] (q : F) : Type _ :=
  StructAlg F (IwahoriHeckeAlgebras.TypeA.tensor n F q)

/-- The basis `T_w` of `H_n(q)`, in the lexicographic order of the one-line notations of the
permutations `w`. -/
noncomputable def IwahoriHeckeAlgebras.TypeA.basis (n : ℕ) (F : Type*) [Field F] (q : F) :
    Basis (Fin (IwahoriHeckeAlgebras.TypeA.perms n).length) F
      (IwahoriHeckeAlgebras.TypeA.Algebra n F q) :=
  StructAlg.basis

/-- Iwahori-Hecke multiplication of type A, the bilinear map `(x, y) ↦ xy` of `H_n(q)`, the
Iwahori-Hecke algebra of `S_n` with the adjacent transpositions as generators. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def iwahoriHeckeMultiplicationTypeA (n : ℕ) (F : Type*) [Field F] (q : F) :
    IwahoriHeckeAlgebras.TypeA.Algebra n F q →ₗ[F] IwahoriHeckeAlgebras.TypeA.Algebra n F q →ₗ[F]
      IwahoriHeckeAlgebras.TypeA.Algebra n F q :=
  LinearMap.mul F (IwahoriHeckeAlgebras.TypeA.Algebra n F q)

end Catalogue
