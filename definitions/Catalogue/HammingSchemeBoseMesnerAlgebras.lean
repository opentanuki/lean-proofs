import Catalogue.Support.Combinatorial

/-! The Bose-Mesner algebras of the Hamming schemes and their maps: O000283 (Bose-Mesner algebras of
the Hamming schemes), M000533 (Multiplication of the Bose-Mesner algebras of the Hamming
schemes), M000866 (Hamming Bose-Mesner algebra squaring), M000908 (Hamming Bose-Mesner algebra
Hadamard product), and M000909 (Hamming Bose-Mesner algebra Fourier transform).

The words of length `n` over the alphabet `{0, …, q - 1}` are lists of natural numbers, and the
intersection number `p^k_{ij}` is computed by counting the words `z` at distance `i` from the word
`x := 0 ⋯ 0` and at distance `j` from the word `y := 1 ⋯ 1 0 ⋯ 0` with `k` letters `1`, which lie
at distance `k`. The algebra is given by these structure constants in the basis `A_0, …, A_n`.
The record asks for an alphabet of size `q ≥ 2`, which is the hypothesis `2 ≤ q`. No ring or
algebra instance is given: associativity, which holds because the products are those of the
distance matrices, is not proved. -/

namespace Catalogue

open OpenTanuki Module

namespace HammingSchemeBoseMesnerAlgebras

/-- The Hamming distance of two words, the number of positions in which they differ. -/
def dist (u v : List ℕ) : ℕ :=
  ((List.zipWith (fun a b => a != b) u v).filter id).length

/-- The word `1 ⋯ 1 0 ⋯ 0` of length `n` with `k` letters `1`, at distance `k` from `0 ⋯ 0`. -/
def wordAt (n k : ℕ) : List ℕ :=
  List.replicate k 1 ++ List.replicate (n - k) 0

/-- The intersection number `p^k_{ij}` of the Hamming scheme `H(n, q)`: the number of words `z` of
length `n` over `{0, …, q - 1}` at distance `i` from `0 ⋯ 0` and at distance `j` from the word
`wordAt n k`, which lies at distance `k` from `0 ⋯ 0`. -/
def intersectionNumber (n q i j k : ℕ) : ℕ :=
  ((words (List.range q) n).filter fun z =>
    dist (List.replicate n 0) z == i && dist z (wordAt n k) == j).length

/-- The structure constants of the Bose-Mesner algebra in the basis `A_0, …, A_n`:
`A_i A_j = ∑_k p^k_{ij} A_k`. -/
def tensor (n q : ℕ) (F : Type*) [Field F] : Tensor (n + 1) (n + 1) (n + 1) F :=
  fun i j k => (intersectionNumber n q i j k : F)

end HammingSchemeBoseMesnerAlgebras

/-- The Bose-Mesner algebra `𝒜(H(n, q))` of the Hamming scheme over a field `F`, for an alphabet of
size `q ≥ 2`: the span of the distance matrices `A_0, …, A_n` of the words of length `n`, given by
its structure constants `A_i A_j = ∑_k p^k_{ij} A_k`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
abbrev HammingSchemeBoseMesnerAlgebras (n q : ℕ) (_hq : 2 ≤ q) (F : Type*) [Field F] : Type _ :=
  StructAlg F (HammingSchemeBoseMesnerAlgebras.tensor n q F)

/-- The basis `A_0, …, A_n` of `𝒜(H(n, q))`, where `A_i` is the matrix of the pairs of words at
distance `i`. -/
noncomputable def HammingSchemeBoseMesnerAlgebras.basis (n q : ℕ) (hq : 2 ≤ q) (F : Type*)
    [Field F] : Basis (Fin (n + 1)) F (HammingSchemeBoseMesnerAlgebras n q hq F) :=
  StructAlg.basis

/-- Multiplication of the Bose-Mesner algebra of the Hamming scheme, the bilinear map `(x, y) ↦ xy`
of `𝒜(H(n, q))`, whose coordinates are `z_k := ∑_{i,j} p^k_{ij} x_i y_j`. The record takes `n ≥ 1`;
the definition also accepts `n = 0`. -/
noncomputable def hammingBoseMesnerMultiplication (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    HammingSchemeBoseMesnerAlgebras n q hq F →ₗ[F] HammingSchemeBoseMesnerAlgebras n q hq F →ₗ[F]
      HammingSchemeBoseMesnerAlgebras n q hq F :=
  LinearMap.mul F (HammingSchemeBoseMesnerAlgebras n q hq F)

/-- Squaring in `𝒜(H(n, q))`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `A_0, …, A_n`
as polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def hammingBoseMesnerSquaring (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
  diagonalPolynomial (HammingSchemeBoseMesnerAlgebras.basis n q hq F)
    (HammingSchemeBoseMesnerAlgebras.basis n q hq F)
    (LinearMap.mul F (HammingSchemeBoseMesnerAlgebras n q hq F))

/-- The entrywise (Hadamard) product of `𝒜(H(n, q))`, `x ∘ y := ∑_i x_i y_i A_i`, from `A_i ∘ A_j =
δ_{ij} A_i`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def hammingBoseMesnerHadamardProduct (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F] :
    HammingSchemeBoseMesnerAlgebras n q hq F →ₗ[F] HammingSchemeBoseMesnerAlgebras n q hq F →ₗ[F]
      HammingSchemeBoseMesnerAlgebras n q hq F :=
  LinearMap.mk₂ F (fun x y => StructAlg.equivFun.symm fun k => x k * y k)
    (fun x x' y => StructAlg.ext fun k => add_mul (x k) (x' k) (y k))
    (fun c x y => StructAlg.ext fun k => mul_assoc c (x k) (y k))
    (fun x y y' => StructAlg.ext fun k => mul_add (x k) (y k) (y' k))
    (fun c x y => StructAlg.ext fun k => mul_left_comm (x k) c (y k))

/-- The Krawtchouk polynomial `K_i(j) := ∑_{s=0}^{i} (-1)^s (q - 1)^(i - s) C(j, s) C(n - j, i - s)`
of the Hamming scheme `H(n, q)`. -/
def HammingSchemeBoseMesnerAlgebras.krawtchouk (n q i j : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (i + 1),
    (-1) ^ s * ((q : ℤ) - 1) ^ (i - s) * (j.choose s : ℤ) * ((n - j).choose (i - s) : ℤ)

/-- The Fourier transform of `𝒜(H(n, q))`, `x ↦ x̂` with `x̂_j := ∑_{i=0}^{n} K_i(j) x_i` for `0 ≤ j
≤ n`, a linear map to the coordinate space `Fin (n + 1) → F`. The record asks that the
characteristic of `F` not divide `q`, which is the hypothesis `(q : F) ≠ 0`. The record takes
`n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def hammingBoseMesnerFourierTransform (n q : ℕ) (hq : 2 ≤ q) (F : Type*) [Field F]
    (_hqF : (q : F) ≠ 0) : HammingSchemeBoseMesnerAlgebras n q hq F →ₗ[F] (Fin (n + 1) → F) :=
  (Matrix.of fun j i : Fin (n + 1) =>
      (HammingSchemeBoseMesnerAlgebras.krawtchouk n q i j : F)).mulVecLin ∘ₗ
    (HammingSchemeBoseMesnerAlgebras.basis n q hq F).equivFun.toLinearMap

end Catalogue
