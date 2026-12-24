import Catalogue.MatrixRingsOverIntegersModuloPrimePowers
import Catalogue.Properties.MatrixAlgebras
import Catalogue.Properties.Support.Rings
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.ZMod.LocalRing

/-! The properties of the matrix rings `M_n(ℤ/p^k)` that the record O000956 asserts, for a prime
`p`. Since `M_n(ℤ/p^k)` is the matrix algebra `M_n(R)` over `R = ℤ/p^k`, most statements are the
statements for the matrix algebras of O000100.

* `M_n(ℤ/p^k)` is unital and associative (`isUnital`, `isAssociative`), finite, Artinian, and
  noetherian (`isFiniteRing`, `isArtinianRing`, `isNoetherianRing`).
* It is commutative for `n ≤ 1` (`isCommutative`) and not commutative for `n ≥ 2` and `k ≥ 1`
  (`not_isCommutative`).
* For `k = 1` it is the matrix ring over the field `𝔽_p`, which is simple for `n ≥ 1` and
  semisimple (`isSimple`, `isSemisimple`). For `k ≥ 2` and `n ≥ 1` it is neither: the reduction
  `M_n(ℤ/p^k) → M_n(𝔽_p)` is a nonzero homomorphism that is not injective (`not_isSimple`), and
  `p · 1` is a nonzero nilpotent element of the center (`not_isSemisimple`).
* `M_n(ℤ/p^k)` is Frobenius over `ℤ/p^k` with the trace form `(X, Y) ↦ tr(XY)`
  (`isFrobeniusOver`).
* For `k ≥ 1`, `M_1(ℤ/p^k) ≅ ℤ/p^k` is local (`isLocal_one`), and `M_n(ℤ/p^k)` is not local for
  `n ≥ 2` (`not_isLocal`). -/

namespace Catalogue.MatrixRingsOverIntegersModuloPrimePowers

open Properties

/-- Let `n`, `p`, and `k` be natural numbers. Then `M_n(ℤ/p^k)` is unital, with the identity
matrix as identity. -/
theorem isUnital (n p k : ℕ) : Properties.IsUnital (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  MatrixAlgebras.isUnital n _

/-- Let `n`, `p`, and `k` be natural numbers. Then `M_n(ℤ/p^k)` is associative. -/
theorem isAssociative (n p k : ℕ) : IsAssociative (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  MatrixAlgebras.isAssociative n _

/-- Let `n ≤ 1`, and let `p` and `k` be natural numbers. Then `M_n(ℤ/p^k)` is commutative. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (p k : ℕ) :
    IsCommutative (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  MatrixAlgebras.isCommutative hn _

/-- For a prime `p` and `k ≥ 1`, the ring `ℤ/p^k` is nontrivial. -/
private theorem nontrivial (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    Nontrivial (ZMod (p ^ k)) :=
  ZMod.nontrivial_iff.2 (Nat.one_lt_pow hk (Fact.out : p.Prime).one_lt).ne'

/-- Let `n ≥ 2`, let `p` be a prime, and let `k ≥ 1`. Then `M_n(ℤ/p^k)` is not commutative. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ¬IsCommutative (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have := nontrivial p hk
  MatrixAlgebras.not_isCommutative hn _

/-- For a prime `p`, the ring `ℤ/p^k` is finite. -/
private theorem finite_zmod (p : ℕ) [Fact p.Prime] (k : ℕ) : Finite (ZMod (p ^ k)) :=
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  inferInstance

/-- Let `n` be a natural number, `p` a prime, and `k` a natural number. Then `M_n(ℤ/p^k)` is
finite, with `p^(kn^2)` elements. -/
theorem isFiniteRing (n p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsFiniteRing (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have := finite_zmod p k
  inferInstanceAs (Finite (Matrix (Fin n) (Fin n) (ZMod (p ^ k))))

/-- Let `n` be a natural number, `p` a prime, and `k` a natural number. Then `M_n(ℤ/p^k)` is
Artinian, being finite. -/
theorem isArtinianRing (n p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsArtinianRing (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have : Finite (MatrixRingsOverIntegersModuloPrimePowers n p k) := isFiniteRing n p k
  isArtinian_of_finite

/-- Let `n` be a natural number, `p` a prime, and `k` a natural number. Then `M_n(ℤ/p^k)` is
noetherian, being finite. -/
theorem isNoetherianRing (n p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsNoetherianRing (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have : Finite (MatrixRingsOverIntegersModuloPrimePowers n p k) := isFiniteRing n p k
  isNoetherian_of_finite _ _

/-- Let `n ≥ 1` and let `p` be a prime. Then `M_n(ℤ/p)` is simple. -/
theorem isSimple {n : ℕ} (hn : 0 < n) (p : ℕ) [Fact p.Prime] :
    IsSimple (MatrixRingsOverIntegersModuloPrimePowers n p 1) :=
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  MatrixAlgebras.isSimple hn _

/-- Let `n` be a natural number and `p` a prime. Then `M_n(ℤ/p)` is semisimple. -/
theorem isSemisimple (n p : ℕ) [Fact p.Prime] :
    IsSemisimple (MatrixRingsOverIntegersModuloPrimePowers n p 1) :=
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  MatrixAlgebras.isSemisimple n _

/-- For a prime `p` and `k ≥ 2`, the residue of `p` in `ℤ/p^k` is not zero. -/
private theorem natCast_ne_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ((p : ℕ) : ZMod (p ^ k)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h' : p ^ k ∣ p ^ 1 := by rwa [pow_one]
  rw [Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at h'
  omega

/-- The scalar matrix `p · 1` of `M_n(ℤ/p^k)`, for `n ≥ 1` and `k ≥ 2`, is not zero. -/
private theorem scalar_ne_zero {n : ℕ} (hn : 0 < n) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    Matrix.scalar (Fin n) ((p : ℕ) : ZMod (p ^ k)) ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply] at this
  exact natCast_ne_zero p hk this

/-- Let `n ≥ 1`, let `p` be a prime, and let `k ≥ 2`. Then `M_n(ℤ/p^k)` is not simple: the
reduction modulo `p` of the entries is a homomorphism onto the nonzero ring `M_n(𝔽_p)` that sends
the nonzero scalar matrix `p · 1` to `0`. -/
theorem not_isSimple {n : ℕ} (hn : 0 < n) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ¬IsSimple (MatrixRingsOverIntegersModuloPrimePowers n p k) := by
  intro h
  have : IsSimpleRing (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hinj := (φ.mapMatrix : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) →+* _).injective
  apply scalar_ne_zero hn p hk
  apply hinj
  rw [map_zero, RingHom.mapMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero φ),
    map_natCast, ZMod.natCast_self, Matrix.diagonal_zero]

/-- Let `n ≥ 1`, let `p` be a prime, and let `k ≥ 2`. Then `M_n(ℤ/p^k)` is not semisimple, since
the scalar matrix `p · 1` is a nonzero nilpotent element of its center. -/
theorem not_isSemisimple {n : ℕ} (hn : 0 < n) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ¬IsSemisimple (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  not_isSemisimple_of_isNilpotent_of_commute
    (fun y => Matrix.scalar_commute _ (fun r => Commute.all _ r) y)
    ⟨k, by rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]⟩ (scalar_ne_zero hn p hk)

/-- Let `n` be a natural number, `p` a prime, and `k` a natural number. Then `M_n(ℤ/p^k)` is
Frobenius over `ℤ/p^k`, with the linear form `X ↦ tr(X)`: the pairing `(X, Y) ↦ tr(XY)` identifies
`M_n(ℤ/p^k)` with its dual, since `tr(X E_ji) = tr(E_ji X) = x_ij`. -/
theorem isFrobeniusOver (n p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsFrobeniusOver (ZMod (p ^ k)) (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have := finite_zmod p k
  isFrobeniusOver_of_nondegenerate (MatrixRingsOverIntegersModuloPrimePowers.basis n p k)
    (Matrix.traceLinearMap (Fin n) (ZMod (p ^ k)) (ZMod (p ^ k)))
    (fun X hX => by
      ext i j
      have h := hX (Matrix.single j i 1)
      rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_single] at h
      simpa using h)
    (fun X hX => by
      ext i j
      have h := hX (Matrix.single j i 1)
      rw [Matrix.traceLinearMap_apply, Matrix.trace_single_mul] at h
      simpa using h)

/-- Let `p` be a prime and `k ≥ 1`. Then `M_1(ℤ/p^k) ≅ ℤ/p^k` is local. -/
theorem isLocal_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    IsLocal (MatrixRingsOverIntegersModuloPrimePowers 1 p k) :=
  have : NeZero k := ⟨hk⟩
  (isLocal_congr Matrix.uniqueRingEquiv).2 (inferInstanceAs (IsLocalRing (ZMod (p ^ k))))

/-- Let `n ≥ 2`, let `p` be a prime, and let `k ≥ 1`. Then `M_n(ℤ/p^k)` is not local. -/
theorem not_isLocal {n : ℕ} (hn : 2 ≤ n) (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ¬IsLocal (MatrixRingsOverIntegersModuloPrimePowers n p k) :=
  have := nontrivial p hk
  MatrixAlgebras.not_isLocal hn _

end Catalogue.MatrixRingsOverIntegersModuloPrimePowers
