import Catalogue.KaplanskyTypeFourLieAlgebras
import Catalogue.Properties.Families.ModularLieAlgebras

/-! The properties of the Kaplansky type-four Lie algebras `Kap_{4,a}(2m)` that the record O000214
asserts, over every field `F` of characteristic two, for every `m` and `a`.

* The bracket is alternating (`isAnticommutative`).
* The bracket is a Lie bracket (`isLie`). The basis `e_u`, `u ∈ Γ`, is graded by the group
  `𝔽_2^{2m}`, with `[e_u, e_v] = B(u, v) e_{u+v}`, and the vectors `u` of the basis elements are
  distinct (`vec_injective`). For `u, v ∈ Γ`, `Q(u + v) = B(u, v)`, so `e_{u+v}` exists whenever
  `B(u, v) ≠ 0` (`exists_index`), using that every vector is the vector of digits of a number
  below `2^{2m}`. The polar form `B(u, v) = ∑ i, (u_i v_{m+i} + u_{m+i} v_i)` (`polar_eq`) is
  bilinear and symmetric, so the Jacobi identity reduces to
  `B(v, w) B(u, v + w) = B(u, v) B(u + v, w) + B(u, w) B(v, u + w)`, whose two sides differ by
  `2 B(u, v) B(u, w) = 0`. -/

namespace Catalogue

open OpenTanuki Properties

namespace KaplanskyTypeFourLieAlgebras

variable {m a : ℕ}

/-- The bracket of `Kap_{4,a}(2m)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (m a : ℕ) (F : Type*) [Field F] [CharP F 2] :
    IsAnticommutative (KaplanskyTypeFourLieAlgebras m a F) :=
  mul_self m a F

/-- The polar form is `B(u, v) = ∑ i, (u_i v_{m+i} + u_{m+i} v_i)`. -/
theorem polar_eq (u v : Fin (2 * m) → ZMod 2) :
    polar m a u v = ∑ i : Fin m, (u ⟨i, by omega⟩ * v ⟨m + i, by omega⟩ +
      u ⟨m + i, by omega⟩ * v ⟨i, by omega⟩) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have regroup : ∀ s1 g1 s2 g2 s3 g3 : ZMod 2,
      s1 + g1 + (s2 + g2) + (s3 + g3) = (s1 + s2 + s3) + (g1 + g2 + g3) := fun _ _ _ _ _ _ => by
    ring
  simp only [polar, quadForm]
  rw [regroup, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hG : ((if h : 0 < m then (a : ZMod 2) * ((u + v) ⟨0, by omega⟩ ^ 2 +
      (u + v) ⟨m, by omega⟩ ^ 2) else 0) +
      (if h : 0 < m then (a : ZMod 2) * (u ⟨0, by omega⟩ ^ 2 + u ⟨m, by omega⟩ ^ 2) else 0) +
      (if h : 0 < m then (a : ZMod 2) * (v ⟨0, by omega⟩ ^ 2 + v ⟨m, by omega⟩ ^ 2) else 0)) =
      0 := by
    split_ifs with hm
    · simp only [Pi.add_apply]
      linear_combination (a : ZMod 2) * (u ⟨0, by omega⟩ ^ 2 + u ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
        v ⟨0, by omega⟩ ^ 2 + u ⟨m, by omega⟩ ^ 2 + u ⟨m, by omega⟩ * v ⟨m, by omega⟩ +
        v ⟨m, by omega⟩ ^ 2) * h2
    · simp
  rw [hG, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  linear_combination (u ⟨i, by omega⟩ * u ⟨m + i, by omega⟩ +
    v ⟨i, by omega⟩ * v ⟨m + i, by omega⟩) * h2

/-- The polar form is additive in its second argument. -/
theorem polar_add_right (u v w : Fin (2 * m) → ZMod 2) :
    polar m a u (v + w) = polar m a u v + polar m a u w := by
  simp only [polar_eq, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The polar form is additive in its first argument. -/
theorem polar_add_left (u v w : Fin (2 * m) → ZMod 2) :
    polar m a (u + v) w = polar m a u w + polar m a v w := by
  rw [polar_swap m a w (u + v), polar_add_right, polar_swap m a w u, polar_swap m a w v]

/-- The identity of the weights that the Jacobi identity reduces to:
`B(v, w) B(u, v + w) = B(u, v) B(u + v, w) + B(u, w) B(v, u + w)`. -/
theorem polar_jacobi (u v w : Fin (2 * m) → ZMod 2) :
    polar m a v w * polar m a u (v + w) =
      polar m a u v * polar m a (u + v) w + polar m a u w * polar m a v (u + w) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [polar_add_right, polar_add_left, polar_add_right, polar_swap m a u v]
  linear_combination (-(polar m a u v * polar m a u w)) * h2

/-- The entry of a list at an index below its length. -/
private theorem getD_of_lt {l : List ℕ} {k : ℕ} (h : k < l.length) : l.getD k 0 = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The numbers listed in `gamma m a` are below `2^{2m}` and their vectors `u` have `Q(u) = 1`. -/
private theorem mem_gamma {t : ℕ} (ht : t ∈ gamma m a) :
    t < 2 ^ (2 * m) ∧ quadForm m a (vec m t) = 1 := by
  simp only [gamma, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
  exact ht

/-- The degree `u ∈ 𝔽_2^{2m}` of the basis element at the index `k`. -/
private def deg (m a : ℕ) (k : Fin (gamma m a).length) : Fin (2 * m) → ZMod 2 :=
  vec m ((gamma m a).getD k 0)

/-- The degree of each basis element lies in `Γ`. -/
private theorem quadForm_deg (k : Fin (gamma m a).length) : quadForm m a (deg m a k) = 1 := by
  rw [deg, getD_of_lt k.2]
  exact (mem_gamma (List.getElem_mem k.2)).2

/-- Distinct basis elements have distinct degrees. -/
theorem vec_injective : Function.Injective (deg m a) := by
  intro i j h
  rw [deg, deg, getD_of_lt i.2, getD_of_lt j.2] at h
  have heq := cast_digitsVec_injective (2 * m) (mem_gamma (List.getElem_mem i.2)).1
    (mem_gamma (List.getElem_mem j.2)).1 (fun k => congrFun h k)
  have hnd : (gamma m a).Nodup := List.nodup_range.filter _
  exact Fin.ext ((hnd.getElem_inj_iff).mp heq)

/-- Every vector `y` with `Q(y) = 1` is the degree of a basis element. -/
theorem exists_index (y : Fin (2 * m) → ZMod 2) (hy : quadForm m a y = 1) :
    ∃ k, deg m a k = y := by
  obtain ⟨t, ht, hty⟩ := exists_cast_digitsVec_eq (b := 2) (2 * m) y
  have hvec : vec m t = y := funext hty
  have hmem : t ∈ gamma m a := by
    simp only [gamma, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨ht, by rw [hvec, hy]⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, hk⟩, by rw [deg, getD_of_lt hk, hget, hvec]⟩

/-- For `u, v ∈ Γ`, `B(u, v) = 0` unless `u + v` is the degree of a basis element. -/
private theorem polar_eq_zero {u v : Fin (2 * m) → ZMod 2} (hu : quadForm m a u = 1)
    (hv : quadForm m a v = 1) (h : ¬ ∃ k, deg m a k = u + v) : polar m a u v = 0 := by
  by_contra hne
  have h1 : polar m a u v = 1 := by
    revert hne
    generalize polar m a u v = z
    decide +revert
  apply h
  refine exists_index (u + v) ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  have := h1
  rw [polar, hu, hv] at this
  linear_combination this - h2

/-- The bracket of `Kap_{4,a}(2m)` satisfies the Jacobi identity in Leibniz form. -/
theorem leibniz (m a : ℕ) (F : Type*) [Field F] [CharP F 2]
    (x y z : KaplanskyTypeFourLieAlgebras m a F) : x * (y * z) = x * y * z + y * (x * z) := by
  refine StructAlg.leibniz_of_group_graded (deg m a) vec_injective
    (fun u v => ZMod.castHom (dvd_refl 2) F (polar m a u v)) (fun i j k => rfl)
    (fun i j k l _ => ?_) x y z
  have hz : ∀ (i j : Fin (gamma m a).length), ¬ (∃ n, deg m a n = deg m a i + deg m a j) →
      ZMod.castHom (dvd_refl 2) F (polar m a (deg m a i) (deg m a j)) = 0 := fun i j h => by
    rw [polar_eq_zero (quadForm_deg i) (quadForm_deg j) h, map_zero]
  rw [ite_mul_of_not (hz j k), ite_mul_of_not (hz i j), ite_mul_of_not (hz i k),
    ← map_mul, ← map_mul, ← map_mul, ← map_add, polar_jacobi]

/-- The bracket of `Kap_{4,a}(2m)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (m a : ℕ) (F : Type*) [Field F] [CharP F 2] :
    IsLie (KaplanskyTypeFourLieAlgebras m a F) :=
  isLie_of_leibniz (mul_self m a F) (leibniz m a F)

end KaplanskyTypeFourLieAlgebras

end Catalogue
