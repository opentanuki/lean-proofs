import Catalogue.FaceSemigroupAlgebrasLineArrangements
import Catalogue.Properties.Support.MatricesSemigroups

/-! The properties of the face semigroup algebras `F[𝓕_c]` of an arrangement of `c ≥ 2` lines
through the origin of `ℝ^2` that the record O000293 asserts, and their commutativity, which the
record does not state. A face is its sign vector `(g(0), …, g(c - 1))` relative to the lines,
written `face c g`, and the product of faces takes, at each line, the sign of the first factor
unless it is `0`.

* The product of sign vectors is associative (`mul_assoc`), and the origin, with all signs `0`, is
  a two-sided identity for the sign vectors of length `c` (`zero_mul`, `mul_zero`).
* The faces are listed without repetitions (`nodup_faces`): the ray `R_j` has a single zero sign,
  at the line `L_{j mod c}` (`raySign_eq_zero_iff`), the sectors have none, and distinct rays or
  distinct sectors differ at some line (`ray_injective`, `sector_injective`).
* The product of two faces is a face (`mul_mem_faces`): a sector times any face is the sector,
  the origin times a face is that face, and a ray `R_j` times a face `B` is `R_j` if `B` has sign
  `0` at `L_{j mod c}`, and otherwise one of the two sectors `S_j`, `S_{j-1}` next to `R_j`, which
  agree with `R_j` off that line and have opposite signs on it (`sector_eq_ray`,
  `sector_prev_eq_ray`, `sector_ray_zero`).
* So `F[𝓕_c]` is associative and unital (`isAssociative`, `isUnital`).
* `F[𝓕_c]` is not commutative (`not_isCommutative`): the opposite rays `R_0` and `R_c` on the line
  `L_1` satisfy `R_0 R_c = R_0` and `R_c R_0 = R_c`. -/

namespace Catalogue

open OpenTanuki Properties

namespace FaceSemigroupAlgebrasLineArrangements

/-! ### Products of sign vectors -/

/-- The product of sign vectors is associative. -/
theorem mul_assoc : ∀ A B C : List ℤ, mul (mul A B) C = mul A (mul B C)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: A, b :: B, c :: C => by
    simp only [mul, List.zipWith_cons_cons] at mul_assoc ⊢
    rw [mul_assoc A B C]
    congr 1
    by_cases ha : a = 0 <;> simp [ha]

/-- The origin, with all signs `0`, is a left identity for the sign vectors of length `c`. -/
theorem zero_mul : ∀ A : List ℤ, mul (List.replicate A.length 0) A = A
  | [] => rfl
  | a :: A => by
    simp only [mul, List.length_cons, List.replicate_succ, List.zipWith_cons_cons] at zero_mul ⊢
    rw [zero_mul A]
    simp

/-- The origin, with all signs `0`, is a right identity for the sign vectors of length `c`. -/
theorem mul_zero : ∀ A : List ℤ, mul A (List.replicate A.length 0) = A
  | [] => rfl
  | a :: A => by
    simp only [mul, List.length_cons, List.replicate_succ, List.zipWith_cons_cons] at mul_zero ⊢
    rw [mul_zero A]
    by_cases ha : a = 0 <;> simp [ha]

/-! ### Sign vectors as functions -/

/-- The sign vector `(g(0), …, g(c - 1))`. -/
def face (c : ℕ) (g : ℕ → ℤ) : List ℤ :=
  (List.range c).map g

/-- Two sign vectors are equal when the functions agree on the lines `0, …, c - 1`. -/
theorem face_eq_face {c : ℕ} {g g' : ℕ → ℤ} (h : ∀ k < c, g k = g' k) : face c g = face c g' :=
  List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

/-- Equal sign vectors have equal signs at each line. -/
theorem apply_eq_of_face_eq {c : ℕ} {g g' : ℕ → ℤ} (h : face c g = face c g') {k : ℕ}
    (hk : k < c) : g k = g' k := by
  have := congrArg (fun l => l[k]?) h
  simpa [face, hk] using this

/-- The product of sign vectors, as functions. -/
theorem mul_face (c : ℕ) (g h : ℕ → ℤ) :
    mul (face c g) (face c h) = face c fun k => if g k = 0 then h k else g k := by
  rw [mul, face, face, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self, face]

/-- The faces are the origin, the rays, and the sectors. -/
theorem mem_faces {c : ℕ} {A : List ℤ} :
    A ∈ faces c ↔ A = face c (fun _ => 0) ∨ (∃ j < 2 * c, A = face c (raySign c j)) ∨
      ∃ j < 2 * c, A = face c (sectorSign c j) := by
  have h0 : List.replicate c (0 : ℤ) = face c fun _ => 0 := by simp [face, List.map_const']
  simp only [faces, h0, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, face]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  · rintro (h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)

/-! ### The signs of the rays and sectors -/

/-- For `j < 2c` and `k < c`, the residue `(j - k) mod 2c` is `j - k` or `j + 2c - k`. -/
theorem angleDiff_eq {c j k : ℕ} (hj : j < 2 * c) (hk : k < c) :
    angleDiff c j k = if k ≤ j then j - k else j + 2 * c - k := by
  unfold angleDiff
  split_ifs with h
  · rw [show j + 2 * c - k = (j - k) + 2 * c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The line `L_{j mod c}` that contains the ray `R_j`. -/
def rayLine (c j : ℕ) : ℕ :=
  if j < c then j else j - c

/-- The ray before `R_j` counterclockwise, `R_{j-1}`, with `R_{-1} := R_{2c-1}`. -/
def prev (c j : ℕ) : ℕ :=
  if j = 0 then 2 * c - 1 else j - 1

/-- The line of the ray `R_j` is `j` for `j < c` and `j - c` otherwise. -/
theorem rayLine_cases (c j : ℕ) : j < c ∧ rayLine c j = j ∨ c ≤ j ∧ rayLine c j = j - c := by
  unfold rayLine
  by_cases h : j < c
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨by omega, ite_eq_right h⟩

/-- The ray before `R_0` is `R_{2c-1}`, and the ray before `R_j` is `R_{j-1}` for `j ≥ 1`. -/
theorem prev_cases (c j : ℕ) : j = 0 ∧ prev c j = 2 * c - 1 ∨ j ≠ 0 ∧ prev c j = j - 1 := by
  unfold prev
  by_cases h : j = 0
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨h, ite_eq_right h⟩

/-- The residue `(j - k) mod 2c` is `j - k` for `k ≤ j` and `j + 2c - k` otherwise. -/
theorem angleDiff_cases {c j k : ℕ} (hj : j < 2 * c) (hk : k < c) :
    k ≤ j ∧ angleDiff c j k = j - k ∨ j < k ∧ angleDiff c j k = j + 2 * c - k := by
  rw [angleDiff_eq hj hk]
  by_cases h : k ≤ j
  · exact Or.inl ⟨h, ite_eq_left h⟩
  · exact Or.inr ⟨by omega, ite_eq_right h⟩

/-- The sign of a ray in terms of the residue `m := (j - k) mod 2c`. -/
theorem raySign_of {c j k m : ℕ} (hm : angleDiff c j k = m) :
    raySign c j k = if m = 0 ∨ m = c then 0 else if m < c then 1 else -1 := by
  rw [raySign, hm]

/-- The sign of a sector in terms of the residue `m := (j - k) mod 2c`. -/
theorem sectorSign_of {c j k m : ℕ} (hm : angleDiff c j k = m) :
    sectorSign c j k = if m < c then 1 else -1 := by
  rw [sectorSign, hm]

/-- The ray `R_j` has sign `0` exactly at its own line. -/
theorem raySign_eq_zero_iff {c j k : ℕ} (hj : j < 2 * c) (hk : k < c) :
    raySign c j k = 0 ↔ k = rayLine c j := by
  have h0 : raySign c j k = 0 ↔ angleDiff c j k = 0 ∨ angleDiff c j k = c := by
    unfold raySign
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  rw [h0]
  rcases angleDiff_cases hj hk with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
    rcases rayLine_cases c j with ⟨h2, hl⟩ | ⟨h2, hl⟩ <;> rw [hm, hl] <;> omega

/-- Every sign of a ray is `-1`, `0`, or `1`. -/
theorem raySign_cases (c j k : ℕ) : raySign c j k = 0 ∨ raySign c j k = 1 ∨ raySign c j k = -1 := by
  unfold raySign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every sign of a sector is `1` or `-1`. -/
theorem sectorSign_cases (c j k : ℕ) : sectorSign c j k = 1 ∨ sectorSign c j k = -1 := by
  unfold sectorSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sector `S_j` agrees with the ray `R_j` off the line of `R_j`. -/
theorem sector_eq_ray {c j k : ℕ} (hj : j < 2 * c) (hk : k < c) (hkj : k ≠ rayLine c j) :
    sectorSign c j k = raySign c j k := by
  rcases angleDiff_cases hj hk with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
    rcases rayLine_cases c j with ⟨h2, hl⟩ | ⟨h2, hl⟩ <;> rw [hl] at hkj <;>
    rw [sectorSign_of hm, raySign_of hm] <;> split_ifs <;> first | rfl | omega

/-- The sector `S_{j-1}` agrees with the ray `R_j` off the line of `R_j`. -/
theorem sector_prev_eq_ray {c j k : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) (hk : k < c)
    (hkj : k ≠ rayLine c j) : sectorSign c (prev c j) k = raySign c j k := by
  have hp : prev c j < 2 * c := by rcases prev_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  rcases angleDiff_cases hj hk with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
    rcases angleDiff_cases hp hk with ⟨h1', hm'⟩ | ⟨h1', hm'⟩ <;>
    rcases rayLine_cases c j with ⟨h2, hl⟩ | ⟨h2, hl⟩ <;>
    rcases prev_cases c j with ⟨h3, hpr⟩ | ⟨h3, hpr⟩ <;> rw [hl] at hkj <;>
    rw [hpr] at h1' hm' ⊢ <;>
    rw [sectorSign_of hm', raySign_of hm] <;> split_ifs <;> first | rfl | omega

/-- On the line of the ray `R_j`, the sectors `S_j` and `S_{j-1}` have opposite signs, so one of
them has any given sign `s = ±1`. -/
theorem sector_ray_zero {c j : ℕ} (hc : 1 ≤ c) (hj : j < 2 * c) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ j' ∈ [j, prev c j], sectorSign c j' (rayLine c j) = s := by
  have hl : rayLine c j < c := by rcases rayLine_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  have hp : prev c j < 2 * c := by rcases prev_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  have h1 : sectorSign c j (rayLine c j) = if j < c then 1 else -1 := by
    rcases angleDiff_cases hj hl with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
      rcases rayLine_cases c j with ⟨h2, hl'⟩ | ⟨h2, hl'⟩ <;> rw [hl'] at h1 hm ⊢ <;>
      rw [sectorSign_of hm] <;> split_ifs <;> first | rfl | omega
  have h2 : sectorSign c (prev c j) (rayLine c j) = if j < c then -1 else 1 := by
    rcases angleDiff_cases hp hl with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
      rcases rayLine_cases c j with ⟨h2, hl'⟩ | ⟨h2, hl'⟩ <;>
      rcases prev_cases c j with ⟨h3, hpr⟩ | ⟨h3, hpr⟩ <;> rw [hl', hpr] at h1 hm ⊢ <;>
      rw [sectorSign_of hm] <;> split_ifs <;> first | rfl | omega
  rcases hs with rfl | rfl <;> by_cases hjc : j < c
  · exact ⟨j, by simp, by rw [h1, ite_eq_left hjc]⟩
  · exact ⟨prev c j, by simp, by rw [h2, ite_eq_right hjc]⟩
  · exact ⟨prev c j, by simp, by rw [h2, ite_eq_left hjc]⟩
  · exact ⟨j, by simp, by rw [h1, ite_eq_right hjc]⟩

/-! ### The faces are distinct -/

/-- Distinct rays have distinct sign vectors. -/
theorem ray_injective {c j j' : ℕ} (hc : 2 ≤ c) (hj : j < 2 * c) (hj' : j' < 2 * c)
    (h : ∀ k < c, raySign c j k = raySign c j' k) : j = j' := by
  by_contra hne
  have key : ∀ a b, a < 2 * c → b < 2 * c → a < b → ∃ k < c, raySign c a k ≠ raySign c b k := by
    intro a b ha hb hab
    have hla : rayLine c a < c := by rcases rayLine_cases c a with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
    by_cases hl : rayLine c a = rayLine c b
    · -- `b = a + c`, the opposite ray
      have hba : b = a + c ∧ a < c := by
        rcases rayLine_cases c a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases rayLine_cases c b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
      have hk : (if a + 1 < c then a + 1 else 0) < c := by split_ifs <;> omega
      refine ⟨_, hk, ?_⟩
      rcases angleDiff_cases ha hk with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
        rcases angleDiff_cases hb hk with ⟨h1', hm'⟩ | ⟨h1', hm'⟩ <;>
        rw [raySign_of hm, raySign_of hm'] <;> split_ifs at h1 h1' hm hm' ⊢ <;> omega
    · refine ⟨rayLine c a, hla, fun h' => hl ?_⟩
      have h0 := (raySign_eq_zero_iff ha hla).2 rfl
      rw [h'] at h0
      exact (raySign_eq_zero_iff hb hla).1 h0
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, hk, hk'⟩ := key j j' hj hj' hlt
    exact hk' (h k hk)
  · obtain ⟨k, hk, hk'⟩ := key j' j hj' hj hlt
    exact hk' (h k hk).symm

/-- Distinct sectors have distinct sign vectors. -/
theorem sector_injective {c j j' : ℕ} (hc : 2 ≤ c) (hj : j < 2 * c) (hj' : j' < 2 * c)
    (h : ∀ k < c, sectorSign c j k = sectorSign c j' k) : j = j' := by
  by_contra hne
  have key : ∀ a b, a < 2 * c → b < 2 * c → a < b →
      ∃ k < c, sectorSign c a k ≠ sectorSign c b k := by
    intro a b ha hb hab
    have hk : ∃ k < c, (k ≤ a ∧ a < k + c) ≠ (k ≤ b ∧ b < k + c) := by
      by_cases hac : a < c
      · by_cases ha1 : a + 1 < c
        · by_cases hbac : b ≤ a + c
          · exact ⟨a + 1, ha1, by simp; omega⟩
          · exact ⟨a, hac, by simp; omega⟩
        · exact ⟨0, by omega, by simp; omega⟩
      · exact ⟨b - c, by omega, by simp; omega⟩
    obtain ⟨k, hkc, hk⟩ := hk
    refine ⟨k, hkc, fun h' => hk ?_⟩
    rcases angleDiff_cases ha hkc with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
      rcases angleDiff_cases hb hkc with ⟨h1', hm'⟩ | ⟨h1', hm'⟩ <;>
      rw [sectorSign_of hm, sectorSign_of hm'] at h' <;> split_ifs at h' <;>
      (apply propext; omega)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, hk, hk'⟩ := key j j' hj hj' hlt
    exact hk' (h k hk)
  · obtain ⟨k, hk, hk'⟩ := key j' j hj' hj hlt
    exact hk' (h k hk).symm

/-- The faces are listed without repetitions. -/
theorem nodup_faces {c : ℕ} (hc : 2 ≤ c) : (faces c).Nodup := by
  have hline : ∀ j < 2 * c, rayLine c j < c := fun j hj => by
    rcases rayLine_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  rw [faces, List.nodup_cons, List.nodup_append]
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · have h0' : face c (fun _ => 0) ∈ faces c := by
      rw [mem_faces]; exact Or.inl rfl
    rw [List.mem_append, List.mem_map, List.mem_map] at h0
    rcases h0 with ⟨j, hj, hjeq⟩ | ⟨j, hj, hjeq⟩
    · rw [List.mem_range] at hj
      have hk : (if rayLine c j = 0 then 1 else 0) < c := by split_ifs <;> omega
      have := apply_eq_of_face_eq (g := raySign c j) (g' := fun _ => 0)
        (by rw [face, hjeq]; simp [face, List.map_const']) hk
      rw [raySign_eq_zero_iff hj hk] at this
      split_ifs at this with h <;> omega
    · rw [List.mem_range] at hj
      have := apply_eq_of_face_eq (g := sectorSign c j) (g' := fun _ => 0)
        (by rw [face, hjeq]; simp [face, List.map_const']) (show 0 < c by omega)
      rcases sectorSign_cases c j 0 with h | h <;> rw [h] at this <;> simp at this
  · refine List.Nodup.map_on (fun j hj j' hj' hjj' => ray_injective hc (List.mem_range.1 hj)
      (List.mem_range.1 hj') fun k hk => apply_eq_of_face_eq hjj' hk) List.nodup_range
  · refine List.Nodup.map_on (fun j hj j' hj' hjj' => sector_injective hc (List.mem_range.1 hj)
      (List.mem_range.1 hj') fun k hk => apply_eq_of_face_eq hjj' hk) List.nodup_range
  · intro A hA B hB hAB
    rw [List.mem_map] at hA hB
    obtain ⟨j, hj, rfl⟩ := hA
    obtain ⟨j', -, rfl⟩ := hB
    rw [List.mem_range] at hj
    have := apply_eq_of_face_eq (g := raySign c j) (g' := sectorSign c j') hAB (hline j hj)
    rw [(raySign_eq_zero_iff hj (hline j hj)).2 rfl] at this
    rcases sectorSign_cases c j' (rayLine c j) with h | h <;> rw [h] at this <;> simp at this

/-! ### The product of two faces is a face -/

/-- The product of two faces is a face. -/
theorem mul_mem_faces {c : ℕ} (hc : 2 ≤ c) {A B : List ℤ} (hA : A ∈ faces c) (hB : B ∈ faces c) :
    mul A B ∈ faces c := by
  have hline : ∀ j < 2 * c, rayLine c j < c := fun j hj => by
    rcases rayLine_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  -- the second factor is a sign vector with signs `-1`, `0`, `1`
  obtain ⟨h, rfl, hh⟩ : ∃ h : ℕ → ℤ, B = face c h ∧ ∀ k, h k = 0 ∨ h k = 1 ∨ h k = -1 := by
    rcases mem_faces.1 hB with rfl | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · exact ⟨_, rfl, fun _ => Or.inl rfl⟩
    · exact ⟨_, rfl, raySign_cases c j⟩
    · exact ⟨_, rfl, fun k => Or.inr (sectorSign_cases c j k)⟩
  rcases mem_faces.1 hA with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [mul_face, face_eq_face (g' := h) fun k _ => by simp]
    exact hB
  · rw [mul_face]
    rcases hh (rayLine c j) with h0 | h0
    · rw [face_eq_face (g' := raySign c j) fun k hk => ?_]
      · exact mem_faces.2 (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      · split_ifs with hz
        · rw [hz, (raySign_eq_zero_iff hj hk).1 hz]
          exact h0
        · rfl
    · obtain ⟨j', hj', hs⟩ := sector_ray_zero (by omega) hj h0
      have hj'2 : j' < 2 * c := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl
        · exact hj
        · rcases prev_cases c j with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
      rw [face_eq_face (g' := sectorSign c j') fun k hk => ?_]
      · exact mem_faces.2 (Or.inr (Or.inr ⟨j', hj'2, rfl⟩))
      · split_ifs with hz
        · rw [(raySign_eq_zero_iff hj hk).1 hz, hs]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
          have hkj : k ≠ rayLine c j := fun h' => hz ((raySign_eq_zero_iff hj hk).2 h')
          rcases hj' with rfl | rfl
          · exact (sector_eq_ray hj hk hkj).symm
          · exact (sector_prev_eq_ray (by omega) hj hk hkj).symm
  · rw [mul_face, face_eq_face (g' := sectorSign c j) fun k _ => by
      rcases sectorSign_cases c j k with h1 | h1 <;> simp [h1]]
    exact hA

/-! ### The properties -/

/-- `F[𝓕_c]` is associative: the product of sign vectors is associative and keeps the faces. -/
theorem isAssociative (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    IsAssociative (FaceSemigroupAlgebrasLineArrangements c hc F) :=
  listMonoidTensor_isAssociative (nodup_faces hc) (fun _ hA _ hB => mul_mem_faces hc hA hB)
    fun A _ B _ C _ => mul_assoc A B C

/-- Every face has `c` signs. -/
theorem length_of_mem_faces {c : ℕ} {A : List ℤ} (hA : A ∈ faces c) : A.length = c := by
  rcases mem_faces.1 hA with rfl | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [face]

/-- `F[𝓕_c]` is unital, with the origin, whose signs are all `0`, as the index of its identity. -/
theorem isUnital (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    Properties.IsUnital (FaceSemigroupAlgebrasLineArrangements c hc F) :=
  listMonoidTensor_isUnital (nodup_faces hc) (e := List.replicate c 0) (by simp [faces])
    (fun A hA => by rw [← length_of_mem_faces hA]; exact zero_mul A)
    (fun A hA => by rw [← length_of_mem_faces hA]; exact mul_zero A)

/-- `F[𝓕_c]` is not commutative: the opposite rays `R_0` and `R_c` on the line `L_1` satisfy
`R_0 R_c = R_0` and `R_c R_0 = R_c`. -/
theorem not_isCommutative (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    ¬IsCommutative (FaceSemigroupAlgebrasLineArrangements c hc F) := by
  have h0 : (0 : ℕ) < 2 * c := by omega
  have hcc : c < 2 * c := by omega
  have hR0 : face c (raySign c 0) ∈ faces c := mem_faces.2 (Or.inr (Or.inl ⟨0, h0, rfl⟩))
  have hRc : face c (raySign c c) ∈ faces c := mem_faces.2 (Or.inr (Or.inl ⟨c, hcc, rfl⟩))
  have hline0 : rayLine c 0 = 0 := by rcases rayLine_cases c 0 with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  have hlinec : rayLine c c = 0 := by rcases rayLine_cases c c with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> omega
  have hmul : ∀ j j', j < 2 * c → j' < 2 * c → rayLine c j = 0 → rayLine c j' = 0 →
      mul (face c (raySign c j)) (face c (raySign c j')) = face c (raySign c j) := by
    intro j j' hj hj' hl hl'
    rw [mul_face]
    refine face_eq_face fun k hk => ?_
    split_ifs with hz
    · have hk0 := (raySign_eq_zero_iff hj hk).1 hz
      rw [hz, raySign_eq_zero_iff hj' hk, hl', hk0, hl]
    · rfl
  refine listMonoidTensor_not_isCommutative (nodup_faces hc) hR0 hRc ?_ ?_ ?_
  · rw [hmul 0 c h0 hcc hline0 hlinec]; exact hR0
  · rw [hmul c 0 hcc h0 hlinec hline0]; exact hRc
  · rw [hmul 0 c h0 hcc hline0 hlinec, hmul c 0 hcc h0 hlinec hline0]
    intro h'
    have := ray_injective hc h0 hcc fun k hk => apply_eq_of_face_eq h' hk
    omega

end FaceSemigroupAlgebrasLineArrangements

end Catalogue
