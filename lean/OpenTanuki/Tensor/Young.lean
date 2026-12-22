import OpenTanuki.Tensor.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Young symmetrizers in coordinates on tensor powers. Inserting a vector in an
added box and applying the two symmetrizers gives a linear family of maps between
their images. The family is equivariant under a common change of basis. -/

namespace OpenTanuki

open Equiv Finset Matrix Module

namespace Young

variable {d : Type} [Fintype d] [DecidableEq d]
variable {R : Type*} [CommRing R] {m : ℕ}

/-- The tensor-power action of a matrix on the basis of coordinate tuples. -/
def tensorPower (d : Type) (G : Matrix (Fin m) (Fin m) R) [Fintype d] :
    Matrix (d → Fin m) (d → Fin m) R :=
  fun u v => ∏ t, G (u t) (v t)

theorem tensorPower_mul (G H : Matrix (Fin m) (Fin m) R) :
    tensorPower d (G * H) = tensorPower d G * tensorPower d H := by
  funext u v
  simp only [tensorPower, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq d] in
theorem tensorPower_one : tensorPower d (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  funext u v
  rw [tensorPower, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

/-- The permutation of tensor positions induced by a permutation of the boxes. -/
def permute (σ : Equiv.Perm d) : Matrix (d → Fin m) (d → Fin m) R :=
  fun u v => if v = u ∘ σ then 1 else 0

private theorem tensorPower_mul_permute (G : Matrix (Fin m) (Fin m) R) (σ : Equiv.Perm d) :
    tensorPower d G * permute σ = permute σ * tensorPower d G := by
  funext u v
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_eq_single (v ∘ σ.symm), Fintype.sum_eq_single (u ∘ σ)]
  · have he : v = (v ∘ σ.symm) ∘ σ := by ext i; simp
    simp only [permute, ite_eq_left he, mul_one, ite_true, one_mul]
    simpa only [tensorPower, Function.comp_apply, Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun t => G (u t) (v (σ.symm t)))).symm
  · intro w hw
    simp [permute, hw]
  · intro w hw
    have hn : v ≠ w ∘ σ := by
      intro he
      apply hw
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (congrFun he (σ.symm i)).symm
    simp [permute, hn]

/-- The permutations that preserve all labels of a finite set of boxes. -/
def stabilizer (label : d → ℕ) : Finset (Equiv.Perm d) :=
  Finset.univ.filter fun σ => ∀ t, label (σ t) = label t

/-- The sum of tensor-position permutations preserving each row. -/
def rowSym (R : Type*) [CommRing R] (row : d → ℕ) : Matrix (d → Fin m) (d → Fin m) R :=
  ∑ σ ∈ stabilizer row, permute σ

/-- The signed sum of tensor-position permutations preserving each column. -/
def colAlt (R : Type*) [CommRing R] (column : d → ℕ) : Matrix (d → Fin m) (d → Fin m) R :=
  ∑ σ ∈ stabilizer column, ((↑σ.sign : ℤ) : R) • permute σ

private theorem tensorPower_mul_rowSym (G : Matrix (Fin m) (Fin m) R) (row : d → ℕ) :
    tensorPower d G * rowSym R row = rowSym R row * tensorPower d G := by
  simp only [rowSym, Matrix.mul_sum, Matrix.sum_mul, tensorPower_mul_permute]

private theorem tensorPower_mul_colAlt (G : Matrix (Fin m) (Fin m) R) (column : d → ℕ) :
    tensorPower d G * colAlt R column = colAlt R column * tensorPower d G := by
  simp only [colAlt, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    tensorPower_mul_permute]

variable {S : Type*} [CommRing S]

private theorem rowSym_map (f : R →+* S) (row : d → ℕ) :
    (rowSym R row : Matrix (d → Fin m) _ R).map f = rowSym S row := by
  funext u v
  simp [rowSym, permute, Matrix.sum_apply]

private theorem colAlt_map (f : R →+* S) (column : d → ℕ) :
    (colAlt R column : Matrix (d → Fin m) _ R).map f = colAlt S column := by
  funext u v
  simp [colAlt, permute, Matrix.sum_apply, map_sum, apply_ite f]

/-- Insertion of a coordinate vector at the new position of a tensor power. -/
def insertMatrix (a : Vec m R) : Matrix (Option d → Fin m) (d → Fin m) R :=
  fun u v => if u ∘ some = v then a (u none) else 0

omit [DecidableEq d] in
private theorem insertMatrix_map (f : R →+* S) (a : Vec m R) :
    (insertMatrix (d := d) a).map f = insertMatrix (f ∘ a) := by
  funext u v
  simp [insertMatrix, apply_ite f]

omit [DecidableEq d] in
private theorem insertMatrix_eq_sum (a : Vec m R) :
    insertMatrix (d := d) a = ∑ i, a i • insertMatrix (Pi.single i 1) := by
  funext u v
  by_cases hv : u ∘ some = v
  · simp [insertMatrix, Matrix.sum_apply, hv, Pi.single_apply, mul_ite]
  · simp [insertMatrix, Matrix.sum_apply, hv]

private def splitTuple : (Option d → Fin m) ≃ Fin m × (d → Fin m) where
  toFun u := (u none, u ∘ some)
  invFun z := Option.elim' z.1 z.2
  left_inv u := by funext t; cases t <;> rfl
  right_inv z := rfl

private theorem tensorPower_mul_insertMatrix (G : Matrix (Fin m) (Fin m) R) (a : Vec m R) :
    tensorPower (Option d) G * insertMatrix a = insertMatrix (G.mulVec a) * tensorPower d G := by
  funext u v
  simp only [Matrix.mul_apply]
  rw [← (splitTuple (d := d) (m := m)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, tensorPower, insertMatrix, Fintype.prod_option]
  have h (i : Fin m) : ∑ w : d → Fin m,
      (G (u none) i * ∏ t, G (u (some t)) (w t)) *
        (if w = v then a i else 0) =
      (G (u none) i * a i) * ∏ t, G (u (some t)) (v t) := by
    rw [Fintype.sum_eq_single v]
    · simp [mul_right_comm]
    · intro w hw
      simp [hw]
  change (∑ i : Fin m, ∑ w : d → Fin m,
    (G (u none) i * ∏ t, G (u (some t)) (w t)) * (if w = v then a i else 0)) =
    ∑ w : d → Fin m, (if u ∘ some = w then (G.mulVec a) (u none) else 0) * ∏ t, G (w t) (v t)
  simp only [h, ← Finset.sum_mul]
  rw [Fintype.sum_eq_single (u ∘ some)]
  · simp [Matrix.mulVec, dotProduct]
  · intro w hw
    simp [Ne.symm hw]

/-- A Young diagram with one new box, keeping the old boxes in their original positions. -/
structure Extension (shape larger : YoungDiagram) where
  /-- The new box. -/
  box : ℕ × ℕ
  /-- The box is absent from the smaller diagram. -/
  not_mem : box ∉ shape.cells
  /-- The larger diagram consists of the old boxes and the added box. -/
  cells_eq : larger.cells = insert box shape.cells

namespace Extension

variable {shape larger : YoungDiagram}

/-- Label the larger diagram's boxes by the old boxes and the added position. -/
def cell (e : Extension shape larger) : Option ↥shape.cells → ℕ × ℕ :=
  Option.elim' e.box Subtype.val

/-- The symmetrizer defining the domain Schur module. -/
def source (R : Type*) [CommRing R] (shape : YoungDiagram) :
    Matrix (↥shape.cells → Fin m) (↥shape.cells → Fin m) R :=
  colAlt R (fun t : ↥shape.cells => t.val.2) * rowSym R (fun t : ↥shape.cells => t.val.1)

/-- The symmetrizer defining the codomain Schur module. -/
def target (R : Type*) [CommRing R] (e : Extension shape larger) :
    Matrix (Option ↥shape.cells → Fin m) (Option ↥shape.cells → Fin m) R :=
  rowSym R (fun t => (e.cell t).1) * colAlt R (fun t => (e.cell t).2)

/-- The one-box Young map in ambient coordinates, factoring through the two Schur modules. -/
def matrix (e : Extension shape larger) (a : Vec m R) :
    Matrix (Option ↥shape.cells → Fin m) (↥shape.cells → Fin m) R :=
  e.target R * insertMatrix a * source R shape

/-- The Young map commutes with applying a ring homomorphism to its entries. -/
theorem matrix_map (e : Extension shape larger) (f : R →+* S) (a : Vec m R) :
    (e.matrix a).map f = e.matrix (f ∘ a) := by
  simp only [matrix, target, source, Matrix.map_mul, rowSym_map, colAlt_map, insertMatrix_map]

/-- A vector acts by the linear combination of the Young maps of its basis vectors. -/
theorem matrix_eq_sum (e : Extension shape larger) (a : Vec m R) :
    e.matrix a = ∑ i, a i • e.matrix (Pi.single i 1) := by
  unfold matrix
  rw [insertMatrix_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- A change of basis on the vector acts by tensor powers on the Young map. -/
theorem matrix_mul_tensorPower (e : Extension shape larger) (G : Matrix (Fin m) (Fin m) R) (a : Vec m R) :
    e.matrix (G.mulVec a) * tensorPower ↥shape.cells G =
      tensorPower (Option ↥shape.cells) G * e.matrix a := by
  let C := source (m := m) R shape
  let B := e.target (m := m) R
  let A₀ := insertMatrix (d := ↥shape.cells) a
  let A₁ := insertMatrix (d := ↥shape.cells) (G.mulVec a)
  have hS : tensorPower ↥shape.cells G * C = C * tensorPower ↥shape.cells G := by
    unfold C source
    rw [← Matrix.mul_assoc, tensorPower_mul_colAlt, Matrix.mul_assoc, tensorPower_mul_rowSym, ← Matrix.mul_assoc]
  have hT : tensorPower (Option ↥shape.cells) G * B = B * tensorPower (Option ↥shape.cells) G := by
    unfold B target
    rw [← Matrix.mul_assoc, tensorPower_mul_rowSym, Matrix.mul_assoc, tensorPower_mul_colAlt, ← Matrix.mul_assoc]
  have hA : tensorPower (Option ↥shape.cells) G * A₀ = A₁ * tensorPower ↥shape.cells G :=
    tensorPower_mul_insertMatrix G a
  change B * A₁ * C * tensorPower ↥shape.cells G =
    tensorPower (Option ↥shape.cells) G * (B * A₀ * C)
  calc
    B * A₁ * C * tensorPower ↥shape.cells G =
        (B * A₁) * (C * tensorPower ↥shape.cells G) := by
      rw [Matrix.mul_assoc]
    _ = B * (A₁ * tensorPower ↥shape.cells G) * C := by
      rw [← hS]
      simp only [Matrix.mul_assoc]
    _ = tensorPower (Option ↥shape.cells) G * (B * A₀ * C) := by
      rw [← hA, ← Matrix.mul_assoc B, ← hT]
      simp only [Matrix.mul_assoc]

private theorem cell_injective (e : Extension shape larger) : Function.Injective e.cell := by
  rintro (_ | i) (_ | j) h
  · rfl
  · change e.box = j.val at h
    exact (e.not_mem (h ▸ j.prop)).elim
  · change i.val = e.box at h
    exact (e.not_mem (h ▸ i.prop)).elim
  · exact congrArg some (Subtype.ext h)

/-- The finite indexing by old boxes and the new box is equivalent to the larger diagram. -/
def cellEquiv (e : Extension shape larger) : Option ↥shape.cells ≃ ↥larger.cells where
  toFun t := ⟨e.cell t, by cases t with
    | none => rw [e.cells_eq]; exact Finset.mem_insert_self _ _
    | some i => rw [e.cells_eq]; exact Finset.mem_insert_of_mem i.prop⟩
  invFun t :=
    if h : t.val = e.box then none else
      some ⟨t.val, (Finset.mem_insert.mp (e.cells_eq ▸ t.prop)).resolve_left h⟩
  left_inv t := by
    cases t with
    | none => simp [cell]
    | some i =>
      have hi : i.val ≠ e.box := fun h => e.not_mem (h ▸ i.prop)
      simp [cell, hi]
  right_inv t := by
    apply Subtype.ext
    by_cases h : t.val = e.box <;> simp [cell, h]

private theorem permute_mul (σ τ : Equiv.Perm d) :
    (permute σ : Matrix (d → Fin m) _ R) * permute τ = permute (σ * τ) := by
  funext u v
  rw [Matrix.mul_apply, Fintype.sum_eq_single (u ∘ σ)]
  · change (if u ∘ σ = u ∘ σ then (1 : R) else 0) * (if v = (u ∘ σ) ∘ τ then 1 else 0) =
      if v = u ∘ (σ * τ) then 1 else 0
    rw [ite_eq_left rfl, one_mul]
    by_cases h : v = (u ∘ σ) ∘ τ
    · rw [ite_eq_left h, ite_eq_left (show v = u ∘ (σ * τ) from h)]
    · rw [ite_eq_right h, ite_eq_right (show v ≠ u ∘ (σ * τ) from h)]
  · intro w hw
    simp [permute, hw]

private theorem mem_stabilizer_iff (label : d → ℕ) (σ : Equiv.Perm d) :
    σ ∈ stabilizer label ↔ ∀ t, label (σ t) = label t := by
  simp [stabilizer]

private theorem sign_sq (σ : Equiv.Perm d) : (((↑σ.sign : ℤ) : R) * ((↑σ.sign : ℤ) : R)) = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

private theorem colAlt_mul_permute (label : d → ℕ) (τ : Equiv.Perm d) (hτ : τ ∈ stabilizer label) :
    (colAlt R label : Matrix (d → Fin m) _ R) * permute τ = ((↑τ.sign : ℤ) : R) • colAlt R label := by
  have hτ' := (mem_stabilizer_iff _ _).mp hτ
  have hstab (σ : Equiv.Perm d) :
      (∀ t, label ((σ * τ) t) = label t) ↔ (∀ t, label (σ t) = label t) := by
    constructor
    · intro h t
      simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
        ← hτ' (τ.symm t)] using h (τ.symm t)
    · intro h t
      exact (h (τ t)).trans (hτ' t)
  let f (σ : Equiv.Perm d) : Matrix (d → Fin m) (d → Fin m) R :=
    if ∀ t, label (σ t) = label t then ((↑τ.sign : ℤ) : R) • (((↑σ.sign : ℤ) : R) • permute σ)
    else 0
  calc
    _ = ∑ σ, f (σ * τ) := by
      simp only [colAlt, Matrix.sum_mul, stabilizer, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : ∀ t, label (σ t) = label t
      · dsimp only [f]
        rw [ite_eq_left hσ, ite_eq_left ((hstab σ).mpr hσ), Matrix.smul_mul, permute_mul, smul_smul,
          Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_left_comm, sign_sq, mul_one]
      · dsimp only [f]
        rw [ite_eq_right hσ, ite_eq_right (fun he => hσ ((hstab σ).mp he)), Matrix.zero_mul]
    _ = ∑ σ, f σ := Equiv.sum_comp (Equiv.mulRight τ) _
    _ = _ := by simp only [f, colAlt, Finset.smul_sum, stabilizer, Finset.sum_filter, smul_ite, smul_zero]

private theorem insertMatrix_mul_permute (a : Vec m R) (σ : Equiv.Perm d) :
    insertMatrix a * permute σ = permute σ.optionCongr * insertMatrix a := by
  funext u v
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (u ∘ some),
    Fintype.sum_eq_single (u ∘ σ.optionCongr)]
  · have h₁ : (u ∘ σ.optionCongr) ∘ some = (u ∘ some) ∘ σ := rfl
    by_cases h : v = (u ∘ some) ∘ σ <;> simp [insertMatrix, permute, h, h₁, eq_comm]
  · intro w hw
    simp [permute, hw]
  · intro w hw
    simp [insertMatrix, Ne.symm hw]

private theorem rowSym_mulVec_single (row : d → ℕ) (v : d → Fin m)
    (h : ∀ σ ∈ stabilizer row, v ∘ σ = v) :
    (rowSym R row).mulVec (Pi.single v (1 : R) : (d → Fin m) → R) =
      (stabilizer row).card • (Pi.single v (1 : R) : (d → Fin m) → R) := by
  funext u
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  let δ := (Pi.single v (1 : R) : (d → Fin m) → R) u
  change (rowSym R row) u v = (stabilizer row).card • δ
  rw [rowSym, Matrix.sum_apply]
  have he (σ : Equiv.Perm d) (hσ : σ ∈ stabilizer row) : v = u ∘ σ ↔ u = v := by
    constructor
    · intro hu
      have hh : u ∘ σ = v ∘ σ := hu.symm.trans (h σ hσ).symm
      exact σ.surjective.injective_comp_right hh
    · rintro rfl
      exact (h σ hσ).symm
  calc
    _ = ∑ _σ ∈ stabilizer row, δ := by
      apply Finset.sum_congr rfl
      intro σ hσ
      simp [permute, he σ hσ, Pi.single_apply, δ]
    _ = _ := Finset.sum_const δ

private theorem target_mul_insert_colAlt (e : Extension shape larger) (a : Vec m R) :
    e.target (m := m) R * insertMatrix (d := ↥shape.cells) a * colAlt R (fun t : ↥shape.cells => t.val.2) =
      (stabilizer (fun t : ↥shape.cells => t.val.2)).card •
        (e.target (m := m) R * insertMatrix (d := ↥shape.cells) a) := by
  let column (t : ↥shape.cells) := t.val.2
  let column' (t : Option ↥shape.cells) := (e.cell t).2
  let B := e.target (m := m) R
  let A := insertMatrix (d := ↥shape.cells) a
  change (B * A) * (∑ σ ∈ stabilizer column, ((↑σ.sign : ℤ) : R) • permute σ) =
    (stabilizer column).card • (B * A)
  rw [Matrix.mul_sum]
  calc
    _ = ∑ _σ ∈ stabilizer column, B * A := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' : σ.optionCongr ∈ stabilizer column' := by
        apply (mem_stabilizer_iff _ _).mpr
        rintro (_ | t)
        · rfl
        · exact (mem_stabilizer_iff _ _).mp hσ t
      have hB : B * permute σ.optionCongr = ((↑σ.sign : ℤ) : R) • B := by
        unfold B target
        rw [Matrix.mul_assoc, colAlt_mul_permute _ _ hσ', Equiv.optionCongr_sign, Matrix.mul_smul]
      have hA : A * permute σ = permute σ.optionCongr * A := insertMatrix_mul_permute a σ
      rw [Matrix.mul_smul, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.smul_mul,
        smul_smul, sign_sq, one_smul]
    _ = _ := Finset.sum_const _

private theorem target_row_entry (e : Extension shape larger) (h : ∀ t, (e.cell t).1 < m) :
    let u (t : Option ↥shape.cells) : Fin m := ⟨(e.cell t).1, h t⟩
    e.target R u u = ((stabilizer (fun t => (e.cell t).1)).card : R) := by
  intro u
  let row (t : Option ↥shape.cells) := (e.cell t).1
  let column (t : Option ↥shape.cells) := (e.cell t).2
  change ((rowSym (m := m) R row) * (colAlt (m := m) R column)) u u = _
  rw [rowSym, colAlt, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, permute_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ _σ ∈ stabilizer row, (1 : R) := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' := (mem_stabilizer_iff _ _).mp hσ
      have he (τ : Equiv.Perm (Option ↥shape.cells)) (hτ : τ ∈ stabilizer column) :
          u = u ∘ (σ * τ) ↔ τ = 1 := by
        constructor
        · intro hu
          apply Equiv.ext
          intro t
          change τ t = t
          apply e.cell_injective
          apply Prod.ext
          · exact (hσ' (τ t)).symm.trans (congrArg Fin.val (congrFun hu t)).symm
          · exact (mem_stabilizer_iff _ _).mp hτ t
        · rintro rfl
          funext t
          exact Fin.ext (hσ' t).symm
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Option ↥shape.cells))]
      · have h₁ : (1 : Equiv.Perm (Option ↥shape.cells)) ∈ stabilizer column :=
          (mem_stabilizer_iff _ _).mpr fun _ => rfl
        rw [permute, ite_eq_left ((he _ h₁).mpr rfl)]
        simp
      · intro τ hτ hne
        rw [permute, ite_eq_right (fun hh => hne ((he τ hτ).mp hh)), mul_zero]
      · intro hn
        exact (hn ((mem_stabilizer_iff _ _).mpr fun _ => rfl)).elim
    _ = _ := by simp [row]

/-- If the larger diagram has at most `m` rows, its one-box Young map is nonzero in characteristic zero. -/
theorem matrix_nonzero {F : Type*} [Field F] [CharZero F] (e : Extension shape larger)
    (h : ∀ t, (e.cell t).1 < m) :
    ∃ a : Vec m F, e.matrix a ≠ 0 := by
  let u (t : Option ↥shape.cells) : Fin m := ⟨(e.cell t).1, h t⟩
  let v := u ∘ some
  let a : Vec m F := Pi.single (u none) 1
  let r := (stabilizer (fun t : ↥shape.cells => t.val.1)).card
  let c := (stabilizer (fun t : ↥shape.cells => t.val.2)).card
  let r' := (stabilizer (fun t => (e.cell t).1)).card
  let w : (↥shape.cells → Fin m) → F := Pi.single v 1
  let w' : (Option ↥shape.cells → Fin m) → F := Pi.single u 1
  have hr : (rowSym F (fun t : ↥shape.cells => t.val.1)).mulVec w = r • w :=
    rowSym_mulVec_single _ v fun σ hσ => funext fun t => Fin.ext ((mem_stabilizer_iff _ _).mp hσ t)
  have hI : (insertMatrix a).mulVec w = w' := by
    funext z
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    simp only [insertMatrix, a, v, w', Pi.single_apply]
    by_cases hz : z = u
    · subst z; simp
    · have he : ¬(z ∘ some = u ∘ some ∧ z none = u none) := by
        rintro ⟨hs, hn⟩
        apply hz
        funext t
        cases t
        · exact hn
        · exact congrFun hs _
      simp [← ite_and, he, hz]
  have hdiag : e.target F u u = (r' : F) := e.target_row_entry h
  have hentry : e.matrix a u v = (c : F) * (r : F) * (r' : F) := by
    have H : (e.matrix a).mulVec w = c • (e.target (m := m) F * insertMatrix (d := ↥shape.cells) a *
      rowSym F (fun t : ↥shape.cells => t.val.1)).mulVec w := by
      unfold matrix source
      rw [← Matrix.mul_assoc, e.target_mul_insert_colAlt, Matrix.smul_mul, Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_smul, hI,
      Matrix.mulVec_smul, Matrix.mulVec_single_one] at H
    simp only [w', Matrix.mulVec_single_one] at H
    have hv := congrFun H u
    change e.matrix a u v = c • (r • e.target F u u) at hv
    rw [hv, hdiag, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  have hcard {ι : Type} [Fintype ι] [DecidableEq ι] (label : ι → ℕ) : 0 < (stabilizer label).card :=
    Finset.card_pos.mpr ⟨1, (mem_stabilizer_iff _ _).mpr fun _ => rfl⟩
  have hne : (c : F) * (r : F) * (r' : F) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (hcard _).ne') (Nat.cast_ne_zero.mpr (hcard _).ne'))
      (Nat.cast_ne_zero.mpr (hcard _).ne')
  refine ⟨a, fun hzero => hne ?_⟩
  rw [← hentry, hzero, Matrix.zero_apply]

end Extension
end Young
end OpenTanuki
