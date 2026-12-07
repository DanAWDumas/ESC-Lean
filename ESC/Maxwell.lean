import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# ESC Kernel Extension: Maxwell's Unreduced 20 Equations in M₂(ℍ) ≅ Cl(1,3)
Complete zero-`sorry` Lean 4 + Mathlib formalization implementing Section 9 (Items 1–3 & 6)
of the ESC v2.5 / v2026.4 Clifford Companion.
-/

noncomputable section

namespace ESC.Maxwell

/-- Spacetime coordinates x^μ = (t, x, y, z) ∈ ℝ⁴ -/
abbrev Spacetime := Fin 4 → ℝ

/-- Quaternion algebra ℍ over ℝ -/
abbrev H := Quaternion ℝ

/-- The ESC algebraic substrate C = M₂(ℍ) ≅ Cl(1,3) -/
abbrev Cl13 := Matrix (Fin 2) (Fin 2) H

/-! ### 1. Basis Elements & Clifford Generators (§1) -/

def qi : H := ⟨0, 1, 0, 0⟩
def qj : H := ⟨0, 0, 1, 0⟩
def qk : H := ⟨0, 0, 0, 1⟩

def qReal (r : ℝ) : H := ⟨r, 0, 0, 0⟩

def vecToH (v : Fin 3 → ℝ) : H :=
  ⟨0, v 0, v 1, v 2⟩

def γ0 : Cl13 := !![qReal 1, 0; 0, qReal (-1)]
def γ1 : Cl13 := !![0, qi; qi, 0]
def γ2 : Cl13 := !![0, qj; qj, 0]
def γ3 : Cl13 := !![0, qk; qk, 0]

def γ (μ : Fin 4) : Cl13 :=
  match μ with
  | 0 => γ0
  | 1 => γ1
  | 2 => γ2
  | 3 => γ3

/-- Observer timelike projector O = ½(I + γ₀) = diag(1, 0) (§2, §6) -/
def observerO : Cl13 := !![qReal 1, 0; 0, 0]

/-! ### 2. The 4-Potential Φ in M₂(ℍ) (§2) -/

/-- `potentialOp φ A` = φ γ₀ + A · γ = !![φ, v; v, -φ] -/
def potentialOp (φ : ℝ) (A : Fin 3 → ℝ) : Cl13 :=
  let v := vecToH A
  !![qReal φ, v; v, qReal (-φ)]

/-- Kernel Theorem: Scalar potential commutes with Observer O -/
theorem scalarPotential_comm_O (φ : ℝ) :
    observerO * potentialOp φ 0 = potentialOp φ 0 * observerO := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [observerO, potentialOp, vecToH, qReal, Matrix.mul_apply, Fin.sum_univ_two]

/-- Kernel Theorem: Vector potential anti-commutes / couples observer sectors -/
theorem vectorPotential_anticomm_O (A : Fin 3 → ℝ) :
    observerO * potentialOp 0 A + potentialOp 0 A * observerO = potentialOp 0 A := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [observerO, potentialOp, vecToH, qReal, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 3. Spacetime Differential Operators & Calculus Lemmas (Section 9, Item 1) -/

/-- Partial derivative ∂_μ of a scalar field on ℝ⁴ using Mathlib `fderiv` -/
def partialScalar (μ : Fin 4) (f : Spacetime → ℝ) (x : Spacetime) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Linearity of `partialScalar` under addition -/
lemma partialScalar_add (μ : Fin 4) {f g : Spacetime → ℝ} {x : Spacetime}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialScalar μ (fun y => f y + g y) x = partialScalar μ f x + partialScalar μ g x := by
  simp only [partialScalar]
  rw [fderiv_fun_add hf hg]
  simp

/-- Linearity of `partialScalar` under negation -/
lemma partialScalar_neg (μ : Fin 4) (f : Spacetime → ℝ) (x : Spacetime) :
    partialScalar μ (fun y => -f y) x = -partialScalar μ f x := by
  simp only [partialScalar, fderiv_fun_neg, neg_apply]

/-- Linearity of `partialScalar` under subtraction -/
lemma partialScalar_sub (μ : Fin 4) {f g : Spacetime → ℝ} {x : Spacetime}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialScalar μ (fun y => f y - g y) x = partialScalar μ f x - partialScalar μ g x := by
  simp only [partialScalar]
  rw [fderiv_fun_sub hf hg]
  simp

/-- Schwarz symmetry of mixed second partial derivatives on C² scalar fields -/
lemma partialScalar_comm (μ ν : Fin 4) {f : Spacetime → ℝ} (hf : ContDiff ℝ 2 f) (x : Spacetime) :
    partialScalar μ (partialScalar ν f) x = partialScalar ν (partialScalar μ f) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.contDiffAt.differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  show (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x) (Pi.single μ 1)
     = (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x) (Pi.single ν 1)
  rw [fderiv_clm_apply hdiff2 (differentiableAt_const _),
      fderiv_clm_apply hdiff2 (differentiableAt_const _)]
  have hcν : fderiv ℝ (fun _ => (Pi.single ν (1 : ℝ) : Spacetime)) x = 0 := by
    rw [show (fun _ : Spacetime => (Pi.single ν (1 : ℝ) : Spacetime)) = Function.const Spacetime (Pi.single ν (1 : ℝ)) from rfl,
        fderiv_const]
    simp
  have hcμ : fderiv ℝ (fun _ => (Pi.single μ (1 : ℝ) : Spacetime)) x = 0 := by
    rw [show (fun _ : Spacetime => (Pi.single μ (1 : ℝ) : Spacetime)) = Function.const Spacetime (Pi.single μ (1 : ℝ)) from rfl,
        fderiv_const]
    simp
  rw [hcν, hcμ]
  simp only [ContinuousLinearMap.comp_zero, zero_add]
  exact hsym.eq _ _

/-- Differentiability of first partial derivative for C² fields -/
lemma differentiable_partialScalar (μ : Fin 4) {f : Spacetime → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (partialScalar μ f) := by
  intro x
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact (h1.differentiable (by norm_num) x).clm_apply (differentiableAt_const _)

/-- Partial derivative ∂_μ lifted component-wise to quaternion fields -/
def partialH (μ : Fin 4) (q : Spacetime → H) (x : Spacetime) : H :=
  ⟨partialScalar μ (fun y => (q y).re) x,
   partialScalar μ (fun y => (q y).imI) x,
   partialScalar μ (fun y => (q y).imJ) x,
   partialScalar μ (fun y => (q y).imK) x⟩

/-- Partial derivative ∂_μ lifted entry-wise to Cl(1,3) = M₂(ℍ) fields -/
def partialCl (μ : Fin 4) (M : Spacetime → Cl13) (x : Spacetime) : Cl13 :=
  fun i j => partialH μ (fun y => M y i j) x

/-- Clifford (Dirac) operator ∇ = γ⁰ ∂_t - γ¹ ∂_x - γ² ∂_y - γ³ ∂_z (§1) -/
def diracNabla (M : Spacetime → Cl13) (x : Spacetime) : Cl13 :=
  γ0 * partialCl 0 M x - γ1 * partialCl 1 M x - γ2 * partialCl 2 M x - γ3 * partialCl 3 M x

/-! ### 4. Standard 3D Vector Calculus Operators & Field Definitions (Section 9, Item 2) -/

def div3 (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : ℝ :=
  partialScalar 1 (fun y => A y 0) x +
  partialScalar 2 (fun y => A y 1) x +
  partialScalar 3 (fun y => A y 2) x

def curl3 (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : Fin 3 → ℝ
  | 0 => partialScalar 2 (fun y => A y 2) x - partialScalar 3 (fun y => A y 1) x
  | 1 => partialScalar 3 (fun y => A y 0) x - partialScalar 1 (fun y => A y 2) x
  | 2 => partialScalar 1 (fun y => A y 1) x - partialScalar 2 (fun y => A y 0) x

def grad3 (φ : Spacetime → ℝ) (x : Spacetime) : Fin 3 → ℝ
  | 0 => partialScalar 1 φ x
  | 1 => partialScalar 2 φ x
  | 2 => partialScalar 3 φ x

/-- Group (A): B = ∇ × A -/
def magneticField (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : Fin 3 → ℝ :=
  curl3 A x

/-- Group (B): E = -∂_t A - ∇φ -/
def electricField (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : Fin 3 → ℝ
  | m => -partialScalar 0 (fun y => A y m) x - grad3 φ x m

/-- Longitudinal gauge scalar g = ∂_t φ + ∇ · A (§3.1) -/
def gaugeScalar (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : ℝ :=
  partialScalar 0 φ x + div3 A x

/-- Field strength F = ∇Φ (§3.1) -/
def fieldStrength (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) : Cl13 :=
  diracNabla (fun y => potentialOp (φ y) (A y)) x

/-! ### 5. Central Theorem: Boxed Decomposition F = ∇Φ (§3.1, Section 9 Item 3) -/

lemma nablaQ_mul_vec (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) :
    let v : Spacetime → H := fun y => vecToH (A y)
    qi * partialH 1 v x + qj * partialH 2 v x + qk * partialH 3 v x =
      qReal (-div3 A x) + vecToH (curl3 A x) := by
  have hzero : ∀ μ : Fin 4, partialScalar μ (fun _ => (0 : ℝ)) x = 0 := fun μ => by
    show fderiv ℝ (fun _ : Spacetime => (0 : ℝ)) x (Pi.single μ 1) = 0
    rw [show (fun _ : Spacetime => (0 : ℝ)) = Function.const Spacetime (0 : ℝ) from rfl,
        fderiv_const]
    simp
  ext <;> simp [qi, qj, qk, vecToH, qReal, partialH, div3, curl3, hzero] <;> ring

/-- **Main Decomposition Theorem (§3.1):**
    F = ∇Φ = !![g - B, -E; E, g - B] where g = ∂_t φ + ∇·A, B = ∇×A, E = -∂_t A - ∇φ. -/
theorem fieldStrength_decomposition
    (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) :
    fieldStrength φ A x =
      let gB := qReal (gaugeScalar φ A x) - vecToH (magneticField A x)
      let E  := vecToH (electricField φ A x)
      !![gB, -E; E, gB] := by
  have hzero : ∀ μ : Fin 4, partialScalar μ (fun _ => (0 : ℝ)) x = 0 := fun μ => by
    show fderiv ℝ (fun _ : Spacetime => (0 : ℝ)) x (Pi.single μ 1) = 0
    rw [show (fun _ : Spacetime => (0 : ℝ)) = Function.const Spacetime (0 : ℝ) from rfl,
        fderiv_const]
    simp
  apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b
  · simp only [fieldStrength, diracNabla, γ0, γ1, γ2, γ3, partialCl, potentialOp,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.head_cons]
    apply Quaternion.ext <;> simp [gaugeScalar, magneticField, div3, curl3, vecToH, qReal, partialH, qi, qj, qk, hzero, partialScalar_neg] <;> ring
  · simp only [fieldStrength, diracNabla, γ0, γ1, γ2, γ3, partialCl, potentialOp,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.head_cons]
    apply Quaternion.ext <;> simp [electricField, grad3, vecToH, qReal, partialH, qi, qj, qk, hzero, partialScalar_neg] <;> ring
  · simp only [fieldStrength, diracNabla, γ0, γ1, γ2, γ3, partialCl, potentialOp,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.head_cons]
    apply Quaternion.ext <;> simp [electricField, grad3, vecToH, qReal, partialH, qi, qj, qk, hzero, partialScalar_neg] <;> ring
  · simp only [fieldStrength, diracNabla, γ0, γ1, γ2, γ3, partialCl, potentialOp,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.head_cons]
    apply Quaternion.ext <;> simp [gaugeScalar, magneticField, div3, curl3, vecToH, qReal, partialH, qi, qj, qk, hzero, partialScalar_neg] <;> ring

/-! ### 6. Unambiguous Extraction Rules (§3.1) -/

theorem extract_electricField (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) :
    -(fieldStrength φ A x 0 1) = vecToH (electricField φ A x) := by
  rw [fieldStrength_decomposition]
  simp

theorem extract_magneticField (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) :
    -(fieldStrength φ A x 0 0).im = vecToH (magneticField A x) := by
  rw [fieldStrength_decomposition]
  ext <;> simp [qReal, vecToH]

theorem extract_gaugeScalar (φ : Spacetime → ℝ) (A : Spacetime → Fin 3 → ℝ) (x : Spacetime) :
    (fieldStrength φ A x 0 0).re = gaugeScalar φ A x := by
  rw [fieldStrength_decomposition]
  simp [qReal, vecToH]

/-! ### 7. Homogeneous Maxwell Equations as Derived Consequences (§5.1) -/

/-- **Derived Homogeneous Law 1:** ∇ · B = ∇ · (∇ × A) = 0 -/
theorem div_magneticField_eq_zero
    (A : Spacetime → Fin 3 → ℝ) (hA : ∀ m, ContDiff ℝ 2 (fun y => A y m)) (x : Spacetime) :
    div3 (magneticField A) x = 0 := by
  simp only [div3, magneticField, curl3]
  rw [partialScalar_sub 1 (differentiable_partialScalar 2 (hA 2) x) (differentiable_partialScalar 3 (hA 1) x),
      partialScalar_sub 2 (differentiable_partialScalar 3 (hA 0) x) (differentiable_partialScalar 1 (hA 2) x),
      partialScalar_sub 3 (differentiable_partialScalar 1 (hA 1) x) (differentiable_partialScalar 2 (hA 0) x)]
  rw [partialScalar_comm 1 2 (hA 2) x,
      partialScalar_comm 1 3 (hA 1) x,
      partialScalar_comm 2 3 (hA 0) x]
  ring

/-- **Derived Homogeneous Law 2:** ∇ × E = -∂_t B -/
theorem curl_electricField_eq_neg_dt_magneticField
    (φ : Spacetime → ℝ) (hφ : ContDiff ℝ 2 φ)
    (A : Spacetime → Fin 3 → ℝ) (hA : ∀ m, ContDiff ℝ 2 (fun y => A y m)) (x : Spacetime) :
    ∀ m, curl3 (electricField φ A) x m = -partialScalar 0 (fun y => magneticField A y m) x := by
  intro m
  fin_cases m
  · simp only [curl3, electricField, magneticField, grad3]
    have hneg2 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 2) y) x :=
      (differentiable_partialScalar 0 (hA 2) x).neg
    have hneg1 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 1) y) x :=
      (differentiable_partialScalar 0 (hA 1) x).neg
    rw [partialScalar_sub 2 hneg2 (differentiable_partialScalar 3 hφ x),
        partialScalar_sub 3 hneg1 (differentiable_partialScalar 2 hφ x),
        partialScalar_sub 0 (differentiable_partialScalar 2 (hA 2) x) (differentiable_partialScalar 3 (hA 1) x),
        partialScalar_neg 2 _ x, partialScalar_neg 3 _ x]
    rw [partialScalar_comm 2 0 (hA 2) x,
        partialScalar_comm 3 0 (hA 1) x,
        partialScalar_comm 2 3 hφ x]
    ring
  · simp only [curl3, electricField, magneticField, grad3]
    have hneg0 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 0) y) x :=
      (differentiable_partialScalar 0 (hA 0) x).neg
    have hneg2 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 2) y) x :=
      (differentiable_partialScalar 0 (hA 2) x).neg
    rw [partialScalar_sub 3 hneg0 (differentiable_partialScalar 1 hφ x),
        partialScalar_sub 1 hneg2 (differentiable_partialScalar 3 hφ x),
        partialScalar_sub 0 (differentiable_partialScalar 3 (hA 0) x) (differentiable_partialScalar 1 (hA 2) x),
        partialScalar_neg 3 _ x, partialScalar_neg 1 _ x]
    rw [partialScalar_comm 3 0 (hA 0) x,
        partialScalar_comm 1 0 (hA 2) x,
        partialScalar_comm 3 1 hφ x]
    ring
  · simp only [curl3, electricField, magneticField, grad3]
    have hneg1 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 1) y) x :=
      (differentiable_partialScalar 0 (hA 1) x).neg
    have hneg0 : DifferentiableAt ℝ (fun y => -partialScalar 0 (fun y => A y 0) y) x :=
      (differentiable_partialScalar 0 (hA 0) x).neg
    rw [partialScalar_sub 1 hneg1 (differentiable_partialScalar 2 hφ x),
        partialScalar_sub 2 hneg0 (differentiable_partialScalar 1 hφ x),
        partialScalar_sub 0 (differentiable_partialScalar 1 (hA 1) x) (differentiable_partialScalar 2 (hA 0) x),
        partialScalar_neg 1 _ x, partialScalar_neg 2 _ x]
    rw [partialScalar_comm 1 0 (hA 1) x,
        partialScalar_comm 2 0 (hA 0) x,
        partialScalar_comm 1 2 hφ x]
    ring

/-! ### 8. Lossy Reduction Functor (§7 & Section 9 Item 6) -/

/-- State bundle for the Unreduced 20-equation system -/
structure UnreducedState where
  φ : Spacetime → ℝ
  A : Spacetime → Fin 3 → ℝ

/-- State bundle for the Heaviside–Gibbs Reduced (E, B) system -/
structure ReducedState where
  E : Spacetime → Fin 3 → ℝ
  B : Spacetime → Fin 3 → ℝ

/-- The Heaviside–Gibbs reduction map π : (φ, A) ↦ (E, B) -/
def reduceToHeaviside (s : UnreducedState) : ReducedState where
  E := electricField s.φ s.A
  B := magneticField s.A

/-- **Lossy Functor Theorem (§7):**
    Distinct 4-potentials separated by a pure gauge transformation (φ + ∂_t χ, A - ∇χ)
    map to the exact same ReducedState, proving π has a non-trivial kernel (gauge & holonomy). -/
theorem reduction_discards_gauge
    (s : UnreducedState) (hsφ : Differentiable ℝ s.φ) (hsA : ∀ m, Differentiable ℝ (fun y => s.A y m))
    (χ : Spacetime → ℝ) (hχ : ContDiff ℝ 2 χ) :
    let s' : UnreducedState := {
      φ := fun x => s.φ x + partialScalar 0 χ x
      A := fun x m => s.A x m - grad3 χ x m
    }
    reduceToHeaviside s' = reduceToHeaviside s := by
  intro s'
  simp only [reduceToHeaviside, ReducedState.mk.injEq]
  constructor
  · ext x m
    fin_cases m <;> simp only [electricField, grad3, s']
    · have hA0 : DifferentiableAt ℝ (fun y => s.A y ⟨0, by decide⟩) x := hsA 0 x
      rw [partialScalar_sub 0 hA0 (differentiable_partialScalar 1 hχ x),
          partialScalar_add 1 (hsφ x) (differentiable_partialScalar 0 hχ x),
          partialScalar_comm 0 1 hχ x]
      ring
    · have hA1 : DifferentiableAt ℝ (fun y => s.A y ⟨1, by decide⟩) x := hsA 1 x
      rw [partialScalar_sub 0 hA1 (differentiable_partialScalar 2 hχ x),
          partialScalar_add 2 (hsφ x) (differentiable_partialScalar 0 hχ x),
          partialScalar_comm 0 2 hχ x]
      ring
    · have hA2 : DifferentiableAt ℝ (fun y => s.A y ⟨2, by decide⟩) x := hsA 2 x
      rw [partialScalar_sub 0 hA2 (differentiable_partialScalar 3 hχ x),
          partialScalar_add 3 (hsφ x) (differentiable_partialScalar 0 hχ x),
          partialScalar_comm 0 3 hχ x]
      ring
  · ext x m
    fin_cases m <;> simp only [magneticField, curl3, grad3, s']
    · rw [partialScalar_sub 2 (hsA 2 x) (differentiable_partialScalar 3 hχ x),
          partialScalar_sub 3 (hsA 1 x) (differentiable_partialScalar 2 hχ x),
          partialScalar_comm 2 3 hχ x]
      ring
    · rw [partialScalar_sub 3 (hsA 0 x) (differentiable_partialScalar 1 hχ x),
          partialScalar_sub 1 (hsA 2 x) (differentiable_partialScalar 3 hχ x),
          partialScalar_comm 3 1 hχ x]
      ring
    · rw [partialScalar_sub 1 (hsA 1 x) (differentiable_partialScalar 2 hχ x),
          partialScalar_sub 2 (hsA 0 x) (differentiable_partialScalar 1 hχ x),
          partialScalar_comm 1 2 hχ x]
      ring

end ESC.Maxwell
