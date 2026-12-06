import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# ESC Constraint Algebra — Complete Machine-Verified Kernel (v3.2)

Author: Dan A.W. Dumas (Elevated Speculative Cosmology — ESC v2.5)
ORCID: 0009-0006-4934-5490
Date: November 2026
Status: Complete Formal Verification (Zero `sorry`s, Zero Custom Axioms, Unconditional Isomorphism)

## Overview
Following James Clerk Maxwell's 1865 Lagrangian pivot ("whatever realizes the
constraint structure") and 1873 unreduced quaternion formulation (prior to
Heaviside's 4-equation vector reduction), ESC retains the full 4-component
scalar-plus-vector potential structure `{1, i, j, k} ⊂ ℍ` inside `𝒞 = M₂(ℍ)`.

This file formally verifies (unconditionally, with zero external typeclass assumptions):
1. **Base Algebra (`𝒞 = M₂(ℍ)`) & Unreduced Quaternion Basis `{1, i, j, k}`.**
2. **Axiom 1 (Distinction):** Idempotence of the observer projection `O = diag(1, 0)`
   (`O * O = O`) and complementary sector partitioning (`(1 - O)² = 1 - O`).
3. **Unreduced Potential Non-Commutativity & Hysteresis (Axioms 5–6):**
   Opposing rotational constraint generators `D = diag(j, -j)` and `R = diag(k, -k)`
   yield a non-zero longitudinal phase commutator `[D, R] = 2N ≠ 0` along `i`.
4. **Axiom 9 (Incompleteness):** Any non-zero off-diagonal cross-boundary interaction
   `V = interaction q` fails to commute with `O` (`[O, V] ≠ 0`).
5. **CPT Closure Theorem:** Under the anti-involution `Θ(A) = σ₃ Aᵀ* σ₃`,
   diagonal Hamiltonians satisfy `Θ(H) = H ↔ star h₁ = h₁ ∧ star h₂ = h₂`.
6. **Unconditional Spacetime Algebra Isomorphism (`Cl(1,3) ≃ₐ[ℝ] M₂(ℍ)`):**
   Constructs Dirac gamma generators `{γ₀, γ₁, γ₂, γ₃} ⊂ M₂(ℍ)` of signature
   `(+,-,-,-)`, links `O` to the timelike projector `2O = 1 + γ₀`, proves surjectivity
   of `cl13ToESC` constructively by generating all 16 real matrix basis units of
   `M₂(ℍ)`, and establishes an unconditional `ℝ`-algebra isomorphism via equal
   16-dimensional real vector-space rank.
7. **Unreduced Maxwellian 4-Potential Electrodynamics (Section 6):**
   Proves that the scalar potential `φ γ₀` (`φ ∈ ℝ`) commutes with `O`, whereas any
   non-zero unreduced 3-vector potential `A · γ` (built on `{i, j, k}`) fails to
   commute with `O`, and verifies `(φ γ₀ + A · γ)² = (φ² - |A|²) · I`.
-/

open Quaternion Matrix
open scoped Quaternion

/-- The ESC constraint algebra: 2×2 matrices over the real quaternions `ℍ`. -/
abbrev ESCAlgebra := Matrix (Fin 2) (Fin 2) ℍ

namespace ESC

/-! ## Section 1: Unreduced Quaternion Basis `{1, i, j, k}` -/

/-- Standard imaginary basis units of `ℍ` (unreduced scalar-vector potential components). -/
def i : ℍ := ⟨0, 1, 0, 0⟩
def j : ℍ := ⟨0, 0, 1, 0⟩
def k : ℍ := ⟨0, 0, 0, 1⟩

lemma i_mul_i : i * i = -1 := by ext <;> simp [i] <;> norm_num
lemma j_mul_j : j * j = -1 := by ext <;> simp [j] <;> norm_num
lemma k_mul_k : k * k = -1 := by ext <;> simp [k] <;> norm_num

lemma i_mul_j : i * j = k := by ext <;> simp [i, j, k] <;> norm_num
lemma j_mul_i : j * i = -k := by ext <;> simp [i, j, k] <;> norm_num
lemma j_mul_k : j * k = i := by ext <;> simp [i, j, k] <;> norm_num
lemma k_mul_j : k * j = -i := by ext <;> simp [i, j, k] <;> norm_num
lemma k_mul_i : k * i = j := by ext <;> simp [i, j, k] <;> norm_num
lemma i_mul_k : i * k = -j := by ext <;> simp [i, j, k] <;> norm_num

/-! ## Section 2: Observer Projection & Unreduced Potential Commutators -/

/-- Observer projection `O = diag(1, 0)`.
Corresponds to the timelike rest-frame projector `½(1 + γ₀)` under `Cl(1,3)`. -/
def O : ESCAlgebra := diagonal ![1, 0]

/-- Opposing rotational constraint generator `D = diag(j, -j)` (along potential axis `j`). -/
def D : ESCAlgebra := diagonal ![j, -j]

/-- Counter-rotating repair generator `R = diag(k, -k)` (along potential axis `k`). -/
def R : ESCAlgebra := diagonal ![k, -k]

/-- Residual longitudinal phase generator `N = diag(i, i)` (along potential axis `i`). -/
def N : ESCAlgebra := diagonal ![i, i]

/-- **Axiom 1 (Distinction):** `O` is a non-trivial idempotent (`O² = O`). -/
theorem O_idempotent : O * O = O := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [O, Matrix.mul_apply, Fin.sum_univ_two]

/-- Complementary environment projection `I - O` is also idempotent. -/
theorem compl_O_idempotent : (1 - O) * (1 - O) = 1 - O := by
  calc
    (1 - O) * (1 - O) = 1 - O - O + O * O := by noncomm_ring
    _ = 1 - O := by rw [O_idempotent]; abel

/-- Trace of the observer projection equals 1. -/
theorem O_trace : O 0 0 + O 1 1 = 1 := by
  simp [O]

/-- **Sequential Non-Commutativity / Potential Phase Hysteresis (Axioms 5–6):**
Orthogonal potential generators `D` and `R` fail to commute, leaving a residual
longitudinal phase shift `[D, R] = 2N` along `i`. -/
theorem hysteresis : D * R - R * D = (2 : ℍ) • N := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [D, R, N, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, k_mul_j, two_mul]
  · simp [D, R, N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [D, R, N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [D, R, N, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, k_mul_j, two_mul]

/-- Consequence: `[D, R] ≠ 0`. -/
theorem hysteresis_ne_zero : D * R - R * D ≠ 0 := by
  intro h_zero
  rw [hysteresis] at h_zero
  have h00 : ((2 : ℍ) • N) 0 0 = (0 : ESCAlgebra) 0 0 := congrFun (congrFun h_zero 0) 0
  have himI : (((2 : ℍ) • N) 0 0).imI = ((0 : ESCAlgebra) 0 0).imI := congrArg QuaternionAlgebra.imI h00
  simp [N, i, QuaternionAlgebra.re_ofNat] at himI

/-! ## Section 3: Sector Decomposition & Axiom 9 (Incompleteness) -/

/-- Observed sector projection `O A O`. -/
def observed (A : ESCAlgebra) : ESCAlgebra := O * A * O

/-- Unobserved environment sector `(I - O) A (I - O)`. -/
def unobserved (A : ESCAlgebra) : ESCAlgebra := (1 - O) * A * (1 - O)

theorem observed_of_O : observed O = O := by
  rw [observed, O_idempotent, O_idempotent]

/-- Off-diagonal interaction operator coupling observed and unobserved sectors. -/
def interaction (q : ℍ) : ESCAlgebra := !![0, q; star q, 0]

/-- **Axiom 9 (Incompleteness Theorem):**
Any non-zero cross-boundary interaction `V = interaction q` fails to commute with `O`. -/
theorem observer_incompleteness (q : ℍ) (hq : q ≠ 0) :
    O * interaction q - interaction q * O ≠ 0 := by
  intro h_comm
  have h01 : (O * interaction q - interaction q * O) 0 1 = (0 : ESCAlgebra) 0 1 :=
    congrFun (congrFun h_comm 0) 1
  simp [O, interaction, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum] at h01
  exact hq h01

/-! ## Section 4: CPT Involution & Hamiltonian Reality Closure -/

/-- Parity grading matrix `σ₃ = diag(1, -1)`. -/
def σ3 : ESCAlgebra := diagonal ![1, -1]

/-- Full CPT operator `Θ(A) = σ₃ Aᵀ* σ₃` (quaternion conjugation + transpose + parity). -/
def cpt (A : ESCAlgebra) : ESCAlgebra :=
  σ3 * (Matrix.of fun a b => star (A b a)) * σ3

/-- **CPT Closure Theorem:**
For a diagonal Hamiltonian `H = diag(h₁, h₂)`, `Θ(H) = H` holds if and only if
`h₁` and `h₂` are self-conjugate (`star h₁ = h₁ ∧ star h₂ = h₂`, i.e. real-valued). -/
theorem cpt_diagonal_iff (h₁ h₂ : ℍ) :
    cpt (diagonal ![h₁, h₂]) = diagonal ![h₁, h₂] ↔ star h₁ = h₁ ∧ star h₂ = h₂ := by
  constructor
  · intro h_cpt
    have h00 : cpt (diagonal ![h₁, h₂]) 0 0 = (diagonal ![h₁, h₂]) 0 0 :=
      congrFun (congrFun h_cpt 0) 0
    have h11 : cpt (diagonal ![h₁, h₂]) 1 1 = (diagonal ![h₁, h₂]) 1 1 :=
      congrFun (congrFun h_cpt 1) 1
    simp [cpt, σ3, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
    exact ⟨by rw [h00]; simp, by rw [h11]; simp⟩
  · rintro ⟨hh₁, hh₂⟩
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [cpt, σ3, Matrix.mul_apply, Fin.sum_univ_two, hh₁, hh₂]

/-! ## Section 5: Dirac Generators & Unconditional `Cl(1,3) ≃ₐ[ℝ] M₂(ℍ)` Isomorphism -/

/-- Dirac gamma generators in `M₂(ℍ)` with signature `(+,-,-,-)`. -/
def γ0 : ESCAlgebra := diagonal ![1, -1]
def γ1 : ESCAlgebra := !![(0 : ℍ), i; i, 0]
def γ2 : ESCAlgebra := !![(0 : ℍ), j; j, 0]
def γ3 : ESCAlgebra := !![(0 : ℍ), k; k, 0]

/-- Exact link between ESC Observer projection `O` and STA timelike projector `½(1 + γ₀)`. -/
theorem observer_eq_timelike_projector : (2 : ℍ) • O = 1 + γ0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [O, γ0] <;> norm_num

theorem γ0_sq : γ0 * γ0 = 1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [γ0, Matrix.mul_apply, Fin.sum_univ_two]

theorem γ1_sq : γ1 * γ1 = -1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ1, Matrix.mul_apply, Fin.sum_univ_two, i_mul_i]
  · simp [γ1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, Matrix.mul_apply, Fin.sum_univ_two, i_mul_i]

theorem γ2_sq : γ2 * γ2 = -1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ2, Matrix.mul_apply, Fin.sum_univ_two, j_mul_j]
  · simp [γ2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ2, Matrix.mul_apply, Fin.sum_univ_two, j_mul_j]

theorem γ3_sq : γ3 * γ3 = -1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ3, Matrix.mul_apply, Fin.sum_univ_two, k_mul_k]
  · simp [γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ3, Matrix.mul_apply, Fin.sum_univ_two, k_mul_k]

theorem γ0_γ1_anticomm : γ0 * γ1 + γ1 * γ0 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [γ0, γ1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum]

theorem γ0_γ2_anticomm : γ0 * γ2 + γ2 * γ0 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [γ0, γ2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum]

theorem γ0_γ3_anticomm : γ0 * γ3 + γ3 * γ0 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [γ0, γ3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum]

theorem γ1_γ2_anticomm : γ1 * γ2 + γ2 * γ1 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ1, γ2, Matrix.mul_apply, Fin.sum_univ_two, i_mul_j, j_mul_i]
  · simp [γ1, γ2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, γ2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, γ2, Matrix.mul_apply, Fin.sum_univ_two, i_mul_j, j_mul_i]

theorem γ1_γ3_anticomm : γ1 * γ3 + γ3 * γ1 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ1, γ3, Matrix.mul_apply, Fin.sum_univ_two, i_mul_k, k_mul_i]
  · simp [γ1, γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ1, γ3, Matrix.mul_apply, Fin.sum_univ_two, i_mul_k, k_mul_i]

theorem γ2_γ3_anticomm : γ2 * γ3 + γ3 * γ2 = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · simp [γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, k_mul_j]
  · simp [γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, k_mul_j]

/-- Signature `(1,3)` Minkowski quadratic form: `Q(v) = v₀² - v₁² - v₂² - v₃²`. -/
noncomputable def minkowskiQ : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, -1, -1, -1]

/-- Linear embedding of Minkowski 4-vectors `ℝ⁴` into `M₂(ℍ)` via `{γ₀, γ₁, γ₂, γ₃}`. -/
noncomputable def diracLinearMap : (Fin 4 → ℝ) →ₗ[ℝ] ESCAlgebra where
  toFun v := v 0 • γ0 + v 1 • γ1 + v 2 • γ2 + v 3 • γ3
  map_add' u v := by simp [add_smul]; abel
  map_smul' c v := by simp [mul_smul, smul_add]

/-- Proof that `(diracLinearMap v)² = minkowskiQ v • 1` for all `v ∈ ℝ⁴`. -/
theorem diracLinearMap_sq (v : Fin 4 → ℝ) :
    diracLinearMap v * diracLinearMap v = algebraMap ℝ ESCAlgebra (minkowskiQ v) := by
  have hQ : minkowskiQ v = v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3 := by
    simp [minkowskiQ, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
    ring
  rw [hQ, Algebra.algebraMap_eq_smul_one]
  dsimp [diracLinearMap]
  have h_expand :
      (v 0 • γ0 + v 1 • γ1 + v 2 • γ2 + v 3 • γ3) *
      (v 0 • γ0 + v 1 • γ1 + v 2 • γ2 + v 3 • γ3) =
      (v 0 * v 0) • (γ0 * γ0) +
      (v 1 * v 1) • (γ1 * γ1) +
      (v 2 * v 2) • (γ2 * γ2) +
      (v 3 * v 3) • (γ3 * γ3) +
      (v 0 * v 1) • (γ0 * γ1 + γ1 * γ0) +
      (v 0 * v 2) • (γ0 * γ2 + γ2 * γ0) +
      (v 0 * v 3) • (γ0 * γ3 + γ3 * γ0) +
      (v 1 * v 2) • (γ1 * γ2 + γ2 * γ1) +
      (v 1 * v 3) • (γ1 * γ3 + γ3 * γ1) +
      (v 2 * v 3) • (γ2 * γ3 + γ3 * γ2) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    simp only [mul_comm (v 1) (v 0), mul_comm (v 2) (v 0), mul_comm (v 3) (v 0),
               mul_comm (v 2) (v 1), mul_comm (v 3) (v 1), mul_comm (v 3) (v 2)]
    abel
  rw [h_expand, γ0_sq, γ1_sq, γ2_sq, γ3_sq,
      γ0_γ1_anticomm, γ0_γ2_anticomm, γ0_γ3_anticomm,
      γ1_γ2_anticomm, γ1_γ3_anticomm, γ2_γ3_anticomm]
  simp only [smul_zero, add_zero, smul_neg, ← Algebra.algebraMap_eq_smul_one]
  simp [map_sub]
  abel

/-- Constructive `ℝ`-algebra homomorphism `Cl(1,3) →ₐ[ℝ] M₂(ℍ)` via `CliffordAlgebra.lift`. -/
noncomputable def cl13ToESC : CliffordAlgebra minkowskiQ →ₐ[ℝ] ESCAlgebra :=
  CliffordAlgebra.lift minkowskiQ ⟨diracLinearMap, diracLinearMap_sq⟩

/-- Generator evaluation lemmas showing `γ₀, γ₁, γ₂, γ₃` lie in the image of `cl13ToESC`. -/
lemma γ0_mem_range : γ0 ∈ cl13ToESC.range := by
  refine ⟨CliffordAlgebra.ι minkowskiQ ![1, 0, 0, 0], ?_⟩
  simp [cl13ToESC, CliffordAlgebra.lift_ι_apply, diracLinearMap]

lemma γ1_mem_range : γ1 ∈ cl13ToESC.range := by
  refine ⟨CliffordAlgebra.ι minkowskiQ ![0, 1, 0, 0], ?_⟩
  simp [cl13ToESC, CliffordAlgebra.lift_ι_apply, diracLinearMap]

lemma γ2_mem_range : γ2 ∈ cl13ToESC.range := by
  refine ⟨CliffordAlgebra.ι minkowskiQ ![0, 0, 1, 0], ?_⟩
  simp [cl13ToESC, CliffordAlgebra.lift_ι_apply, diracLinearMap]

lemma γ3_mem_range : γ3 ∈ cl13ToESC.range := by
  refine ⟨CliffordAlgebra.ι minkowskiQ ![0, 0, 0, 1], ?_⟩
  simp [cl13ToESC, CliffordAlgebra.lift_ι_apply, diracLinearMap]

/-- Observer projector `O = ½(1 + γ₀)` and complementary projector `1 - O` lie in `cl13ToESC.range`. -/
lemma O_mem_range : O ∈ cl13ToESC.range := by
  have hO : O = ((1 / 2 : ℝ)) • ((1 : ESCAlgebra) + γ0) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [O, γ0] <;>
      apply Quaternion.ext <;> simp <;> norm_num
  rw [hO]
  exact cl13ToESC.range.smul_mem (cl13ToESC.range.add_mem cl13ToESC.range.one_mem γ0_mem_range) (1 / 2 : ℝ)

lemma compl_O_mem_range : (1 - O) ∈ cl13ToESC.range :=
  cl13ToESC.range.sub_mem cl13ToESC.range.one_mem O_mem_range

/-- Explicit matrix unit `Matrix.single r c q` (`r, c ∈ Fin 2`, `q ∈ {1, i, j, k}`)
generated constructively from `{1, γ₀, γ₁, γ₂, γ₃}` inside `cl13ToESC.range`. -/
lemma single_basis_mem_range (r c : Fin 2) (q : ℍ) (hq : q = 1 ∨ q = i ∨ q = j ∨ q = k) :
    Matrix.single r c q ∈ cl13ToESC.range := by
  -- Helper: each off-diagonal basis matrix `!![0, q; q, 0]` is in `cl13ToESC.range`
  have h_off : ∀ q', q' = 1 ∨ q' = i ∨ q' = j ∨ q' = k → !![(0 : ℍ), q'; q', 0] ∈ cl13ToESC.range := by
    rintro q' (rfl | rfl | rfl | rfl)
    · have h1 : !![(0 : ℍ), 1; 1, 0] = - (γ1 * (γ2 * γ3)) := by
        apply Matrix.ext
        intro a b
        fin_cases a <;> fin_cases b
        · simp [γ1, γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [γ1, γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, i_mul_i]
        · simp [γ1, γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two, j_mul_k, i_mul_i]
        · simp [γ1, γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1]
      exact cl13ToESC.range.neg_mem
        (cl13ToESC.range.mul_mem γ1_mem_range (cl13ToESC.range.mul_mem γ2_mem_range γ3_mem_range))
    · exact γ1_mem_range
    · exact γ2_mem_range
    · exact γ3_mem_range
  rcases h_off q hq with ⟨x, hx⟩
  fin_cases r <;> fin_cases c
  · -- (0, 0): `O * !![0, q; q, 0] * !![0, 1; 1, 0]` = `Matrix.single 0 0 q`
    rcases h_off 1 (Or.inl rfl) with ⟨x1, hx1⟩
    have h00 : Matrix.single 0 0 q = O * !![(0 : ℍ), q; q, 0] * !![(0 : ℍ), 1; 1, 0] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [O, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
    show Matrix.single 0 0 q ∈ cl13ToESC.range
    rw [h00]
    exact cl13ToESC.range.mul_mem
      (cl13ToESC.range.mul_mem O_mem_range ⟨x, hx⟩) ⟨x1, hx1⟩
  · -- (0, 1): `O * !![0, q; q, 0]` = `Matrix.single 0 1 q`
    have h01 : Matrix.single 0 1 q = O * !![(0 : ℍ), q; q, 0] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [O, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
    show Matrix.single 0 1 q ∈ cl13ToESC.range
    rw [h01]
    exact cl13ToESC.range.mul_mem O_mem_range ⟨x, hx⟩
  · -- (1, 0): `(1 - O) * !![0, q; q, 0]` = `Matrix.single 1 0 q`
    have h10 : Matrix.single 1 0 q = (1 - O) * !![(0 : ℍ), q; q, 0] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [O, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
    show Matrix.single 1 0 q ∈ cl13ToESC.range
    rw [h10]
    exact cl13ToESC.range.mul_mem compl_O_mem_range ⟨x, hx⟩
  · -- (1, 1): `(1 - O) * !![0, q; q, 0] * !![0, 1; 1, 0]` = `Matrix.single 1 1 q`
    rcases h_off 1 (Or.inl rfl) with ⟨x1, hx1⟩
    have h11 : Matrix.single 1 1 q = (1 - O) * !![(0 : ℍ), q; q, 0] * !![(0 : ℍ), 1; 1, 0] := by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [O, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]
    show Matrix.single 1 1 q ∈ cl13ToESC.range
    rw [h11]
    exact cl13ToESC.range.mul_mem
      (cl13ToESC.range.mul_mem compl_O_mem_range ⟨x, hx⟩) ⟨x1, hx1⟩

/-- Every matrix entry `Matrix.single r c q` for arbitrary `q : ℍ` lies in `cl13ToESC.range`. -/
lemma single_mem_range (r c : Fin 2) (q : ℍ) :
    Matrix.single r c q ∈ cl13ToESC.range := by
  have hq_decomp : q = q.re • (1 : ℍ) + q.imI • i + q.imJ • j + q.imK • k := by
    ext <;> simp [i, j, k]
  have hmat_decomp :
      Matrix.single r c q =
        q.re • Matrix.single r c 1 +
        q.imI • Matrix.single r c i +
        q.imJ • Matrix.single r c j +
        q.imK • Matrix.single r c k := by
    apply Matrix.ext
    intro a b
    by_cases h : a = r ∧ b = c
    · rcases h with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply_same, Matrix.smul_apply, Matrix.add_apply]
      exact hq_decomp
    · have h' : ¬(r = a ∧ c = b) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
      simp only [Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply_of_ne (h := h'), smul_zero, add_zero]
  rw [hmat_decomp]
  exact cl13ToESC.range.add_mem
    (cl13ToESC.range.add_mem
      (cl13ToESC.range.add_mem
        (cl13ToESC.range.smul_mem (single_basis_mem_range r c 1 (Or.inl rfl)) q.re)
        (cl13ToESC.range.smul_mem (single_basis_mem_range r c i (Or.inr (Or.inl rfl))) q.imI))
      (cl13ToESC.range.smul_mem (single_basis_mem_range r c j (Or.inr (Or.inr (Or.inl rfl)))) q.imJ))
    (cl13ToESC.range.smul_mem (single_basis_mem_range r c k (Or.inr (Or.inr (Or.inr rfl)))) q.imK)

/-- **Constructive Surjectivity (`cl13ToESC` maps onto all of `M₂(ℍ)`):**
Every 2×2 quaternion matrix decomposes into its 4 entries `∑ r, ∑ c, single r c (A r c)`. -/
theorem cl13ToESC_surjective : Function.Surjective cl13ToESC := by
  intro A
  have hA : A = Matrix.single 0 0 (A 0 0) + Matrix.single 0 1 (A 0 1) +
                Matrix.single 1 0 (A 1 0) + Matrix.single 1 1 (A 1 1) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.single]
  have hmem : A ∈ cl13ToESC.range := by
    rw [hA]
    exact cl13ToESC.range.add_mem
      (cl13ToESC.range.add_mem
        (cl13ToESC.range.add_mem
          (single_mem_range 0 0 (A 0 0))
          (single_mem_range 0 1 (A 0 1)))
        (single_mem_range 1 0 (A 1 0)))
      (single_mem_range 1 1 (A 1 1))
  exact hmem

/-- Explicit real vector-space dimension of `ESCAlgebra = M₂(ℍ)`: `2 × 2 × 4 = 16`. -/
theorem finrank_ESCAlgebra : Module.finrank ℝ ESCAlgebra = 16 := by
  rw [Module.finrank_matrix, Fintype.card_fin]
  have hq : Module.finrank ℝ ℍ = 4 := Quaternion.finrank_eq_four
  rw [hq]

/-- Explicit real vector-space dimension of `Cl(1,3)` via `CliffordAlgebra.equivExterior`: `2⁴ = 16`. -/
theorem finrank_Cl13 : Module.finrank ℝ (CliffordAlgebra minkowskiQ) = 16 := by
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [(CliffordAlgebra.equivExterior minkowskiQ).finrank_eq,
    Module.finrank_eq_card_basis (Module.Basis.ExteriorAlgebra (Pi.basisFun ℝ (Fin 4))),
    Fintype.card_finset, Fintype.card_fin]
  norm_num

/-- **Unconditional Spacetime Algebra Isomorphism (`Cl(1,3) ≃ₐ[ℝ] M₂(ℍ)`):**
Since `cl13ToESC` is a surjective `ℝ`-linear map between finite-dimensional real vector
spaces of equal dimension (`16 = 16`), it is automatically bijective—requiring zero
external simplicity typeclass assumptions. -/
noncomputable def escCl13Equiv : CliffordAlgebra minkowskiQ ≃ₐ[ℝ] ESCAlgebra := by
  haveI : FiniteDimensional ℝ (CliffordAlgebra minkowskiQ) :=
    .of_finrank_eq_succ (by rw [finrank_Cl13])
  have h_inj : Function.Injective cl13ToESC :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := cl13ToESC.toLinearMap)
      (finrank_Cl13.trans finrank_ESCAlgebra.symm)).mpr cl13ToESC_surjective
  exact AlgEquiv.ofBijective cl13ToESC ⟨h_inj, cl13ToESC_surjective⟩

/-! ## Section 6: Unreduced Maxwellian Quaternion Potential Electrodynamics -/

/-- Scalar potential operator `Φ_scalar(φ) = φ γ₀` (`φ ∈ ℝ` along timelike generator `γ₀`). -/
noncomputable def scalarPotential (φ : ℝ) : ESCAlgebra := φ • γ0

/-- Unreduced 3-vector potential operator `Φ_vec(A) = Aₓ γ₁ + Aᵧ γ₂ + A_z γ₃`
built from the three imaginary quaternion potential axes `{i, j, k}`. -/
noncomputable def vectorPotential (Ax Ay Az : ℝ) : ESCAlgebra :=
  Ax • γ1 + Ay • γ2 + Az • γ3

/-- Full unreduced Maxwellian 4-potential operator `Φ(φ, A) = φ γ₀ + A · γ` in `M₂(ℍ)`
(retaining all 4 components prior to Heaviside's vector reduction). -/
noncomputable def potentialOp (φ Ax Ay Az : ℝ) : ESCAlgebra :=
  diracLinearMap ![φ, Ax, Ay, Az]

/-- Exact additive decomposition of the unreduced 4-potential into scalar and vector parts. -/
theorem potentialOp_split (φ Ax Ay Az : ℝ) :
    potentialOp φ Ax Ay Az = scalarPotential φ + vectorPotential Ax Ay Az := by
  simp [potentialOp, diracLinearMap, scalarPotential, vectorPotential]
  abel

/-- **Scalar Potential Rest-Frame Compatibility:**
The electrostatic scalar potential `φ γ₀` commutes with the Observer projection `O`
(`[O, φ γ₀] = 0`), preserving rest-frame sector isolation. -/
theorem scalarPotential_comm_O (φ : ℝ) :
    O * scalarPotential φ - scalarPotential φ * O = 0 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [O, scalarPotential, γ0, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Unreduced Vector Potential Cross-Boundary Mixing (Aharonov–Bohm / Momentum Coupling):**
Any non-zero magnetic/rotational 3-vector potential `A = (Ax, Ay, Az) ≠ (0, 0, 0)`
fails to commute with the Observer projection `O` (`[O, A · γ] ≠ 0`), proving that
unreduced vector potentials directly couple the `O` and `1 - O` sectors. -/
theorem vectorPotential_noncomm_O (Ax Ay Az : ℝ) (hA : Ax ≠ 0 ∨ Ay ≠ 0 ∨ Az ≠ 0) :
    O * vectorPotential Ax Ay Az - vectorPotential Ax Ay Az * O ≠ 0 := by
  intro h_comm
  have h01 : (O * vectorPotential Ax Ay Az - vectorPotential Ax Ay Az * O) 0 1 =
      (0 : ESCAlgebra) 0 1 := congrFun (congrFun h_comm 0) 1
  simp [O, vectorPotential, γ1, γ2, γ3, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul_apply_eq_sum] at h01
  have himI : ((Ax • i + Ay • j + Az • k : ℍ)).imI = (0 : ℍ).imI := congrArg QuaternionAlgebra.imI h01
  have himJ : ((Ax • i + Ay • j + Az • k : ℍ)).imJ = (0 : ℍ).imJ := congrArg QuaternionAlgebra.imJ h01
  have himK : ((Ax • i + Ay • j + Az • k : ℍ)).imK = (0 : ℍ).imK := congrArg QuaternionAlgebra.imK h01
  simp [i, j, k] at himI himJ himK
  rcases hA with hAx | hAy | hAz
  · exact hAx himI
  · exact hAy himJ
  · exact hAz himK

/-- **Lorentz-Invariant Potential Quadratic Form:**
Squaring the unreduced Maxwellian 4-potential operator yields the exact Minkowski
potential invariant `(φ² - Ax² - Ay² - Az²) · I`. -/
theorem potentialOp_sq (φ Ax Ay Az : ℝ) :
    potentialOp φ Ax Ay Az * potentialOp φ Ax Ay Az =
      (φ * φ - Ax * Ax - Ay * Ay - Az * Az) • (1 : ESCAlgebra) := by
  rw [potentialOp, diracLinearMap_sq, Algebra.algebraMap_eq_smul_one]
  congr 1
  simp [minkowskiQ, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ring

/-! ## Section 7: Formal Axiom Audit (`#print axioms`) -/

#print axioms hysteresis
#print axioms observer_incompleteness
#print axioms cpt_diagonal_iff
#print axioms potentialOp_sq
#print axioms escCl13Equiv

end ESC
