import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Basic

/-!
# ESC Kernel Foundation: State Axioms (0–10) & The Repair Limit
Zero-`sorry` Lean 4 formalization of `ESC_STATE_AXIOM`:
- Axioms 0–4: State space, admissibility, distinction, bit-constraint, interaction
- Axioms 5–7: Active repair u = -K(x - x₀), steady-state variance, linear power cost
- Axiom 8: Kramers escape lifetime τ ≈ τ₀ · exp(KΔ² / σ²) and failure margin r = K - lambda_deg
- Axiom 10: Information hierarchy I(M) ≤ I(S) < I(E) and Ashby bound
-/

namespace ESC.StateAxioms

/-- Core state parameters (Axioms 0–4) -/
structure StateParams where
  /-- Axiom 0/1 related: positive KL divergence -/
  klDiv : ℝ
  kl_pos : 0 < klDiv
  /-- Axiom 3: Constraint information `I_C = log₂(|Ω| / |B|)` in bits -/
  constraintBits : ℝ
  constraint_nonneg : 0 ≤ constraintBits
  /-- Axiom 4: Environmental coupling `ε ≠ 0` and mutual information `I(X; Y) > 0` -/
  couplingEps : ℝ
  coupling_ne_zero : couplingEps ≠ 0
  mutualInfo : ℝ
  mutualInfo_pos : 0 < mutualInfo

/-! ### 2. Degradation, Repair & Failure Dynamics (Axioms 5–8) -/

/-- Quantitative parameters governing Ornstein–Uhlenbeck repair and Kramers escape. -/
structure RepairDynamics where
  /-- Repair stiffness `K > 0` in `u = -K(x - x₀)` (Axiom 7) -/
  K : ℝ
  K_pos : 0 < K
  /-- Noise amplitude `σ > 0` in `dx = σ dW` (Axiom 6) -/
  σ : ℝ
  σ_pos : 0 < σ
  /-- Barrier height parameter `Δ > 0` (Axiom 8) -/
  Δ : ℝ
  Δ_pos : 0 < Δ
  /-- Baseline timescale `τ₀ > 0` (Axiom 8) -/
  τ₀ : ℝ
  τ₀_pos : 0 < τ₀
  /-- Degradation rate `lambda_deg ≥ 0` (Axiom 8) -/
  lambda_deg : ℝ
  lambda_nonneg : 0 ≤ lambda_deg
  /-- Ambient temperature `T > 0` and Boltzmann constant `k_B > 0` (Axiom 7) -/
  kB_T : ℝ
  kB_T_pos : 0 < kB_T

namespace RepairDynamics

/-- **Axiom 7 (Control Law):** Linear restoring feedback `u(x) = -K(x - x₀)` -/
def repairControl (d : RepairDynamics) (x x₀ : ℝ) : ℝ :=
  -d.K * (x - x₀)

/-- **Axiom 7 (Steady-State Variance):** `Var = σ² / (2K)` -/
noncomputable def steadyVariance (d : RepairDynamics) : ℝ :=
  d.σ ^ 2 / (2 * d.K)

/-- **Axiom 7 (Power Cost):** `P = ⟨u²⟩ = Kσ² / 2` -/
noncomputable def repairPower (d : RepairDynamics) : ℝ :=
  d.K * d.σ ^ 2 / 2

/-- **Axiom 7 (Landauer Floor):** `E_bit = k_B T ln 2` -/
noncomputable def landauerFloor (d : RepairDynamics) : ℝ :=
  d.kB_T * Real.log 2

/-- **Axiom 8 (Kramers Lifetime):** `τ = τ₀ · exp(KΔ² / σ²)` -/
noncomputable def lifetime (d : RepairDynamics) : ℝ :=
  d.τ₀ * Real.exp (d.K * d.Δ ^ 2 / d.σ ^ 2)

/-- **Axiom 8 (Repair Margin):** `r = K - lambda_deg` -/
def repairMargin (d : RepairDynamics) : ℝ :=
  d.K - d.lambda_deg

/-- Failure condition: repair margin hits or drops below zero (`r ≤ 0`) -/
def isFailed (d : RepairDynamics) : Prop :=
  d.repairMargin ≤ 0

/-! ### 3. Proved Theorems on Persistence, Cost & The Repair Limit -/

/-- **Theorem 1 (Variance–Power Conservation Law):**
    The product of steady-state variance and repair power depends only on noise:
    `Var · P = σ⁴ / 4`, independent of stiffness `K`. -/
theorem variance_mul_power (d : RepairDynamics) :
    d.steadyVariance * d.repairPower = d.σ ^ 4 / 4 := by
  unfold steadyVariance repairPower
  have hK : d.K ≠ 0 := ne_of_gt d.K_pos
  field_simp [hK]
  ring

/-- **Theorem 2 (Log-Lifetime vs. Power Proportionality):**
    Logarithmic lifetime scales linearly with power expenditure:
    `ln(τ / τ₀) = (2 Δ² / σ⁴) · P`. -/
theorem log_lifetime_proportional_to_power (d : RepairDynamics) :
    Real.log (d.lifetime / d.τ₀) = (2 * d.Δ ^ 2 / d.σ ^ 4) * d.repairPower := by
  unfold lifetime repairPower
  have hτ₀ : d.τ₀ ≠ 0 := ne_of_gt d.τ₀_pos
  have hσ : d.σ ≠ 0 := ne_of_gt d.σ_pos
  rw [mul_div_cancel_left₀ _ hτ₀, Real.log_exp]
  field_simp [hσ]

/-- **Theorem 3 (Positive Landauer Floor):** Every active bit of correction costs strictly
    positive thermodynamic energy (`E_bit > 0`). -/
theorem landauerFloor_pos (d : RepairDynamics) : 0 < d.landauerFloor := by
  unfold landauerFloor
  exact mul_pos d.kB_T_pos (Real.log_pos (by norm_num))

/-- **Theorem 4 (Failure Criterion Equivalence):**
    A system enters failure (`r ≤ 0`) if and only if degradation matches or exceeds repair (`K ≤ lambda_deg`). -/
theorem failure_iff_stiffness_le_deg (d : RepairDynamics) :
    d.isFailed ↔ d.K ≤ d.lambda_deg := by
  unfold isFailed repairMargin
  exact sub_nonpos

/-- **Theorem 5 (The Repair Limit — Unbounded Power for Arbitrarily Tight Hold):**
    For any noise `σ > 0` and any target power ceiling `P_max`, choosing stiffness
    `K > 2 P_max / σ²` forces power expenditure `P > P_max`. Zero variance (`Var → 0`)
    and infinite lifetime (`τ → ∞`) require unbounded power (`P → ∞`). -/
theorem repair_limit_unbounded_power
    (σ : ℝ) (hσ : 0 < σ) (P_max : ℝ) :
    ∃ K : ℝ, 0 < K ∧ P_max < K * σ ^ 2 / 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  refine ⟨max 1 (2 * P_max / σ ^ 2 + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have h1 : 2 * P_max / σ ^ 2 + 1 ≤ max 1 (2 * P_max / σ ^ 2 + 1) := le_max_right _ _
  have h2 : 2 * P_max < (2 * P_max / σ ^ 2 + 1) * σ ^ 2 := by
    calc 2 * P_max = (2 * P_max / σ ^ 2) * σ ^ 2 := by field_simp [ne_of_gt hσ2]
    _ < (2 * P_max / σ ^ 2 + 1) * σ ^ 2 := by nlinarith
  have h3 : (2 * P_max / σ ^ 2 + 1) * σ ^ 2 ≤ max 1 (2 * P_max / σ ^ 2 + 1) * σ ^ 2 := by
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hσ2)
  linarith

end RepairDynamics

/-! ### 4. Information Bounds & Ashby's Requisite Variety (Axiom 10) -/

/-- **Axiom 10 (Information & Regulator Structure):**
    Encodes `I(M) ≤ I(S) < I(E)` and Ashby's Requisite Variety `H(outcome) ≥ H(disturbance) - H(regulator)`. -/
structure InformationHierarchy where
  infoModel : ℝ       -- I(M)
  infoSystem : ℝ      -- I(S)
  infoEnv : ℝ         -- I(E)
  model_le_system : infoModel ≤ infoSystem
  system_lt_env : infoSystem < infoEnv
  hDisturbance : ℝ    -- H(disturbance)
  hRegulator : ℝ      -- H(regulator)
  hOutcome : ℝ        -- H(outcome)
  ashby_bound : hOutcome ≥ hDisturbance - hRegulator

/-- **Theorem 6 (Strict Model–Environment Gap):**
    No internal model `M` can ever capture the full information of its environment `E`: `I(M) < I(E)`. -/
theorem model_strictly_less_than_env (ih : InformationHierarchy) :
    ih.infoModel < ih.infoEnv :=
  lt_of_le_of_lt ih.model_le_system ih.system_lt_env

/-- **Theorem 7 (Incompleteness of Regulation):**
    If the environment's disturbance entropy exceeds the regulator's variety (`H(disturbance) > H(regulator)`),
    residual outcome disorder is strictly positive (`H(outcome) > 0`). -/
theorem residual_disorder_pos (ih : InformationHierarchy)
    (h_overload : ih.hRegulator < ih.hDisturbance) :
    0 < ih.hOutcome := by
  have h1 : 0 < ih.hDisturbance - ih.hRegulator := sub_pos.mpr h_overload
  linarith [ih.ashby_bound]

end ESC.StateAxioms
