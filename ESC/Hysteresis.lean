import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ESC Kernel Extension: Dynamical & Thermodynamic Hysteresis

Formalizes the irreversible nature of the ESC constraint geometry.
If operations do not commute (algebraic hysteresis), the system is path-dependent.
Path-dependence requires continuous energy to prevent the state from collapsing back
into the Hi-Z medium (thermodynamic hysteresis).

Author: Dan A.W. Dumas (Elevated Speculative Cosmology)
-/

noncomputable section
namespace ESC.Hysteresis

/-! ### 1. Dynamical Hysteresis (Path Dependence) -/

/-- A system with an internal state `S` and an external constraint input `ℝ`. -/
structure DynamicalSystem where
  State : Type
  update : State → ℝ → State
  -- The state depends on the *sequence* of inputs, not just the current input.

/-- **Theorem 1 (Order Dependence):**
For a system to exhibit hysteresis, there must exist at least two inputs `a` and `b`
such that applying `a` then `b` yields a different state than applying `b` then `a`. -/
def IsHysteretic (sys : DynamicalSystem) : Prop :=
  ∃ (s : sys.State) (a b : ℝ),
    sys.update (sys.update s a) b ≠ sys.update (sys.update s b) a

/-- A concrete example: a non-linear system where the update function multiplies
the current state by the input (plus a constant to prevent trivial zero states). -/
def multSystem : DynamicalSystem where
  State := ℝ
  update := fun s u => s * u + 1

/-- **Theorem 2:** `multSystem` exhibits dynamical hysteresis. -/
theorem multSystem_is_hysteretic : IsHysteretic multSystem := by
  use (0 : ℝ), 2, 3
  dsimp [multSystem]
  -- update (update 0 2) 3 = (0*2+1)*3+1 = 4
  -- update (update 0 3) 2 = (0*3+1)*2+1 = 3
  norm_num

/-! ### 2. Thermodynamic Hysteresis (The Area of the Loop) -/

/-- The state of a thermodynamic system in a cycle. -/
structure ThermoState where
  x : ℝ -- The internal constraint coordinate (e.g., strain)
  u : ℝ -- The external field (e.g., stress)

/-- A thermodynamic path is a sequence of states. -/
def Path := List ThermoState

/-- Work done on the system: W = ∫ u dx. For discrete steps, W = Σ u_i Δx_i. -/
def work (p : Path) : ℝ :=
  match p with
  | [] => 0
  | [_] => 0
  | s1 :: s2 :: rest =>
      (s2.u * (s2.x - s1.x)) + work (s2 :: rest)

/-- Internal energy function U(x, u). -/
def internalEnergy (s : ThermoState) : ℝ :=
  (s.x^2) / 2

/-- Final state of the nonempty path `s :: rest`. -/
def lastState : ThermoState → List ThermoState → ThermoState
  | s, [] => s
  | _, t :: r => lastState t r

/-- Energy dissipated along the nonempty path `s :: rest`: work done on the
system minus the change in stored internal energy (first-law bookkeeping). -/
def dissipated (s : ThermoState) (rest : List ThermoState) : ℝ :=
  work (s :: rest) - (internalEnergy (lastState s rest) - internalEnergy s)

/-- On a closed cycle (the path returns to its starting state) no energy is
stored, so everything done as work is dissipated. -/
theorem dissipated_eq_work_of_closed (s : ThermoState) (rest : List ThermoState)
    (h_closed : lastState s rest = s) :
    dissipated s rest = work (s :: rest) := by
  unfold dissipated
  rw [h_closed]
  ring

/-- Under a constant field `c`, work depends only on the endpoints:
`W = c · (x_final - x_initial)`. -/
theorem work_const_stress (c : ℝ) (s : ThermoState) (rest : List ThermoState)
    (h : ∀ t ∈ rest, t.u = c) :
    work (s :: rest) = c * ((lastState s rest).x - s.x) := by
  induction rest generalizing s with
  | nil => simp [work, lastState]
  | cons t r ih =>
    have ht : t.u = c := h t (by simp)
    have hr : ∀ t' ∈ r, t'.u = c := fun t' ht' => h t' (by simp [ht'])
    simp only [work, lastState]
    rw [ih t hr, ht]
    ring

/-- **No gap, no dissipation:** a closed cycle under a single constant field
does zero net work. Dissipation needs loading and unloading to happen at
different field values. -/
theorem closed_cycle_const_stress_no_work (c : ℝ) (s : ThermoState)
    (rest : List ThermoState) (h : ∀ t ∈ rest, t.u = c)
    (h_closed : (lastState s rest).x = s.x) :
    work (s :: rest) = 0 := by
  rw [work_const_stress c s rest h, h_closed]
  ring

/-- A rectangular hysteresis loop: load from `x₀` to `x₁` at field `uHi`,
then unload back to `x₀` at field `uLo`. -/
def rectLoop (x₀ x₁ uLo uHi : ℝ) : Path :=
  [⟨x₀, uLo⟩, ⟨x₁, uHi⟩, ⟨x₀, uLo⟩]

/-- The rectangular loop is closed. -/
theorem rectLoop_closed (x₀ x₁ uLo uHi : ℝ) :
    List.head? (rectLoop x₀ x₁ uLo uHi) = List.getLast? (rectLoop x₀ x₁ uLo uHi) := by
  first
  | rfl
  | simp [rectLoop]

/-- Net work around the rectangular loop equals the loop's area. -/
theorem rectLoop_work (x₀ x₁ uLo uHi : ℝ) :
    work (rectLoop x₀ x₁ uLo uHi) = (uHi - uLo) * (x₁ - x₀) := by
  simp only [rectLoop, work]
  ring

/-- **Theorem 3 (Energy Dissipation in a Cycle):** if loading happens at a
strictly higher field than unloading (`uLo < uHi`) over a nonzero amplitude
(`x₀ < x₁`), the closed cycle dissipates strictly positive energy, equal to
the loop area `(uHi - uLo)(x₁ - x₀)`.

Both hypotheses are necessary: with `uLo = uHi` the dissipation is zero
(`closed_cycle_const_stress_no_work`), and with `x₀ = x₁` the loop has no area.

Scope: proved for the rectangular loop. A general statement for arbitrary
closed paths would need a hypothesis on how the field differs between
loading and unloading branches; that remains future work. -/
theorem thermodynamic_hysteresis_dissipates_energy
    (x₀ x₁ uLo uHi : ℝ) (h_gap : uLo < uHi) (h_amp : x₀ < x₁) :
    0 < dissipated ⟨x₀, uLo⟩ [⟨x₁, uHi⟩, ⟨x₀, uLo⟩] := by
  rw [dissipated_eq_work_of_closed ⟨x₀, uLo⟩ [⟨x₁, uHi⟩, ⟨x₀, uLo⟩] rfl]
  have hw := rectLoop_work x₀ x₁ uLo uHi
  have hpos : 0 < (uHi - uLo) * (x₁ - x₀) :=
    mul_pos (sub_pos.mpr h_gap) (sub_pos.mpr h_amp)
  rw [← hw] at hpos
  exact hpos

/-! ### 3. The ESC Bridge: Hysteresis and The Repair Limit -/

/-- **Hysteresis requires memory:** an order-dependent system has at least
two distinguishable states (it must store which order the inputs came in). -/
theorem IsHysteretic.nontrivial {sys : DynamicalSystem} (h : IsHysteretic sys) :
    Nontrivial sys.State := by
  unfold IsHysteretic at h
  obtain ⟨_, _, _, hne⟩ := h
  exact ⟨⟨_, _, hne⟩⟩

/-- The ESC Repair Power required to maintain a state against the Hi-Z background. -/
def repairPower (K sigma : ℝ) : ℝ :=
  (1 / 2) * K * (sigma ^ 2)

/-- Repair power is strictly positive for positive stiffness and noise. -/
theorem repairPower_pos (K sigma : ℝ) (hK : 0 < K) (hσ : 0 < sigma) :
    0 < repairPower K sigma := by
  unfold repairPower
  exact mul_pos (mul_pos (by norm_num) hK) (pow_pos hσ 2)

/-- **Modeling assumption (explicit, not derived):** holding two distinct
states apart against the background costs strictly positive power. This is
the Landauer / Repair-Limit premise of ESC. It is a hypothesis, not a theorem,
so every result that depends on it carries it visibly in its signature. -/
structure RepairCostModel (S : Type) where
  holdCost : S → S → ℝ
  holdCost_pos : ∀ s₁ s₂ : S, s₁ ≠ s₂ → 0 < holdCost s₁ s₂

/-- The Ornstein–Uhlenbeck repair power `½Kσ²` (with `K, σ > 0`) is one
instance of the cost model, so the assumption is satisfiable. -/
def ouCostModel (S : Type) (K sigma : ℝ) (hK : 0 < K) (hσ : 0 < sigma) :
    RepairCostModel S where
  holdCost := fun _ _ => repairPower K sigma
  holdCost_pos := fun _ _ _ => repairPower_pos K sigma hK hσ

/-- **Theorem 4 (Hysteresis Requires Continuous Repair):** under any repair
cost model, a hysteretic system contains a pair of distinct states whose
separation costs strictly positive power to maintain.

What is proved: hysteresis ⇒ a real distinction exists. What is assumed:
that maintaining a distinction costs energy (`RepairCostModel`). The physical
claim is exactly as strong as that assumption. -/
theorem hysteresis_requires_repair (sys : DynamicalSystem) (h_hyst : IsHysteretic sys)
    (model : RepairCostModel sys.State) :
    ∃ s₁ s₂ : sys.State, s₁ ≠ s₂ ∧ 0 < model.holdCost s₁ s₂ := by
  unfold IsHysteretic at h_hyst
  obtain ⟨_, _, _, hne⟩ := h_hyst
  exact ⟨_, _, hne, model.holdCost_pos _ _ hne⟩

/-- `multSystem` needs repair under the OU cost model: a concrete end-to-end
instance of Theorem 4. -/
example : ∃ s₁ s₂ : multSystem.State, s₁ ≠ s₂ ∧
    0 < (ouCostModel multSystem.State 1 1 one_pos one_pos).holdCost s₁ s₂ :=
  hysteresis_requires_repair multSystem multSystem_is_hysteretic _

end ESC.Hysteresis
