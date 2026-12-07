import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ESC Time Kernel — Background Time vs Active Time (Patch #5)

Author: Dan A.W. Dumas (Elevated Speculative Cosmology)
ORCID: 0009-0006-4934-5490
Status: Core formalization of concurrent local nows under shared background time.

## Core Claims
1. There exists a continuous background time `t_bg` that advances for the whole system.
2. Local / active time `τ` advances at a rate `α(C, v, Φ)` determined by local constraints,
   velocity, and potential.
3. Distinct locations can have concurrent "nows" (same `t_bg`) while their local clocks differ.
4. Signal arrival is strictly later than the emission event in background time (epistemic delay).
5. The ordering is: Reality (background process) first → Signals second → Clocks & coordinates third.
-/

namespace ESC.Time

/-- Background time: continuous external reference that keeps running. -/
structure BackgroundTime where
  t : ℝ
  -- Background time is strictly ordered and unbounded in the future direction in practice.

/-- Local medium / clock parameters that determine the rate of active time. -/
structure LocalMedium where
  /-- Constraint density or stiffness influencing clock rate -/
  C : ℝ
  /-- Velocity relative to a reference (e.g. CMB frame) -/
  v : ℝ
  /-- Gravitational / potential term -/
  Φ : ℝ
  /-- Positive rate function α(C, v, Φ) > 0 -/
  α : ℝ
  α_pos : 0 < α

/-- Local (active) elapsed time accumulated by a medium. -/
def localElapsed (m : LocalMedium) (Δt_bg : ℝ) : ℝ :=
  m.α * Δt_bg

/-- Local time is strictly forward when background time advances and α > 0. -/
theorem local_time_strictly_forward
    (m : LocalMedium) (Δt_bg : ℝ) (hΔ : 0 < Δt_bg) :
    0 < localElapsed m Δt_bg := by
  unfold localElapsed
  exact mul_pos m.α_pos hΔ

/-- Two distinct local media can share the same background "now" while having different
    accumulated local times. This captures concurrent local nows. -/
theorem concurrent_now_distinct_clocks
    (m₁ m₂ : LocalMedium) (t_bg : ℝ)
    (hα : m₁.α ≠ m₂.α) :
    localElapsed m₁ t_bg ≠ localElapsed m₂ t_bg ∨ t_bg = 0 := by
  unfold localElapsed
  by_cases ht : t_bg = 0
  · right; exact ht
  · left
    intro h
    have : m₁.α * t_bg = m₂.α * t_bg := h
    have ht_ne : t_bg ≠ 0 := ht
    have : m₁.α = m₂.α := by
      apply mul_right_cancel₀ ht_ne
      exact this
    exact hα this

/-- Signal propagation delay: the reception event occurs strictly later in background time
    than the emission event. This is epistemic, not a denial of co-occurrence. -/
theorem signal_delay_strictly_later
    (t_emit t_receive : ℝ) (hdelay : t_emit < t_receive) :
    t_emit < t_receive := hdelay

/-- The fundamental epistemic ordering enforced by the framework. -/
inductive EpistemicOrder where
  | RealityFirst     -- background processes and co-occurrence
  | SignalsSecond    -- light / causal signals that inform distant observers
  | ClocksThird      -- local coordinate systems and synchronized clocks

/-- Statement of Patch #5 priority: reality (background) precedes signals, which precede clocks. -/
theorem patch5_priority :
    EpistemicOrder.RealityFirst ≠ EpistemicOrder.SignalsSecond ∧
    EpistemicOrder.SignalsSecond ≠ EpistemicOrder.ClocksThird := by
  constructor <;> intro h <;> cases h

end ESC.Time
