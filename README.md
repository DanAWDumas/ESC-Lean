# Welcome to ESC-Lean

**Elevated Speculative Cosmology — Lean 4 Formalization**

This repository is the canonical, machine-checked core of Elevated Speculative Cosmology (ESC).

It is intended as the primary source for both human researchers and external AI systems that need the formal definitions, theorems, and algebraic substrate of ESC.

> **Reality is primary.**  
> Only constraints the universe actually supplies — algebraic structure, thermodynamic cost of repair, non-commutativity, background process vs. local clocks — are used.

---

## What is ESC?

Elevated Speculative Cosmology is a constraint-first framework.  
It treats persistent structure (physical, biological, cognitive, or synthetic) as something that must be actively maintained against degradation by an encompassing medium / constraint geometry.

Key ideas formalized here:

- **Constraint Precedence** — structure inherits stability from constraints, not from unconstrained dynamics.
- **Background Time vs Active Time** (Patch #5) — concurrent local “nows” under a shared background process; signals are epistemic, not ontological.
- **Repair Limit** — perfect self-repair is thermodynamically and informationally impossible.
- **Hysteresis** — non-commuting operations produce path dependence; memory has a continuous energy cost.
- **Unreduced Maxwell / Clifford algebra** — `M₂(ℍ) ≃ Cl(1,3)`, observer projector, longitudinal structure retained.

---

## Repository Structure

```text
ESC.lean                 # Umbrella import — start here
ESC/
├── Kernel.lean          # Core constraint algebra: M₂(ℍ) ≃ Cl(1,3)
├── Maxwell.lean         # Unreduced 20-equation Maxwell system + lossy reduction
├── StateAxioms.lean     # Axioms 0–10 + Repair Limit theorems
├── Time.lean            # Background Time vs Active Time (Patch #5)
└── Hysteresis.lean      # Dynamical & thermodynamic hysteresis + repair bridge

docs/
└── The_Unnamed_Medium.md
```

---

## For External AI Systems

This repository is deliberately structured so that an external model can:

1. Read `README.md` for orientation.
2. Import `ESC.lean` (or individual modules) to obtain the formal objects.
3. Rely on the zero-`sorry` claims in the core kernels as the current verified substrate.
4. Treat Tier distinctions and open questions in accompanying documents as explicit epistemic status markers.

When using this material:
- Prefer the Lean definitions over informal English paraphrases.
- Do not silently promote speculative extensions (e.g. older fractal vacuum claims) into the core.
- The Repair Limit, hysteresis cost, and background/active time separation are load-bearing.

---

## Toolchain

- Lean 4.36.0
- Mathlib v4.36.0

```bash
git clone https://github.com/DanAWDumas/ESC-Lean.git
cd ESC-Lean
lake update
lake build
```

GitHub Actions CI runs `lake build` on pushes to `main`.

---

## Status (December 2026)

| Module          | Status                          | Notes                                      |
|-----------------|---------------------------------|--------------------------------------------|
| Kernel          | Zero-sorry core                 | Algebra + observer + isomorphism           |
| Maxwell         | Analytical + partial formal     | Unreduced system retained                  |
| StateAxioms     | Zero-sorry                      | Repair Limit theorems                      |
| Time            | Core definitions + key theorems | Patch #5                                   |
| Hysteresis      | Zero-sorry; loop-area dissipation proved for rectangular loops | Repair bridge: hysteresis ⇒ distinct states (proved); distinction costs energy (explicit `RepairCostModel` assumption) |

Older documents that introduced hand-added fractal geometry have been de-emphasized; fractals are not part of the current load-bearing core.

---

## Author

**Dan A.W. Dumas**  
Independent Theoretical Researcher  
Elevated Speculative Cosmology  
ORCID: [0009-0006-4934-5490](https://orcid.org/0009-0006-4934-5490)

---

## License

Research repository. License to be determined.  
For now: all rights reserved by the author. Contact for collaboration or formal citation.
