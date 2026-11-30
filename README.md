# ESC-Lean

**Elevated Speculative Cosmology — Lean 4 Formalization**

Zero-`sorry` Lean 4 verification of the ESC constraint kernel, state axioms, repair dynamics, and unreduced Maxwell system.

Grounded in the principle that **reality is primary**: only constraints the universe supplies (matter, gravity, EM charge/spin, algebraic structure, thermodynamic repair costs) are used.

## Structure

```
ESC.lean                 # Umbrella import
ESC/
├── StateAxioms.lean     # Axioms 0–10 + Repair Limit theorems
├── Kernel.lean          # M₂(ℍ) ≃ Cl(1,3) constraint algebra
└── Maxwell.lean         # Unreduced Maxwell system + lossy reduction

docs/
└── The_Unnamed_Medium.md  # Historical report on trigger–medium separation
```

## Toolchain

- Lean 4.36.0
- Mathlib v4.36.0

## Status

- Formalizations claim zero `sorry`s.
- GitHub Actions CI runs `lake build` on every push to `main`.
- First successful local/CI build still needs verification (Mathlib version compatibility, possible import adjustments).
- Author: Dan A.W. Dumas (ORCID: 0009-0006-4934-5490)

## Build locally

```bash
git clone https://github.com/DanAWDumas/ESC-Lean.git
cd ESC-Lean
lake update
lake build
```

## License

To be determined (currently private research repository).
