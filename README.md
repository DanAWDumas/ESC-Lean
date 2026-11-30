# ESC-Lean

**Elevated Speculative Cosmology — Lean 4 Formalization**

Zero-`sorry` Lean 4 verification of the ESC constraint kernel, state axioms, repair dynamics, and unreduced Maxwell system.

Grounded in the principle that **reality is primary**: only constraints the universe supplies (matter, gravity, EM charge/spin, algebraic structure, thermodynamic repair costs) are used.

## Structure

```
ESC/
├── StateAxioms.lean   # Axioms 0–10 + Repair Limit theorems
├── Kernel.lean        # M₂(ℍ) ≃ Cl(1,3) constraint algebra
└── Maxwell.lean       # Unreduced 20-equation Maxwell system

docs/
└── The_Unnamed_Medium.md  # Historical report on trigger–medium separation
```

## Status

- Formalizations claim zero `sorry`s and minimal custom axioms.
- Work in progress: packaging, Mathlib pinning, and independent build verification still needed.
- Author: Dan A.W. Dumas (ORCID: 0009-0006-4934-5490)

## Build (once lakefile is finalized)

```bash
lake update
lake build
```

## License

To be determined (currently private research repository).
