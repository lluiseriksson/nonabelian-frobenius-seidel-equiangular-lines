# Non-Abelian & Unsolvable Frobenius-Group Equiangular Lines ($S_3, S_4, S_5, S_6$), Universal Seidel Higher-Trace Tower & Beyond-Rayleigh Cubic-Lattice Obstructions

[![Verify Pure-Z/Q/F_q Python & Lean 4.36.0](https://github.com/lluiseriksson/nonabelian-frobenius-seidel-equiangular-lines/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/nonabelian-frobenius-seidel-equiangular-lines/actions/workflows/ci.yml)

Companion exact verification repository (pure-$\mathbb{Z}/\mathbb{Q}/\mathbb{F}_q[y]$ AST-audited verifier, `6/6` adversarial `pytest`, `23` standalone Mathlib-free Lean 4.36.0 theorems) for:

> **Beyond Kronecker–Weber and Second Moments: Non-Abelian & Unsolvable Frobenius-Group Equiangular Line Hierarchies ($\mathrm{Gal} \cong S_3, S_4, S_5, S_6$), the Universal Seidel Higher-Trace Congruence Tower, and Cubic-Lattice Obstructions Beyond the Galois–Rayleigh Sandwich**
> Lluis Eriksson (2026)

## Reproduce Everything

```bash
python scripts/verify_nonabelian_seidel.py
pytest -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
