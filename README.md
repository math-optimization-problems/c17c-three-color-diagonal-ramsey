# Three-Color Diagonal Ramsey Numbers (`C_{17c}`)

- **Author**: G. Du
- **Target Constant**: `C_{17c} := lim_{k -> infty} R(k, k, k) ^ (1 / k)` (`teorth/optimizationproblems` `constants/17c.md`)

## Sub-packages

- `upper-bound-lean/`: Lean 4.36.0 + Mathlib `v4.36.0` formalization of the eventual upper bound `R(k, k, k) <= floor((383 / 20) ^ k)` (`383 / 20 = 19.15`, certified log-rate `H_3 = 2.9522 < log 19.15 ≈ 2.95230`). See [`upper-bound-lean/README.md`](upper-bound-lean/README.md).

## Verification

```bash
cd upper-bound-lean
lake exe cache get
lake build Challenge Solution
```

## AI Assistance

Prepared with AI assistance.

---

## License

MIT License. Copyright (c) 2026 G. Du. See `LICENSE` for details.
