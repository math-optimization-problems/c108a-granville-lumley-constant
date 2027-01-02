# A Lower Bound for the Granville–Lumley Constant (`C_108a`)

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) a rational lower bound on the Granville–Lumley primorial sieving constant $c_+ = \sigma^+(2)$ ([`teorth/optimizationproblems` entry `108a`](https://teorth.github.io/optimizationproblems/constants/108a.html)):

$$C_{108a} = c_+ = \sigma^+(2) = \limsup_{p \to \infty} \frac{M_{p\#}(p^2)}{\mu_{p\#}(p^2)} \ge \frac{10819963}{10000000} = 1.0819963.$$

## Contents

- [`lower-bound-lean/`](lower-bound-lean/) — Lower bound $C_{108a} \ge 10819963 / 10000000 = 1.0819963$ (`GranvilleLumley.c108a_lower_bound`, Comparator config `lower-bound-lean/comparator.json`).
- lower-bound-v2-lean/ — Refined two-band disjoint-CRT lower bound C_108a >= 54099837727421 / 50000000000000 = 1.08199675454842 in Lean 4.36.0 (GranvilleLumley.granville_lumley_c_plus_ge).

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for mathematical background, literature comparisons, proof architecture, scope, and verification instructions.

## Building

```bash
cd lower-bound-lean && lake exe cache get && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
