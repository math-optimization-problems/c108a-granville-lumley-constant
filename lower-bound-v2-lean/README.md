# Lower Bound on the Granville–Lumley Constant ($C_{108a}$)

We formalize the following rational lower bound using Lean v4.36.0 and Mathlib v4.36.0:

$$
C_{108a} = c_+ = \sigma^+(2) = \limsup_{\substack{p \to \infty \\ p\text{ prime}}} \frac{M_{p\#}(p^2)}{\mu_{p\#}(p^2)} \ge \frac{54099837727421}{50000000000000} = 1.08199675454842.
$$

Here $p\# = \prod_{\ell \le p,\;\ell\text{ prime}} \ell$ is the primorial, $M_N(y) = \max_{x \in \mathbb{Z}} \#\{n \in [x, x+y] : \gcd(n, N) = 1\}$, and $\mu_N(y) = (y + 1)\,\varphi(N) / N$.

Formalizes in Lean a parameter-refined version of `[Pin2026-108a]`'s two-band disjoint-CRT construction, giving $1.08199675454842$ ($+8.42 \times 10^{-12}$ over `[Pin2026-108a]*`, $54099837727/50000000000 = 1.08199675454^*$, and $+4.64 \times 10^{-13}$ above Pinho's reported limit at $\theta_1 = 10059/25000$). The earlier progression from the classical unstarred bound $1.010123$ (`[Mai1985]`, `[CG1990]`, `[GL2023]`) to $1.08197$–$1.08199675454$ is due to `[Hoj2026]`, `[Col2026-108a]`, and `[Pin2026-108a]`. Both `[Pin2026-108a]` and this formalization are currently `unreviewed`.

## Main Result (`Challenge.lean` / `Solution.lean`)

- `GranvilleLumley.granville_lumley_c_plus_ge`: Proves `(54099837727421 : ℝ) / (50000000000000 : ℝ) ≤ granvilleLumleyCPlus`.

`Solution.lean` and all imported modules under `GranvilleLumley/` contain zero `sorry`. `Challenge.lean` retains one intentional `sorry` placeholder for Comparator checking (`comparator.json` configures Comparator checking against `Challenge` and `Solution`).

## Proof Architecture

The proof adapts the three-block / two-band disjoint-CRT prime partition of `[Pin2026-108a]` (building on `[Hoj2026]` and `[Col2026-108a]`), partitioning primes $\ell \le p$ into

$$
P_0 = (p^{\theta_1}, p], \qquad P_1 = (p^{\theta_3}, p^{\theta_1}], \qquad P_{\mathrm{free}} = (0, p^{\theta_3}]
$$

with rational exponents $\theta_1 = \frac{1807}{4491} \approx 0.40236028$, $A_1 = \frac{\theta_3}{\theta_1} = \frac{187}{546} \approx 0.34249084$, and $\theta_3 = \theta_1 A_1 = \frac{337909}{2452086} \approx 0.13780471$.

1. **`GranvilleLumley/CRTInterchange.lean`**: Proves the exact finite-prime three-block CRT sum-interchange lower bound `crt_two_band_finite_lower_bound`. Averaging shifts $X \equiv 0 \pmod{M_0}$, $X \equiv h \pmod{M_1}$ ($1 \le h \le p^2$), and $X \equiv r \pmod{M_{\mathrm{free}}}$ ($0 \le r < M_{\mathrm{free}}$) cancels $\varphi(M_{\mathrm{free}})/M_{\mathrm{free}}$ algebraically and lowers $M_{p\#}(p^2)/\mu_{p\#}(p^2)$ to a product of $(p^2/(p^2+1))$, the two band inverse Euler products $M_0/\varphi(M_0)$ and $M_1/\varphi(M_1)$, the Band 0 density minus $K_{\min}/p^2$, and the minimum Band 1 increment over $k \in (K_{\min}, p^2]$.
2. **`GranvilleLumley/MertensBand.lean`**: Proves Mertens' first and second asymptotic theorems on prime bands from Mathlib's Chebyshev bounds (`Nat.chebyshev`) via summation by parts, establishing `bandEulerInv_tendsto`: $\prod_{p^a < q \le p^b} (1 - 1/q)^{-1} \to b / a$ for $0 < a < b$ (giving $1/\theta_1$ for Band 0 and $1/A_1$ for Band 1).
3. **`GranvilleLumley/SelbergUpperBound.lean`**: Formalizes Selberg's sieve upper bound for coprime counts in arbitrary shifted intervals (`selberg_coprimeCount_le`) and derives `normalisedMax_isBoundedUnder`, supplying the `Filter.IsBoundedUnder` hypothesis required to pass from an eventual lower bound to `Filter.limsup`.
4. **`GranvilleLumley/VolterraComparison.lean`**: Formalizes the elementary Volterra delay-integral comparison principle (`bandDensity_comparison`). Expanding $\sum_{n \le x,\,\gcd(n, P(A, B))=1} \log n$ over prime divisors $q \le A$ and $q > B$ yields a discrete approximation to the band operator $(\mathrm{bandOp}\;A\;G)(u) = G(u) - G(\max(0, u-A)) + G(\max(0, u-1))$ (where $G = P.\mathrm{anti}$ approximates $\int_0^u P(t)\,dt$). Any Lipschitz sub-solution $P_{\mathrm{lo}}$ (satisfying $P_{\mathrm{lo}}(u) \le 1$ on $[0, A]$ and $u P_{\mathrm{lo}}(u) \le (\mathrm{bandOp}\;A\;P_{\mathrm{lo}}.\mathrm{anti})(u)$ on $[A, U]$) and super-solution $P_{\mathrm{hi}}$ sandwich `bandDensity` uniformly on $[A/2, U]$ up to any $\varepsilon > 0$. Also constructs `mkLinearLower` and `mkLinearUpper`, turning an approximate solution with uniform defect $\le \varepsilon$ into exact sub- and super-solutions with linear envelope shift $\pm (2\varepsilon / A^2) u$.
5. **`GranvilleLumley/VolterraCore.lean`, `VolterraData0S0..3.lean`, `VolterraData1S0..2.lean`, `VolterraCert0S0..3.lean`, `VolterraCert1S0..2.lean`, `VolterraCert.lean`**: Integer-scaled ($S = 2^{80}$) piecewise-polynomial tables and integer table checks by `decide +kernel`:
   - **Band 0** ($A_0 = 1807/4491$, $U_0 = 8983/4491$, $7{,}176$ active cells, degree $D_0 = 6$): $\varepsilon_0 \approx 1.137 \times 10^{-20}$.
   - **Band 1** ($A_1 = 187/546$, $U_{1,\max} = 2714/546$, $U_1 = 2/\theta_1 = 8982/1807$, $2{,}527$ active cells, degree $D_1 = 14$): $\varepsilon_1 \approx 1.105 \times 10^{-20}$, $E_1 = \frac{2\varepsilon_1}{A_1^2} U_1 \approx 9.361 \times 10^{-19}$.
6. **`GranvilleLumley/VolterraBridge.lean` and `Solution.lean`**: Bridges the verified integer tables into `VolterraProfile` instances (`band0_profile_cert`, `band1_profile_cert`), certifies the product inequality $\theta_1^{-1} g_{0,\mathrm{lo}} \cdot A_1^{-1}(2(p_1 - E_1) - (p_1 + E_1)) > 54099837727421 / 50000000000000$ (margin $\approx +6.884 \times 10^{-16}$, `certified_product_gt_target`), and combines all components in `Solution.lean` to prove `GranvilleLumley.granville_lumley_c_plus_ge`.

## Scope & Limitations

- `Challenge.lean` indexes `granvilleLumleyCPlus` over prime $p$ (`Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}`), matching `constants/108a.md`. Equivalence with the real sieving-limit formulation in `[GL2023]` is not formalized here.
- `Solution.lean` establishes an eventual lower bound for all sufficiently large $p \in \mathbb{N}$ (hence also a $\liminf$ lower bound along primes) and transfers it to $\limsup$ using Selberg's upper bound (`normalisedMax_isBoundedUnder`).
- The band-avoiding densities are bounded directly by certified piecewise-polynomial Volterra sub/super-solutions; no separate formalization of Dickman's $\rho$ or Buchstab's $\omega$ is included.

## References

- **[Mai1985]** H. Maier, *Primes in short intervals*, Michigan Math. J. **32** (1985), no. 2, 221–225, [doi:10.1307/mmj/1029003189](https://doi.org/10.1307/mmj/1029003189).
- **[CG1990]** A. Y. Cheer and D. A. Goldston, *A differential delay equation arising from the sieve of Eratosthenes*, Math. Comp. **55** (1990), no. 191, 129–141, [doi:10.1090/s0025-5718-1990-1023043-8](https://doi.org/10.1090/s0025-5718-1990-1023043-8).
- **[GL2023]** A. Granville and A. Lumley, *Primes in short intervals: heuristics and calculations*, Experimental Mathematics **32** (2023), 378–404, [doi:10.1080/10586458.2021.1927256](https://doi.org/10.1080/10586458.2021.1927256) ([arXiv:2009.05000](https://arxiv.org/abs/2009.05000)).
- **[Hoj2026]** T. Hojka, *Sieved intervals with extreme counts and the critical points of Buchstab's function*, preprint v2 (22 December 2026), [doi:10.5281/zenodo.25523519](https://doi.org/10.5281/zenodo.25523519).
- **[Col2026-108a]** T. Coleman, *Two-Anchor Disjoint-CRT Lower Bound for the Granville-Lumley Constant* ($C_{108a} \ge 108197291841/10^{11} = 1.08197291841^*$, 26 December 2026, [GitHub commit `c1f52aa`](https://github.com/c1theo/c108a-granville-lumley-certificate/tree/c1f52aa0649c7401c3074b73faaf47cb963d83ea)).
- **[Pin2026-108a]** R. Pinho, *Two-Band Disjoint-CRT Lower Bound for the Granville-Lumley Constant* ($C_{108a} \ge 54099837727/50000000000 = 1.08199675454^*$, 26 December 2026, [GitHub commit `b705ff9`](https://github.com/rpinho/c108a-granville-lumley/tree/b705ff9f725258c77a0d5bf8181d7712dcd837af)).
- **[TaoOpt-108a]** D. Davis, P. Ivanisvili, T. Tao, and contributors, *Optimization Constants in Mathematics — Constant 108a*, [teorth.github.io/optimizationproblems/constants/108a.html](https://teorth.github.io/optimizationproblems/constants/108a.html).

## Building & Verification

Run from `lower-bound-lean/`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

Building `Challenge.lean` emits one expected `sorry` warning for its Comparator placeholder (`Solution.lean` does not import `Challenge.lean`). `GranvilleLumley.granville_lumley_c_plus_ge` depends only on `propext`, `Classical.choice`, and `Quot.sound` (verifiable via `#print axioms` and external Comparator checking with `comparator.json`).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
