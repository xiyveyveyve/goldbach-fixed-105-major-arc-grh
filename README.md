# Fixed-105 Major-Arc Upper Bound on $D_*$ (Lean 4 / GRH)

Formal Lean 4 (`leanprover/lean4:v4.36.0`) proof of task **`L-goldbach-cut-ecc49321b47da9fbbe2a2b95`** (`Conjectures.Cuts.Taskecc49321b47da9fbbe2a2b95`) from the [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) project, verified and accepted onto upstream `main` under the pinned GRH package `Main`.

- **Upstream Accepted Commit**: [`23bf681cc35a73951b23e4b2a6fa753f536b5881`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/23bf681cc35a73951b23e4b2a6fa753f536b5881)
- **Verification Run ID**: `1796058596145341` (`ACCEPTED`, clean-room Lean verification)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (`0` `sorry`)

> **Scope & Conditionality**: This is a **conditional** formalization assuming GRH via the upstream pinned `Main` module (`riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`). It proves the major-arc upper bound branch under `L-goldbach-finite-minor-fixed-105-dstar` in the `finite-rfc-third` route.

---

## Theorem Statement

Let $e(x) = e^{2\pi i x}$, $S_n(\alpha) = \sum_{k=1}^n \Lambda(k)\,e(k\alpha)$, and define the fixed-$105$ major arcs
$$\mathfrak{M}_{105}(n) = \left\{ t \in \mathbb{R} : \exists\, 1 \le q \le 105,\; 0 \le a < q,\; \gcd(a,q)=1,\; z \in \mathbb{Z},\; \left|t - \left(\frac{a}{q}+z\right)\right| \le \frac{105}{qn} \right\}.$$

For every $n \in D_* = \{ n \in \mathbb{N} : 4 \times 10^{18} < n < \exp(\exp(19/5)),\; 30 \mid n \}$:
$$\operatorname{Re}\int_{[0,1] \cap \mathfrak{M}_{105}(n)} S_n(t)^2 e(-nt)\,dt \;\le\; \sum_{q=1}^{105} \sum_{\substack{0 \le a < q \\ (a,q)=1}} \operatorname{Re}\int_{-h_q}^{h_q} \left(\frac{\mu(q)}{\varphi(q)} \sum_{k=1}^n e(k\beta)\right)^2 e\!\left(-n\left(\frac{a}{q}+\beta\right)\right) d\beta + \frac{33}{20}n,$$
where $h_q = \frac{105}{qn}$.

---

## Proof Architecture

1. **Major-Arc Geometry** (`src/Fixed105ArcGeometry.lean`):
   - Farey disjointness of arcs for $1 \le q \le 105$ on $n > 4 \times 10^{18}$.
   - Gluing the $q=1$ half-arcs at $0$ and $1$ by $1$-periodicity and changing variables $\alpha = a/q + \beta$.
2. **Model Energy Bound** (`src/Fixed105ModelEnergy.lean`):
   - Full-period Parseval identity bounding $\int_{-h_q}^{h_q} \left|\sum_{k=1}^n e(k\beta)\right|^2 d\beta \le n$.
   - Explicit rational verification $\sum_{q=1}^{105} \frac{\mu(q)^2}{\varphi(q)} < 6$, giving total model energy $V \le 6n$.
3. **Approximation Energy under GRH** (`src/Task9e04cd08156dd8dd0d687232.lean` & inlined in `Taskecc49321b47da9fbbe2a2b95.lean`):
   - `hLargePsi_of_Main`: For all $1 \le q \le 105$, $\gcd(a,q)=1$, and $m \ge 10^{15}$, proves $|\psi(m;q,a) - m/\varphi(q)| \le \frac{m}{2\cdot 10^5}$ using:
     - $q = 1$: `RhSchoenfeldPsi` fed by `Main.riemannZeta_eq_zero_re`.
     - $q = 2$: `RhSchoenfeldPsi` + `FiniteFixedNonunitMangoldt`.
     - $3 \le q \le 105$: `GmUnsmoothPsiAp` fed by `Main.LFunction_ne_zero_of_half_lt_re`.
   - Three-range Abel summation ($m < 10^{15}$ trivial log bound, $10^{15} \le m \le n$ with `sum_range_nat_half_le`) and reduced additive Parseval (`FiniteMajorPhaseReducedParseval`) bound the window approximation energy $U \le n/10$.
4. **Assembly**: Combines the three bounds via upstream cut theorem `Conjectures.Cuts.Cut58ca4ad8fdff53030ef36c23`.

---

## Files

- [`lean/Conjectures/Cuts/Taskecc49321b47da9fbbe2a2b95.lean`](lean/Conjectures/Cuts/Taskecc49321b47da9fbbe2a2b95.lean) — Self-contained single-file proof accepted into `CGandGameEngineLearner/goldbach-proofs` (`23bf681cc`).
- [`src/Fixed105ArcGeometry.lean`](src/Fixed105ArcGeometry.lean) — Standalone arc geometry module.
- [`src/Fixed105ModelEnergy.lean`](src/Fixed105ModelEnergy.lean) — Standalone model energy module.
- [`src/Task9e04cd08156dd8dd0d687232.lean`](src/Task9e04cd08156dd8dd0d687232.lean) — Standalone approximation energy proof ($U \le n/10$) under `Main`.

---

## Reproducing Verification

The proof compiles against [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`leanprover/lean4:v4.36.0`) at commit `23bf681cc35a73951b23e4b2a6fa753f536b5881` (importing `Mathlib`, pinned GRH `Main`, and upstream `Conjectures.*` lemmas):

```bash
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
cd goldbach-proofs
git checkout 23bf681cc35a73951b23e4b2a6fa753f536b5881
cd lean
lake exe cache get
lake build Conjectures.Cuts.Taskecc49321b47da9fbbe2a2b95
```

## License

Licensed under the [Apache License 2.0](LICENSE), matching upstream `CGandGameEngineLearner/goldbach-proofs`.
