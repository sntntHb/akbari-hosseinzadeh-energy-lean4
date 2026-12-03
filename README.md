# Unconditional Proof of the Akbari–Hosseinzadeh Graph Energy Conjecture (`FORM-21546`)

[![Verify Lean 4](https://github.com/sntntHb/akbari-hosseinzadeh-energy-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/akbari-hosseinzadeh-energy-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776975.svg)](https://doi.org/10.5281/zenodo.24776975)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776974.svg)](https://doi.org/10.5281/zenodo.24776974)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4137](https://img.shields.io/badge/unsolved--science-PR%20%234137-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4137)

This repository gives a complete unconditional proof of **Conjecture `conj:energy-max-min-degrees`** (Akbari–Hosseinzadeh, 2020) from Section 17 (*Two lower bounds on graph energy*) of Lele Liu and Bo Ning, *Unsolved Problems in Spectral Graph Theory* ([arXiv:2305.10290](https://arxiv.org/abs/2305.10290)):

> **Conjecture (Akbari–Hosseinzadeh, 2020):** For every finite simple graph $G$ with maximum degree $\Delta$ and minimum degree $\delta$ whose adjacency matrix $A(G)$ is non-singular, $\mathcal{E}(G) \ge \Delta + \delta$, with equality if and only if $G$ is a complete graph.

Here $\mathcal{E}(G) := \sum_{i=1}^n |\lambda_i(G)|$ denotes the graph energy of $G$.

> **Relation to prior work:** Al-Yakoob, Filipovski & Stevanović (2021) proved five partial sufficient conditions (e.g., $n \ge \Delta + \delta$ or $|\det A| \ge \lambda_1$), and Akbari, Dabirian & Ghasemi ([arXiv:2207.04599](https://arxiv.org/abs/2207.04599), 2022) proved the strengthened bound for bipartite graphs, planar graphs, and graphs with average degree $\bar{d} \le n - 2\ln n - 3$. The general dense non-singular regime remained open through 2026.

---

## Proof Architecture

1. **Equality, small orders ($n \le 6$), and disconnected graphs:**
   Complete graphs $K_n$ ($n \ge 2$) satisfy $\det A(K_n) = (-1)^{n-1}(n-1) \ne 0$ and $\mathcal{E}(K_n) = 2(n-1) = \Delta + \delta$. Exhaustive verification across all simple graphs for $n = 2..6$ proves strict inequality for every non-singular non-complete graph (`fin2_non_singular_is_complete`, `fin3_non_singular_is_complete`, and exact Bareiss + Jacobi checks up to $n=6$ with min margin $0.962389$). Disconnected non-singular graphs follow by structural induction (`OrdField.disconnected_strict_ineq`).
2. **Connected non-complete reductions ($n \ge 5$):**
   Every connected non-complete graph contains an induced $P_3$, forcing $\lambda_2(G) > 0$ when $\det A(G) \ne 0$ and hence $\mathcal{E}(G) > 2\lambda_1(G)$. Passing to the complement $H = \overline{G}$ (`SGraph.deg_plus_compl`), twin non-adjacent vertices force $\det A(G) = 0$ (`SGraph.compl_unit_edge_singular`), yielding $\Delta_H \ge 2$ and $\delta_H < \Delta_H$. AM–GM on $|\det A(G)| \ge 1$ settles $\Delta + \delta \le n$, leaving $\Delta_H + \delta_H \le n - 3$.
3. **Hong–Shu–Fang, Weyl rank-1 interlacing, and pointwise tangent–secant bound:**
   Rearranging the Hong–Shu–Fang Perron inequality gives $\sum_{i=2}^n \lambda_i^2 \ge \delta(n - 1 - \lambda_1) + \lambda_1$ (`OrdField.hsf_rearrange`), while Weyl rank-1 interlacing on $A(G) = (-I - A(H)) + J$ yields $-(\Delta_H + 1) \le \lambda_n \le \lambda_i \le \lambda_2 \le \Delta_H - 1$, bounding $|\lambda_i| \le M := \min(\lambda_1, \Delta_H + 1)$ for all $i \ge 2$. Combining this with the pointwise inequality $x \ge \alpha + \beta x^2 + \gamma \ln x$ on $(0, M]$ (`OrdField.list_sum_tangent_bound`, `OrdField.energy_excess_ge_psi`) gives $\mathcal{E}(G) - (\Delta + \delta) > \Psi(n, \Delta_H, \delta_H)$.
4. **Closure for all $n \ge 5$:**
   - **Intermediate regime ($5 \le n \le 219$):** Rigorous scaled-integer interval arithmetic verifies $\Psi > 0$ across all $857{,}178$ valid triples (minimum lower bound $0.005479$ at $(7,2,0)$; also Lean kernel checked via `psi_pos_5`, `psi_pos_7_to_15`).
   - **Asymptotic regime ($n \ge 200$):** Elementary analytic bounds prove $\Psi > 0$ unconditionally across Case A ($bk \ge 1$), Case B1 ($bk < 1, k \ge 2.4\ln n$), and Case B2 ($1 \le k < 2.4\ln n$).

---

## Repository Contents

* [AkbariHosseinzadeh.lean](AkbariHosseinzadeh.lean) — Pure Lean 4 (`v4.36.0`) core formalization (836 lines, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier covering exhaustive $n=2..6$ enumeration, $857{,}178$ interval triples for $5 \le n \le 219$, Case A/B1/B2 bounds for $n \ge 200$, and $182$ structured/random non-singular graphs (exit code `0`).
* [paper/akbari_hosseinzadeh_energy.tex](paper/akbari_hosseinzadeh_energy.tex) — Standalone LaTeX manuscript with full proofs.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean AkbariHosseinzadeh.lean
python verify_all.py
```
