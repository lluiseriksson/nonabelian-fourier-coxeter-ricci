# Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bézout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Additivity, and the Kleinian SU(2)–SO(3) Dichotomy

[![CI](https://github.com/lluiseriksson/nonabelian-fourier-coxeter-ricci/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/nonabelian-fourier-coxeter-ricci/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Record:** [`ARR-2026-0Q3GXEYZ2G8W0991` v1](https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/)  
**License:** Code under MIT (`LICENSE`); manuscript under CC-BY-4.0.

## Overview

This repository provides the manuscript, vector figures, standalone zero-Mathlib (`Init`-only) Lean 4.36.0 formalization, and AST-audited zero-float Python verification suite for **ARR-2026-0Q3GXEYZ2G8W0991 v1**.

### Main Results
1. **Non-Abelian Fourier-to-Cocycle Law & Amenable Bézout Cocycle Rigidity (Theorem 3.1):** Exact zero-entanglement-gap law $\kappa_{\mathrm{BE}}^{(1)} = \kappa_{\mathrm{BE}}^{\mathrm{PPT}} = \kappa_{\mathrm{BE}}^{\mathrm{cb}} = \kappa_{\mathrm{Gram}}(K)$ on all finite and amenable groups (plus $\kappa_{\mathrm{BE}}^{\mathrm{sa}} = \kappa_{\mathrm{BE}}^{\mathrm{cb}}$ for central $\psi$), comultiplication transference $\Delta(\lambda_g) = \lambda_g \otimes \lambda_g$, and the unconditional amenable Bézout ceiling $\kappa_{\mathrm{BE}}^{\mathrm{cb}} > 0 \implies |b(G)| = [G : \ker(b)] \le 2^r$.
2. **Universal Exact Curvature of All Coxeter Groups & Free Groups (Theorem 4.1):** Five-line proof via the Bożejko–Januszkiewicz–Spatzier wall cocycle, hereditary box restriction, and comultiplication establishing $\mathrm{GE}_\Lambda^{\mathrm{cb}}(\min_{s\in S} w_s, \infty)$ for all symmetric Kubo–Ando means $\Lambda$ and $\mathrm{CMLSI} \ge 2\min_{s\in S} w_s$, saturated identically at $\min_{s\in S} w_s$ ($= 1$ for standard Coxeter length $\ell(w)$).
3. **Exact Diagonal Rank-2 Plane Additivity Law for All Finite Coxeter Groups (Theorem 5.1):** Complete closed-form proof that $\Omega_W^{-1} = \mathrm{diag}\!\bigl(1 + \sum_{P \in \mathcal{P}_2(\alpha)} \frac{2(k_P(\alpha)-1)(m_P-k_P(\alpha))}{m_P}\bigr)_{\alpha \in \Phi^+}$ for every finite Coxeter group $(W, S)$ — yielding $\frac{2\mathrm{ht}(\alpha)+1}{3}$ in $A_n = S_{n+1}$, peak $\frac{11}{3}$ in $W(D_4)$, and peak $\frac{20}{3}$ across all $1{,}152$ elements and $50$ rank-2 planes of $W(F_4)$.
4. **Crystallographic Order-5 Obstruction & Kleinian $\mathrm{SU}(2)$–$\mathrm{SO}(3)$–$\mathrm{O}(2)$ Dichotomy (Theorem 6.1):** Complete ADE classification in $\mathrm{SU}(2)$ ($Q_8 = \beta_4$ is the unique non-abelian survivor, $\kappa_{\mathrm{CM},\Lambda}^{\mathrm{cb}} = 1$, $\mathrm{CMLSI} \ge 2$; all $C_{n\ge 5}, 2D_{n\ge 3}, 2T, 2O, 2I$ collapse to $0$) contrasted with $\mathrm{SO}(3)$ revival ($A_4 \mapsto \frac{5}{3}$, $S_4 \mapsto \frac{7}{6}$) and icosahedral $A_5$ collapse via $C_5 \subset A_5$.

## Verification

- **Layer 1 (Lean 4.36.0, `Init`-only, algebraic cores):**
  ```bash
  lean -DwarningAsError=true lean/NonAbelianFourierCoxeterRicci.lean
  ```
  18/18 standalone theorems, `0 sorry`, `0 warnings`, `0 native_decide`, zero external dependencies.
- **Layer 2 (AST-audited zero-float Python, exact matrices & $\mathbb{Q}(\sqrt{5})$):**
  ```bash
  pytest -s tests/test_verify.py
  ```
  `AST_AUDIT: ZERO_FLOAT_AST_CLEAN`, 5/5 exact suites (`cert_1`..`cert_5`), deterministic `verify/c13_exact_certificate.json` with:
  ```text
  master_sha256: 92cfd4b67d541a78107043106d5e8d4439702155a041f2f1359227c66062a279
  ```
