# All-Dimension Indefinite-Hermitian Trace Inequalities for the Refined BMV Conjecture

**Unconditional Resolution of Open Cases $E_{3,4}$, $E_{4,4}$, $L_{3,4}$, $L_{4,3}$, and $L_{4,4}$ via Weighted Matrix-Trace Sum-of-Squares**

Companion code, exact-$\mathbb{Q}$ certificates, AST-audited zero-float verifier, standalone `Init`-only Lean 4.36.0 formalization (`0 sorryAx`, `0 Lean.ofReduceBool`, `-DwarningAsError=true`), and camera-ready manuscript (`paper.pdf`).

## Main Results
1. **Even-$m$ Weighted Matrix-Trace SOS Principle & Indefinite-Hermitian Strengthening ($E_{n,2k}^{\mathrm{Herm}}$):** Proves $E_{n,2}^{\mathrm{Herm}}$ ($\forall n,d\ge 1$), $E_{1,2k}^{\mathrm{Herm}}$ ($\forall k,d\ge 1$), and exhibits an explicit $2\times 2$ integer counterexample proving $E_{3,3}^{\mathrm{Herm}}$ fails for odd $m=3$.
2. **Unconditional All-Dimension ($d\ge 1$) Resolution of Open Hägele Conjectures $E_{3,4}^{\mathrm{Herm}}, E_{4,4}^{\mathrm{Herm}}$ (and $E_{1,4}^{\mathrm{Herm}}, E_{2,4}^{\mathrm{Herm}}$):** Resolves **Open Quantum Problem #40** $L_{3,4}, L_{4,3}, L_{4,4}$ unconditionally for **every dimension $d\ge 1$** (including $d=3$, where $(4,4)$ was the first open case in Hägele, `arXiv:2611.00129`).
3. **Odd-$m$ Schur-Slice Reduction, $E_{1,3}$, and Aronszajn Complex-Extension Obstruction for $E_{3,3}$:** One-line proof of $E_{1,3}$ ($\forall d\ge 1, B\succeq 0$), exact rational kernel decomposition of $30\Delta_{3,3}$ with exact $z\to 0^+$ Bochner positivity, and an elementary Cauchy–Taylor obstruction on $D(2,9/4)$ ruling out any complex right-half-plane RKHS proof for $Q_1^{\mathrm{d1\_5}}$.

## Verification
### 1. AST-Audited Zero-Float Exact-$\mathbb{Q}$ Python Verifier (stdlib only)
```bash
python3 verify_zero_float.py
```
### 2. Standalone `Init`-Only Lean 4.36.0 Formalization (`-DwarningAsError=true`)
```bash
cd lean
lake build
lake env lean HageleTraceSOS/AuditAxioms.lean
```

## License
MIT License — see `LICENSE`.
