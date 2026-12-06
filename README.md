# Nonlinear Choi–Jamiołkowski Duality, Projective Unitary $d$-Designs, and Exponential Growth of the $k$-Positivity Threshold

Formal Lean 4.36.0 verification suite, AST-audited zero-float SymPy tests, and manuscript for:

> **Lluis Eriksson**, *Nonlinear Choi–Jamiołkowski Duality, Projective Unitary $d$-Designs, and Exponential Growth of the $k$-Positivity Threshold* (December 2026).

## Main Results

1. **Universal Non-Covariant Equivalence & Projective Unitary $d$-Designs (Theorem 2.3):** For *any* complex (holomorphic) homogeneous degree-$d$ polynomial map $\Phi(X) = \Psi(X^{\otimes d}) : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ (with no $\mathrm{U}(n)$-covariance assumption), $\Phi$ is nonlinearly completely positive ($\mathrm{NL}\text{-}\mathrm{CP}$) iff it is $\mathrm{NL}\text{-}k\text{-}\mathrm{P}$ for $k = k_{\mathrm{design}}(n, d)$ (minimum cardinality of a weighted projective unitary $d$-design in $\mathrm{PSU}(n)$), iff $\Psi|_{\mathcal{A}_{n,d}}$ is linearly CP (**zero non-covariant gap**). For $n=2$ and all $m \ge 1$, the chiral polyhedral groups $A_4, S_4, A_5 \subset \mathrm{PSU}(2)$ give $K_{\mathrm{NL}}(2, m, 2) \le 12$, $K_{\mathrm{NL}}(2, m, 3) \le 24$, $K_{\mathrm{NL}}(2, m, 4) \le 60$, and $K_{\mathrm{NL}}(2, m, 5) \le 60$.
2. **Non-Covariant Schur-Multiplied Quadratic Maps (Theorem 2.6):** $\Phi_{M,\alpha,\beta}(X) = M \circ (\alpha(\operatorname{Tr} X)X + \beta X^2)$ is $\mathrm{NL}\text{-}\mathrm{CP}$ iff $(\alpha+\beta)M \ge 0$ and $(\alpha-\beta)M_{(-r,-r)} \ge 0$ for all $r=1,\dots,n$. For $\alpha+\beta=0$, $M \circ ((\operatorname{Tr} X)X - X^2)$ is $\mathrm{NL}\text{-}\mathrm{CP}$ iff every $(n-1)\times(n-1)$ principal submatrix of $M$ is PSD — admitting **strictly indefinite Schur multipliers** ($\lambda_{\min}(M) < 0$) for all $n \ge 3$ — whereas $M \circ X^2$ is $\mathrm{NL}\text{-}\mathrm{CP}$ iff $M = 0$.
3. **Exact All-$n$, All-$k$ Adjoint–Determinant Law (Theorem 3.2):** $\Phi_{n,c}(X) = s_{(2,1^{n-2})}(X) - c\det(X)$ is $\mathrm{NL}\text{-}k\text{-}\mathrm{P}$ iff $c \le \max\!\left(0, \frac{n^2 - k}{k}\right)$, saturated at every $k \le n^2$ by the Heisenberg–Weyl basis $\mathcal{W}_n \subset \mathrm{SU}(n)$. Thus $K_{\mathrm{NL}}(n, 1, n) \ge n^2$ (breaking $k = 2n$ for all $n \ge 3$).
4. **Box-Duality Polynomials & Exponential Explosion (Theorem 4.1 & Corollary 4.2):** $K_{\mathrm{NL}}(n, 1, rn) \ge \max_{\mu \subseteq (r^n)} d_\mu(n) \ge \binom{n+r-1}{r}$, giving unbounded polynomial growth $\Omega_n(d^{n-1})$ in fixed dimension ($K_{\mathrm{NL}}(2,1,2r) \ge r + 1$) and **exponential explosion** $K_{\mathrm{NL}}(n, 1, n^2) \ge \binom{2n-1}{n} \ge \frac{4^{n-1}}{n}$.
5. **Exact Algebraic Riemann Curvature Norm & $K_{\mathrm{NL}}(2,1,4) \ge 5$ (Theorem 5.1):** On $\mathbb{S}_{(2,2)}(\mathbb{C}^R)$, $\sup_{\|A\|_F=\|B\|_F=1} \|\Pi_{(2,2)}(A \otimes B)\|_2 = \sqrt{\frac{2(R-1)}{3R}} < \sqrt{\frac{2}{3}}$ for all $R \ge 2$, proving $s_{(4)} + s_{(3,1)} - \frac{1}{8}\det^2$ is $\mathrm{NL}\text{-}4\text{-}\mathrm{P}$ yet not $\mathrm{NL}\text{-}\mathrm{CP}$ ($K_{\mathrm{NL}}(2,1,4) \ge 5 > 2n$), while $A_4$ saturates $c_*(12) = 0$.

## Verification

- **Lean 4.36.0 (`lean/NonlinearChoiWeyl.lean`, `lean/AuditAxioms.lean`):** 30 standalone theorems, zero Mathlib dependencies, zero `sorry`, `-DwarningAsError=true`, standard core axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Zero-Float SymPy (`scripts/verify_nonlinear_choi_weyl.py`, `tests/test_nonlinear_choi_weyl.py`):** AST-audited (`ZERO_FLOAT_AST_CLEAN`), 6/6 pytest checks passing.

```bash
pytest -v tests/test_nonlinear_choi_weyl.py
cd lean && lean -DwarningAsError=true -o NonlinearChoiWeyl.olean NonlinearChoiWeyl.lean && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

## License

- Code and Lean 4 formalization: [MIT License](LICENSE)
- Manuscript: CC-BY-4.0
