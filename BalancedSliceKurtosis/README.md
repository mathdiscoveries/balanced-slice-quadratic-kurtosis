# `BalancedSliceKurtosis` Library Modules

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the sharp kurtosis inequality and equality rigidity theorem for centered quadratic forms on the balanced sign slice $\Omega_m$ ($m \ge 4$).

## Module Architecture (6 Core Modules + Audit Modules)

- `Defs.lean`: Pure term-mode specification definitions (`balancedSlice`, `sliceExpect`, `centeredQuadForm`, `sliceBlockVal`, `extremalMoment`, `halfSliceQuad`), slice cardinality $\binom{2m}{m}$, half-slice moment formula, and `extremalMoment_two_pos`.
- `RowCentering.lean`: Symmetrization and row-sum removal producing a zero-diagonal symmetric zero-row-sum matrix $A$ with $Q(x) = \frac{1}{2} x^{\mathsf T} A x$ on $\Omega_m$, plus invariants $B = A^2, r_i, s, R, U, F, T$.
- `SliceMoments.lean`: Exact polynomial generating-function extraction for $\mathbb{E}[Q^2] = V_2 s / 2$ and $\mathbb{E}[Q^4] / V_4$ via `Polynomial ℝ` and the 5-class 4-edge decomposition.
- `TripleErrors.lean`: Nonnegative row-variance $J$, symmetric triple residual $E_H$, and antisymmetric triple residual $E_W$ with their exact invariant expansions.
- `SpectralError.lean`: Spectral decomposition on $\mathbf{1}^\perp$, nonnegative pair-eigenvalue residual $E_Z$, single-exception characterization, extremal matrix $A_0(\sigma)$, and spectral rigidity $E_Z = 0 \implies A = c_0 A_0(\sigma)$.
- `Main.lean`: Strictly positive weights $\alpha, \beta, \gamma, \delta > 0$ ($n = 2m \ge 8$), master fourth-moment identity, vanishing of all four errors on $A_0(\sigma)$, constant identification $4 V_4 C_n / V_2^2 = M_4 / M_2^2$, and the two headline compared theorems `balanced_slice_quadratic_kurtosis_le` and `balanced_slice_quadratic_kurtosis_eq_iff`.
- `Verify.lean`: `#print axioms` audit for all 3 compared declarations and all public supporting lemmas (`55` declarations total).
- `Sanity.lean`: 3 canonical hypothesis-satisfiability witnesses plus 12 affirmative and negative calibration tests covering the six specification definitions.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
