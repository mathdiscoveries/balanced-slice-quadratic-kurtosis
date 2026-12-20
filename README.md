# Sharp Kurtosis of Quadratic Forms on the Balanced Sign Slice (Lean 4)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proving the sharp kurtosis upper bound $\mathbb{E}[Q(X)^4] / \mathbb{E}[Q(X)^2]^2 \le M_4 / M_2^2$, positivity $M_2 > 0$, and exact equality classification for centered quadratic forms $Q(x) = \sum_{1 \le i < j \le 2m} a_{ij}(x_i x_j + \frac{1}{2m - 1})$ on the uniform balanced sign slice $\Omega_m = \{x \in \{-1, 1\}^{2m} : \sum_i x_i = 0\}$ for every integer $m \ge 4$.

## Layout

- `Challenge.lean`: Standalone statement-first specification (6 definitions, 3 compared declarations, `sorry` only as theorem placeholders).
- `Solution.lean`: Proved re-export matching `Challenge.lean` and `comparator.json`.
- `comparator.json`: Palomar Comparator manifest listing all 3 compared theorem names and permitted axioms `{propext, Classical.choice, Quot.sound}`.
- `BalancedSliceKurtosis.lean` & `BalancedSliceKurtosis/`: 6 core proof modules (`Defs`, `RowCentering`, `SliceMoments`, `TripleErrors`, `SpectralError`, `Main`) plus `Verify.lean` and `Sanity.lean`.
- Companion write-up and archive: <https://mathdiscoveries.org/results/balanced-slice-quadratic-kurtosis>.
- `formalization.yaml`, `.zenodo.json`, `CITATION.cff`: Package metadata.

## Build & Verification

```bash
lake build
lake env lean BalancedSliceKurtosis/Verify.lean
lake env lean BalancedSliceKurtosis/Sanity.lean
```

The zero-`sorry`, zero-`native_decide`, and standard-axiom (`{propext, Classical.choice, Quot.sound}` only) assurance applies to the 3 compared declarations proved in the library and re-exported by `Solution.lean`. `Challenge.lean` contains `sorry` placeholders for those same 3 theorem statements by design, as the Palomar Comparator interface requires; they are not proofs.

## Prior Work and Antecedents

Background literature on analysis, hypercontractivity, and fourth-moment bounds over the Boolean slice, Johnson scheme, and Rademacher chaos:

- Yuval Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*, Electron. J. Combin. 23(1) (2016), P1.23 (`doi:10.37236/4567`).
- Yuval Filmus and Elchanan Mossel, *Harmonicity and invariance on slices of the Boolean cube* (`arXiv:1507.02713`).
- Yuval Filmus, Ryan O'Donnell, and Xinyu Wu, *Log-Sobolev inequality for the multislice, with applications*, Electronic Journal of Probability 27 (2022) (`doi:10.1214/22-EJP749`; Project Euclid page: https://projecteuclid.org/journals/electronic-journal-of-probability/volume-27/issue-none/Log-Sobolev-inequality-for-the-multislice-with-applications/10.1214/22-EJP749.short).
- Mitali Bafna, Max Hopkins, Tali Kaufman, and Shachar Lovett, *Hypercontractivity on high dimensional expanders*, STOC 2022 (`doi:10.1145/3519935.3520040`).
- Subhash Khot, Dor Minzer, Dana Moshkovitz, and Muli Safra, *Small-set expansion in the Johnson graph*, Theory of Computing 21(2) (2025), 1–43 (`doi:10.4086/toc.2025.v021a002`, <https://theoryofcomputing.org/articles/v021a002/v021a002.pdf>).
- Christian Döbler and Kai Krokowski, *On the fourth moment condition for Rademacher chaos*, Ann. Inst. H. Poincaré Probab. Stat. 55(1) (2019), 61–97 (`doi:10.1214/17-AIHP876`, `arXiv:1706.00751`).
- Ryan O'Donnell, *Analysis of Boolean Functions*, open-access electronic edition `arXiv:2105.10386` (2021), Cambridge University Press monograph.
- Jörgen Dalén, *Algebraic bounds on standardized sample moments*, Statistics & Probability Letters 5(5) (1987), 329–331 (`doi:10.1016/0167-7152(87)90005-8`).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
