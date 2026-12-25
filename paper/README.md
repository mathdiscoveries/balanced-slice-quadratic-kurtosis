# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for balanced-slice quadratic kurtosis. | Sections 1, 6, 8 | 5 s |
| `paper/figures/fig_deficit_landscape.py` | Generate the error-weights and deficit-decomposition body figure. | not named in the text | 225 s |
| `paper/figures/hero_balanced_slice_kurtosis.py` | Generate the publication-grade hero graphic for balanced-slice kurtosis. | not named in the text | 49 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-25-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `eb3d5d72cab825239e18812667a72dbc5c604aad8290796df0e7830089df2bc1`; of this copy: `3a7a2122cd574356ce5149c028ae4700e476dbe35509e2df43afd24d3e984012`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
