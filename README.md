# Dedekind Zeta Functions and Their Infinite Product Extensions
English research manuscript by Ali Mkhida; French edition planned after English.
Part I revisits Ali Mkhida's 2014 Master 2 dissertation topic at Lille, supervised by Mladen Dimitrov. Part II is the 2026 PPZ research extension. The English edition acknowledges language-model assistance in exposition, exploration and proof drafting. Public research edition; mathematical review and priority assessment remain ongoing.

## Manuscript

[Read the complete English manuscript (PDF)](manuscript/en/main.pdf) — 11 chapters, 98 pages.

[LaTeX source](manuscript/en/main.tex) · [Reproducibility guide](computation/README.md) · [Recorded experiment results](computation/results/run.txt).

## Build
Run make pdf at the root. Requires TeX Live or MacTeX with latexmk, AMS,
geometry, booktabs, mathrsfs, microtype and hyperref. Output: manuscript/en/main.pdf.
The English manuscript is divided by chapter in manuscript/en/chapters.
The historical bibliography provisionally uses classical editions available by 2014.
Later research sources will be tracked separately.

## Computation
Chapters 1--10 do not depend on numerical experiments. Chapter 11 reports
reproducible Rust/PARI-GP checks of PPZ recurrences, prime criteria, ideal counts,
residue degrees and finite-support arithmetic correlations. See
[computation/README.md](computation/README.md) for commands and recorded results.
Numerical checks are not substitutes for proofs.

## Lean formalization

The [Lean companion](lean/README.md) uses a pinned Lean 4 and Mathlib
toolchain. The second Chapter 1 milestone comprises 69 kernel-checked
theorems (no admitted proofs); [coverage and remaining obligations](lean/CHAPTER01_STATUS.md)
distinguish verified statements from open formalization work.
