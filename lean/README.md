# Formalization of the Dedekind zeta / PPZ manuscript

This is an incremental, independently checkable companion to the English
manuscript. It is not a claim that the manuscript has already been fully
formalized. The Lean and Mathlib revisions are pinned.

## Reproduce

Install Lean via elan, then from this directory run:

```sh
lake exe cache get
lake build
bash verify.sh
```

The build treats warnings as errors. The audit checks every named theorem
in Chapter 1 against the Lean kernel and reports its axiom dependencies.
Only the standard Lean axioms are accepted; no admitted proof or new axiom
is accepted. The source checks also reject proof placeholders.

## Chapter 1

[Chapter01.lean](PPZ/Chapter01.lean) follows the chapter's notation through
Mathlib's number-field API. [Audit.lean](PPZ/Audit.lean) checks the named
theorems. [Chapter 1 coverage](CHAPTER01_STATUS.md) records the precise
boundary of the current verified milestone. Reused Mathlib theorems are not
claimed as new mathematical results.
