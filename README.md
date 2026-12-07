# Quantum Sharpness of the Bell Locality Setting Bound

**Research contributor:** March Delfin  
**Method:** AI-assisted mathematical research and Lean formalization

This repository documents an independently developed formal proof that the Bell locality setting bound

K = A^X − X(A − 1)

is sharp for finite-dimensional quantum correlations for all integers X, A, B ≥ 2.

The complete theorem has passed local Lean verification, with dependencies restricted to the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Verification status

- Full universal theorem: locally verified.
- Proof placeholders: none.
- Repository-pinned Mathlib compatibility: pending.
- Official Left to Solve acceptance: pending.

An independent mathematical argument by JoseBrox has also been publicly disclosed. The present repository documents our independently developed full formalization.

The research builds upon the facet constructions of Zambrini Cruzeiro and Gisin, arXiv:2611.37893.

The included compiler logs document the successive development and verification of the proof.
