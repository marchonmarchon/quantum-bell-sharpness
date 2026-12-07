# Quantum Sharpness of the Bell Locality Setting Bound

**Research contributors:** March Delfin, Jaiden Li

**Method:** AI-assisted mathematical research and Lean formalization

This repository documents an independently developed formal proof that the Bell locality setting bound

K = A^X − X(A − 1)

is sharp for finite-dimensional quantum correlations for every X, A, B ≥ 2.

## Verification status

- Complete universal theorem: locally kernel-verified.
- Proof placeholders: none.
- Pinned-environment compilation: successful, with exact dependency revisions to be documented.
- Compatibility with the proposed official statement: verified locally.
- Final submission-format theorem: `OMA.solution`.
- Axiom dependencies: `propext`, `Classical.choice`, and `Quot.sound`.
- Official format checker: no reported issues other than pending statement acceptance.
- Official acceptance: pending.

## Principal files

| File | Purpose |
|---|---|
| `sharp-quantum-bell-setting-bound.lean` | Final submission-format proof |
| `BellSubmissionTest.lean` | Identical proof with an appended axiom diagnostic |
| `errors_submission_v2.txt` | Successful submission-test verification log |
| `BellSharpnessV7StrictTest.lean` | Standalone formalization |
| `errors_pinned.txt` | Pinned-environment verification log |

Earlier proof versions and verification logs are retained for historical documentation.

## Official statement

https://github.com/lefttosolve2/open-math-agents/pull/218028

Tested statement commit: `457f1c151b50bba4a9f87246ee4ced6d3c397864`.

## Attribution

The research builds upon the facet constructions of Emmanuel Zambrini Cruzeiro and Nicolas Gisin, arXiv:2611.37893.

An independent mathematical argument by JoseBrox has also been publicly disclosed. This repository documents an independently developed complete Lean formalization.

The result has not yet received official Left to Solve acceptance or independent peer review.
