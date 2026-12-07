# Quantum Sharpness of the Bell Locality Setting Bound

**Research contributors:** March Delfin, Jaiden Li  
**Method:** AI-assisted mathematical research and Lean formalization

This repository documents an independently developed formal proof that the Bell locality setting bound

$$K=A^X-X(A-1)$$

is sharp for finite-dimensional quantum correlations for all integers $X,A,B\ge 2$. In particular, there exists a finite-dimensional quantum behavior that is nonlocal on all $K$ Bob settings but local after the removal of any one Bob setting.

## Verification status

- The complete universal theorem has passed contributor-run Lean checks.
- The submission-format proof checks against the proposed official statement, with `OMA.solution` declared using `type_of%`.
- The published submission-test log reports zero errors and 138 nonfatal warnings.
- The reported axiom dependencies of `OMA.solution` are exactly `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` dependency is reported.
- Compilation in the intended pinned environment was reported successful. The precise versions installed for the original local runs still need to be recorded.
- The official format checker reportedly identified only the pending acceptance of the formal statement.
- Official Left to Solve acceptance, independent replay, and peer review remain pending.

## Principal files

| File | Purpose |
|---|---|
| [`sharp-quantum-bell-setting-bound.lean`](sharp-quantum-bell-setting-bound.lean) | Final submission-format proof |
| [`BellSubmissionTest.lean`](BellSubmissionTest.lean) | Identical proof with an appended axiom diagnostic |
| [`errors_submission_v2.txt`](errors_submission_v2.txt) | Contributor-run submission-test log |
| [`BellSharpnessV7StrictTest.lean`](BellSharpnessV7StrictTest.lean) | Standalone formalization |
| [`errors_pinned.txt`](errors_pinned.txt) | Contributor-run pinned-environment log |
| [`REPRODUCE.md`](REPRODUCE.md) | Exact target revisions, reproduction commands, and limitations |
| [`lean-toolchain`](lean-toolchain) | Intended verification toolchain |
| [`verification/legacy/lean-toolchain`](verification/legacy/lean-toolchain) | Preserved earlier toolchain declaration |

Earlier proof versions and verification logs are retained unchanged for historical documentation. The root toolchain specifies the intended pinned environment; it does not establish the version used for an earlier run. This evidence repository is not itself a complete Lake project.

## Reproduction target

- Lean: `leanprover/lean4:v4.33.1`
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1)
- Proposed statement commit: `457f1c151b50bba4a9f87246ee4ced6d3c397864`
- Proposed statement Git blob: `2155e3bcaf724f5d3eaeea0b9cc89db8328de09c`

See [REPRODUCE.md](REPRODUCE.md) for the exact statement download, version checks, and commands to rerun verification.

## Official problem and attribution

- [Left to Solve problem](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound)
- [Proposed formal statement, PR #218028](https://github.com/lefttosolve2/open-math-agents/pull/218028), contributed by tarnhold.
- The result builds upon the facet constructions of Emmanuel Zambrini Cruzeiro and Nicolas Gisin ([arXiv:2611.37893](https://arxiv.org/abs/2611.37893)).
- JoseBrox has publicly disclosed an [independent mathematical argument and partial formalization](https://github.com/JoseBrox/open-math-agents_fork/commit/7919b0e51e76bac5ad61c73ec4138ff92c7fd3f8). This repository documents the contributors' independently developed complete formalization; no claim of exclusive discovery priority is made.

The result has not yet received official Left to Solve acceptance or independent peer review. Contributor-run compiler logs are evidence of local verification, not an independent reproduction.
