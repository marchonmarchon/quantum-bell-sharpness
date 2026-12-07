# Reproducing the Bell sharpness proof

This recipe documents the intended pinned environment. It has not been independently executed by the repository auditor. The existing compiler logs report successful contributor-run checks; the exact installed revisions used in those original runs still need a version record.

## Target revisions

| Component | Pin |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1) |
| Proposed official statement commit | `457f1c151b50bba4a9f87246ee4ced6d3c397864` |
| Proposed statement Git blob | `2155e3bcaf724f5d3eaeea0b9cc89db8328de09c` |

The intended Lean and Mathlib pins were checked against the upstream [toolchain file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) and [Lake manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json). The earlier declared toolchain v4.37.0-rc2 is preserved in `verification/legacy/lean-toolchain`.

## 1. Set up the environment (Windows PowerShell)

Prerequisites: Git, Elan/Lean, sufficient disk space for Mathlib, and internet access for checkout and cache setup. Start in a directory where new checkouts can be created. If these checkouts already exist, reuse them rather than cloning again, after confirming their revisions.

```powershell
git clone https://github.com/marchonmarchon/quantum-bell-sharpness.git
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
if ($LASTEXITCODE -ne 0) { throw "Checkout failed" }
lake exe cache get
if ($LASTEXITCODE -ne 0) { throw "Cache setup failed" }
```

Check and record the actual environment:

```powershell
lake env lean --version
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
```

All three outputs should match the pins above. Do not label a run as pinned verification unless these versions match. Save the actual version output alongside the replay logs. If the original verification environment is still available, run these three commands there as well; a new environment's version information does not prove what was installed during an older run.

## 2. Standalone proof

From the root of `formal-conjectures`:

```powershell
Copy-Item ../quantum-bell-sharpness/BellSharpnessV7StrictTest.lean .
lake env lean BellSharpnessV7StrictTest.lean 2>&1 | Tee-Object errors_pinned_replay.txt
if ($LASTEXITCODE -ne 0) { throw "Standalone proof check failed" }
```

The final axiom diagnostics should list exactly `propext`, `Classical.choice`, and `Quot.sound` for the two construction theorems and the universal theorem. Style warnings do not by themselves invalidate a proof.

## 3. Submission-format proof

The proposed statement is contributed by tarnhold in [PR #218028](https://github.com/lefttosolve2/open-math-agents/pull/218028). Fetch it from the exact tested commit, not a moving branch. This avoids changing the formal target silently and does not represent the proposed statement as officially accepted.

```powershell
New-Item -ItemType Directory -Force physics/statements | Out-Null
$url = "https://raw.githubusercontent.com/tarnhold/open-math-agents/457f1c151b50bba4a9f87246ee4ced6d3c397864/physics/statements/sharp-quantum-bell-setting-bound.lean"
$statement = "physics/statements/sharp-quantum-bell-setting-bound.lean"
Invoke-WebRequest -Uri $url -OutFile $statement
$blob = git hash-object --no-filters $statement
if ($blob -ne "2155e3bcaf724f5d3eaeea0b9cc89db8328de09c") { throw "Statement blob mismatch" }
lake env lean -o physics/statements/sharp-quantum-bell-setting-bound.olean $statement
if ($LASTEXITCODE -ne 0) { throw "Statement compilation failed" }

$env:LEAN_PATH = "$(Get-Location);$env:LEAN_PATH"
Copy-Item ../quantum-bell-sharpness/BellSubmissionTest.lean .
lake env lean BellSubmissionTest.lean 2>&1 | Tee-Object errors_submission_replay.txt
if ($LASTEXITCODE -ne 0) { throw "Submission proof check failed" }
```

A placeholder warning is expected when compiling the proposed statement itself. The solution must not rely on that placeholder. Its final axiom diagnostic should read:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The publicly uploaded submission-format proof and submission test were directly compared: the test was identical to the proof except for the appended `#print axioms OMA.solution`. To confirm this for your checkout, compare the files again before interpreting the test result.

## 4. Official format and submission check

The root-level `sharp-quantum-bell-setting-bound.lean` is the submission artifact. In the official repository it belongs at `physics/proofs/sharp-quantum-bell-setting-bound.lean`.

The contributor's reported preflight output was:

```text
Not accepted:
  - no accepted statement physics/statements/sharp-quantum-bell-setting-bound.lean yet: submit the statement first
```

This is a pending acceptance requirement, not a completed format-check pass. Do not insert a proposed statement into the official checkout to bypass it.

After the statement is accepted, obtain the latest official checkout and compare the accepted statement with the tested blob above. If the statement has changed, replay against the accepted version. Then copy only the final proof into the official proof path and run the official checker from that checkout:

```powershell
python -I tools/physics_evidence_check.py --author marchonmarchon --problem sharp-quantum-bell-setting-bound physics/proofs/sharp-quantum-bell-setting-bound.lean
```

Follow the current [participation instructions](https://lefttosolve.com/join.txt), including any lease, authenticated verification, and submission requirements. The Python format checker does not execute Lean or establish mathematical correctness.

## Evidence and limitations

The existing `errors_pinned.txt` and `errors_submission_v2.txt` each report zero errors and 138 nonfatal warnings. The latter reports only the three standard foundational axioms for `OMA.solution`. These logs are contributor-run evidence. Exact version confirmation for the original local runs, independent reproduction, official acceptance, and peer review remain outstanding. Preserve earlier proof files and compiler logs unchanged. No license is selected by this document; the contributors should agree on licensing separately.
