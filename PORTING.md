# Port to Lean's module system

Source: https://github.com/QuantQJ/oeis-proofs at commit
`480dcbe0bea4445db630804f579a7ce58700ba2e`, directory `lean-verified`, Lean `v4.35.0`, Mathlib `v4.35.0`
(revision `56a005855ea17e0b0958f73ec801ae140b0a1679`). Lean and Mathlib versions are unchanged here.

## What was copied

| Source file | Lines in source | File here |
|---|---|---|
| `lean-verified/Proofs/C2Common.lean` | 255 | `OeisA055246/C2Common.lean` |
| `lean-verified/Proofs/A055246.lean` | 300 | `OeisA055246/Proof.lean` |

`Proofs/A055246.lean` imports `Proofs/C2Common.lean` and Mathlib, and `Proofs/C2Common.lean` imports
only Mathlib; this is the whole import closure of the source file. No other file of the source repository is included.

## Mechanical changes (by script, `verification/port.py`)

1. The leading comment of the file stays first. After it, a line `module` and a blank line are
   inserted.
2. Every `import X` becomes `public import X`.
3. A blank line and the line `@[expose] public section` are inserted after the last import.
4. Because the files have new module names, the import `Proofs.C2Common` in `Proofs/A055246.lean`
   is written `OeisA055246.C2Common`.

Nothing else differs. Undoing these edits gives back the source files byte for byte
(`verification/port_check.py`, `verification/port_check.txt`). No declaration, statement, proof,
attribute, option, comment or docstring was edited, and no `private` modifier was added or removed.

## Non-mechanical changes

None in the ported files. The mechanical port compiled without further edits.

## Things a reader should know

- `@[expose] public section` makes every declaration of a file public and exposes every definition
  body, including helpers that a hand-written port might keep private. This was chosen because it
  changes no declaration.
- The header comment of a ported file is that of the source. It describes the source file and may
  mention results or files that are not part of this repository.
- The two ported files also contain definitions and theorems about A191107, A003278 and A190640 and
  the other parts of the conjectures in A055246. They are kept because the files are copied whole;
  only `C2.A055246_pow` (and, in `Verify.lean`, `C2.A055246_cantor`) is used.
- The `#print axioms` commands of the source are kept; their output is in `verification/build.log`.
- The source project's Lake configuration is replaced by the `lakefile.toml` of this repository;
  `lake-manifest.json` pins the same Mathlib revision and the same revisions of Mathlib's
  dependencies.

## New files (not in the source repository)

`Challenge.lean`, `Solution.lean`, `Statements.lean`, `Verify.lean`, `OeisA055246.lean`, `comparator.json`,
`formalization.yaml`, `lakefile.toml`, `README.md`, `PORTING.md`, `.github/workflows/palomar-preflight.yml`,
`verification/`. The definitions and statement in `Challenge.lean`, `Solution.lean` and `Statements.lean`
are taken from `lean-verified/Statements.lean` of the source repository (namespace changed, docstrings
extended); the proofs of equality of definitions in `Solution.lean` and `Verify.lean` follow
`lean-verified/Verify.lean`. `LICENSE` is the Apache-2.0 text, as in the source repository.
