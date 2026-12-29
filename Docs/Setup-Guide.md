# Setup Guide

This guide takes a fresh machine to a project that builds and opens correctly in VS Code.

## Components

| Component | Role | Controlled by |
| --- | --- | --- |
| `elan` | Installs Lean versions and selects one per project | `lean-toolchain` |
| `lake` | Resolves dependencies and builds modules | `lakefile.toml`, `lake-manifest.json` |
| Lean 4 extension | Runs the language server and the InfoView | VS Code settings |

`lean` and `lake` are installed by `elan`, which reads `lean-toolchain` and downloads the version it names when needed. Updating `elan` does not change the Lean version of a project.

## Installation

1. Install the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) in VS Code.
2. Open the command palette and run **Lean 4: Docs: Show Setup Guide**, which installs `elan` and its prerequisites. On macOS and Linux, `elan` can also be installed from a terminal:

   ```bash
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
   ```

3. Clone the repository, then fetch the prebuilt Mathlib and build:

   ```bash
   lake exe cache get
   lake build
   ```

4. In VS Code, open the repository root, the folder that contains `lakefile.toml`. If a parent folder or a single file is opened instead, imports may not resolve.

Run `lake exe cache get` before opening a `.lean` file. Without the cache, the first build compiles Mathlib from source, which takes far longer than the download.

## Adding a Module

A module's name is its path: `LeanQEDiary/Algebra/Groups.lean` is `LeanQEDiary.Algebra.Groups`. New files in this project start as follows:

```lean
module

public import Mathlib.Algebra.Group.Basic

/-!
# Title

What the file proves, and how.
-/

@[expose] public section

namespace Example

theorem one_mul_one {G : Type*} [Group G] : (1 : G) * 1 = 1 := mul_one 1

end Example
```

- `module` enables the module system, in which a file chooses what it makes visible to its importers.
- `public import` also makes the import available to files that import this one.
- `@[expose] public section` makes the declarations and their bodies visible, as in a file without `module`.

Then add the module to `LeanQEDiary.lean`. The glob in `lakefile.toml` builds every file under `LeanQEDiary/`, so a forgotten import does not hide a broken proof.

## Upgrading Lean and Mathlib

A Mathlib revision works with one Lean version. Upgrade both together, using a release tag that exists in both repositories:

1. Close the project in VS Code. A running language server reads the old manifest and can check out the old Mathlib revision while the update is in progress.
2. Set the same version in `lean-toolchain` and in the `rev` field of `lakefile.toml`.
3. Update the manifest, then build:

   ```bash
   lake update
   lake build
   ```

`lake update` also downloads the matching Mathlib cache. Commit `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` together: the manifest records the exact revision of every dependency.
