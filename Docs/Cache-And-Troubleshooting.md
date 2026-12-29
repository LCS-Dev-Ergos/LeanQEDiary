# Cache and Troubleshooting

## The Mathlib Cache

Mathlib is distributed with compiled files for each revision. They are downloaded to a cache shared by all projects and unpacked into `.lake/packages`.

| Command | Effect |
| --- | --- |
| `lake exe cache get` | Download missing files and unpack them |
| `lake exe cache get!` | Download and unpack everything again |
| `lake exe cache clean` | Delete cached files that the current revision does not use |
| `lake build` | Build the project |
| `lake clean LeanQEDiary` | Delete the build output of this project only |

- If `lake build` prints lines such as `Building Mathlib.Topology.Basic`, it is compiling Mathlib from source. Interrupt it and run `lake exe cache get`.
- `lake clean` without a package name also deletes the compiled Mathlib.
- `lake exe cache clean` can remove files needed by other projects that use a different revision. They are downloaded again when required.

## Editor Problems

| Symptom | Action |
| --- | --- |
| "Imports are out of date and must be rebuilt" | Run **Lean 4: Server: Restart File** (`Ctrl+Shift+X`, `Cmd+Shift+X` on macOS) |
| A change in one file is not visible in another | Restart the file that imports it |
| An orange bar stays beside the code | Lean is still processing those lines; look for a slow tactic at the top of the marked region |
| The server stops responding | Run **Lean 4: Server: Restart Server** |
| Lean does not start | Run **Lean 4: Troubleshooting: Show Setup Information**, and check that the repository root is open |

If restarting a file starts building Mathlib, the cache is missing or belongs to another revision. Stop the server, run `lake exe cache get`, and restart.

## Common Errors

**`object file '...' of module ... does not exist`.** The module name is wrong or the module has not been built. Check the path, then run `lake exe cache get` for Mathlib or `lake build` for this project.

**`unknown tactic`.** The tactic is not imported. `import Mathlib.Tactic` provides the general-purpose ones.

**`failed to synthesize instance of type class`.** Lean needs a structure that the context does not provide. Adding two elements of an arbitrary type `α`, for example, requires an assumption such as `[Add α]`. Otherwise, a missing type annotation or import is the usual cause.

**`Did not find an occurrence of the pattern`.** `rw` matches syntactically. Compare the pattern in the message with the goal; the terms may be equal without having the same form. Use `simp only`, restate the goal with `change`, or prove the required form with `have`.

**`maximum recursion depth has been reached`.** This is common with `decide` on large values. Use `norm_num` or `simp`, or prove a general statement.

**`(deterministic) timeout`.** Elaboration exceeded its limit. Split the proof with `have`, add type annotations and replace broad automation with explicit steps before raising `maxHeartbeats`.

**``declaration uses `sorry` ``.** The proof is incomplete. The file compiles, but the result is not established.

## Restoring a Consistent State

If the installed dependencies do not match the manifest, for example after switching branches, close VS Code and run:

```bash
lake exe cache get
lake build
```

Lake checks out the revisions recorded in `lake-manifest.json`. Do not run `lake update` for this purpose: it can change the manifest instead of following it.
