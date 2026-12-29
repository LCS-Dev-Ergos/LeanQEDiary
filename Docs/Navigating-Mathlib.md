# Navigating Mathlib

Most of the time spent on a formal proof goes into finding out what the library already contains and how it states it.

## Searching From the Editor

| Action | Shortcut (macOS) |
| --- | --- |
| Go to definition | `F12` |
| Find an identifier in the project and its dependencies | `Ctrl+T` (`Cmd+T`) |
| Show the imports of the current file | `Alt+Shift+M` |
| Show the files that import it | `Alt+Shift+N` |
| Search with Loogle | `Ctrl+K Ctrl+S` (`Cmd+K Cmd+S`) |

Going to the definition of a familiar lemma is often the best search. Related results are usually in the same file, and the documentation at the top of the file lists the main ones.

## Choosing a Search Tool

- **The name can be guessed:** use identifier search, or type a prefix and read the completions.
- **The shape of the statement is known:** use [Loogle](https://loogle.lean-lang.org), which matches patterns. `IsCompact (_ '' _)` finds statements about compact images; `Continuous, IsCompact` finds statements that mention both.
- **Only the idea is known:** use [LeanSearch](https://leansearch.net), which accepts natural language.
- **The goal is on screen:** use `exact?` or `apply?`.

Loogle, LeanSearch and the [online documentation](https://leanprover-community.github.io/mathlib4_docs/) follow recent versions of Mathlib. If a result does not exist locally, it may be newer than the revision pinned in `lakefile.toml`. The local sources in `.lake/packages/mathlib` always match the project.

## Reading Names

Theorem names describe the statement:

| Name | Statement |
| --- | --- |
| `mul_comm` | `a * b = b * a` |
| `add_le_add_left` | An inequality is preserved by adding a term |
| `mul_inv_rev` | `(a * b)⁻¹ = b⁻¹ * a⁻¹` |
| `lt_of_lt_of_le` | `a < b → b ≤ c → a < c`: the conclusion comes before `of` |
| `IsCompact.image` | A statement about `IsCompact`, usable as `hs.image` |

If `hs : IsCompact s` and `hf : Continuous f`, then `hs.image hf` stands for `IsCompact.image hs hf`. After typing `hs.`, completion lists what the library offers for that hypothesis.

## Inspecting Declarations

```lean
import Mathlib.Topology.Compactness.Compact

#check IsCompact.image
#print IsCompact

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {f : X → Y}
    (hs : IsCompact s) (hf : Continuous f) : IsCompact (f '' s) :=
  hs.image hf
```

`#check` shows a statement and `#print` a definition. When a lemma does not apply, compare its implicit arguments and type class assumptions with the current context: `#check @IsCompact.image` displays them all.

## Choosing Imports

- `import Mathlib` is convenient for exploration, but loads the whole library.
- In project files, import the modules that contain the results used. Go to definition shows the path, and **Lean 4: Copy Module Name** turns an open file into a module name.
- An unknown identifier often means a missing import. The light bulb on the error can add it.
