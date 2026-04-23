import Lake
open Lake DSL

-- Workspace configuration - mathlib is shared across all projects
package «lean_projects» where
  -- add package configuration options here

-- Shared dependency: mathlib (downloaded once in .lake/packages/)
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

-- Project 1: Induction
lean_lib «Induction» where

@[default_target]
lean_exe «induction» where
  root := `Main

-- Project 2: Algebra
lean_lib «Algebra» where