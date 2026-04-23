import Lake
open Lake DSL

package «induction» where
  -- add package configuration options here

lean_lib «Induction» where
  -- add library configuration options here

@[default_target]
lean_exe «induction» where
  root := `Main

-- SENZA Mathlib! Progetto occupa solo ~10MB invece di 6GB
