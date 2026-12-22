/-
Copyright (c) 2026 Qin Zhao (Drag0ndddd1118). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Root submission entrypoint for JSP-001029 (MathDB — Bombieri–Lang Conjecture).
Re-exports the target declarations from `JSP1029` and verifies their axiom dependencies.
-/
import JSP1029

export JSP1029 (
  IsClassicalGeneralType
  big_canonical_of_isClassicalGeneralType
  pair_and_proper_exceptional_of_big_canonical
  strong_uniform_bombieri_lang
  bombieri_lang_zariski_nondense
  bombieri_lang_classical_general_type
)

#check @JSP1029.bombieri_lang_zariski_nondense
#check @JSP1029.bombieri_lang_classical_general_type
#check @JSP1029.strong_uniform_bombieri_lang

#print axioms JSP1029.bombieri_lang_zariski_nondense
#print axioms JSP1029.bombieri_lang_classical_general_type
#print axioms JSP1029.strong_uniform_bombieri_lang
