/-
Copyright (c) 2026 Ezequiel Souza dos Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezequiel Souza dos Santos
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.List.Infix

/-!
# Small lemmas that mathlib4 PR #45522 adds to existing Mathlib files

Ported from leanprover-community/mathlib4#45522 (head 9f99036). They are not in the Mathlib
version this project pins (v4.37.1). Delete each one here once Mathlib has it.

Modified by GXHI PTY LTD (2026): moved out of `Mathlib/Algebra/Order/Group/End.lean` and
`Mathlib/Data/List/Infix.lean` into this file. The statements and proofs are unchanged.
-/

@[expose] public section

namespace RelIso

variable {α : Type*} {r : α → α → Prop}

lemma inv_eq_symm (e : r ≃r r) : e⁻¹ = e.symm := rfl

end RelIso

namespace List

variable {α : Type*}

theorem length_lt_of_prefix_ne {l₁ l₂ : List α} (h : l₁ <+: l₂) (hne : l₁ ≠ l₂) :
    l₁.length < l₂.length :=
  Nat.lt_of_le_of_ne h.length_le fun H ↦ hne (h.eq_of_length H)

end List
