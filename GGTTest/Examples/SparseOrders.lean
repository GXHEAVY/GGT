/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.ComputableApprox
meta import GGT.Examples.SparseOrders

/-!
# Bounded observations of diagonal orders

**Source.** Mathlib's
[`Nat.Partrec.Code.evaln_bound`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean#L601)
bounds the input by the
evaluation limit. At index zero the constant-zero program must finish inputs
zero through five. The first successful limit is six, and the next prime is seven.
-/

open SparseOrders

set_option linter.hashCommand false

#guard !ready 0 5
#guard ready 0 6
#guard approx 0 5 == 0
#guard approx 0 6 == 7
#guard approx 0 50 == 7

#guard approx 2 13 == 0
#guard approx 2 14 == 17

example (n L : ℕ) (h : approx n L ≠ 0) : approx n L = orders n :=
  (approx_spec n L).resolve_right (fun he ↦ h he.1)

example (r : ℕ) : ∃ n, Nat.Prime (orders n) ∧ r < orders n ∧
    ∀ j ≤ 4 * n + 5, j < orders n :=
  sparse id Computable.id r

example : Computable₂ approx := computable_approx
