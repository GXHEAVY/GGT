/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.HoneycombShell
import GGT.Crystallography.HoneycombShell

/-!
# Testing the honeycomb count from both site types

**Source.** [Nakamura et al., Example 3.2](https://journals.iucr.org/a/issues/2021/02/00/pl5008/index.html).
The tests also use an upper-layer site in a different cell.
-/

open Honeycomb

example (p : Site) : (net.shell p 0).card = 1 := by simp [shell_zero]

example (p : Site) (k : ℕ) : (net.shell p (2 * k + 1)).card = 6 * k + 3 := by
  rw [shell_card p (by omega)]
  omega

example (p : Site) (k : ℕ) (hk : 0 < k) : (net.shell p (2 * k)).card = 6 * k := by
  rw [shell_card p (by omega)]
  omega

set_option linter.hashCommand false

#guard (List.range 7).all fun n ↦
  (net.shell origin n).card == (if n = 0 then 1 else 3 * n) &&
  (net.shell (true, (3, -2)) n).card == (if n = 0 then 1 else 3 * n)
