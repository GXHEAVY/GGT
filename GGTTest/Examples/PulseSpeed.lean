/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.PulseSpeed

/-!
# Testing both directions around a finite pulse orbit

**Source.** [Brieussel and Zheng, §2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
use two switches in a diagonal product. Here their separation is two and a
pulse has twelve letters. Compare the halfway point with one step beyond it.
-/

open DelayedCursor

example : (generators (fun _ => 6)).wordLength (pulse (fun _ => 6) 2 ^ 3) = 36 := by
  rw [pulse_pow_length (fun _ => 6) 2 3 (Or.inr (by decide))]

example : (generators (fun _ => 6)).wordLength (pulse (fun _ => 6) 2 ^ 4) = 24 := by
  rw [pulse_pow_length_mod (fun _ => 6) 2 4 (by decide)]
  decide

example : (generators (fun _ => 0)).stableWordLength (pulse (fun _ => 0) 2) = 12 := by
  rw [stableWordLength_pulse]
  norm_num

example (n : ℕ) :
    ¬ ∀ m, (generators (fun _ => 1)).IsGeodesic (List.replicate m (pulseWord n)).flatten := by
  rw [pulseWord_straight_iff]
  decide
