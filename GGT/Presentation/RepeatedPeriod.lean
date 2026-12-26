/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.PeriodicWindow

/-!
# Replacing a period by a positive number of copies

**Source.** Antolín and Ciobanu,
[Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
consider local geodesicity of powers. Repeating the period leaves the windows
unchanged, with no assumptions on the group or the window length.
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

theorem hasLocalPowers_repeatedWord_iff (w : List (ι × Bool)) {m : ℕ}
    (hm : 0 < m) (k : ℕ) :
    P.HasLocalPowers k (List.replicate m w).flatten ↔ P.HasLocalPowers k w := by
  have hrep (n : ℕ) : (List.replicate n (List.replicate m w).flatten).flatten =
      (List.replicate (n * m) w).flatten := by
    rw [← List.flatten_replicate_replicate, List.flatten_flatten, List.map_replicate]
  constructor
  · intro h n i j hij hj hk
    have hj' := hj.trans (Nat.mul_le_mul_right w.length (Nat.le_mul_of_pos_right n hm))
    have he := h n i j hij (by rwa [List.length_repeatedWord, ← Nat.mul_assoc]) hk
    rw [hrep, List.take_drop, Nat.add_sub_of_le hij, w.take_repeatedWord_eq hj' hj] at he
    rwa [List.take_drop, Nat.add_sub_of_le hij]
  · intro h n i j hij hj hk
    rw [List.length_repeatedWord, ← Nat.mul_assoc] at hj
    rw [hrep]
    exact h _ _ _ hij hj hk

end Group.Generators
