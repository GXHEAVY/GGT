/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.UniformEscape
public import GGT.Examples.LampDepth

/-!
# Recover two lamplighter results from escape distances

**Sources.** Cleary and Taback, [Theorem 4.3](https://arxiv.org/pdf/math/0309344#page=10),
and Lehnert, [pp. 2–4](https://arxiv.org/pdf/math/0703636#page=2).
-/

open Lamplighter

example : Group.OneEnded L ∧ ¬Group.WordHyperbolic L := by
  have deep : generators.HasUnboundedDepth := by
    intro N
    obtain ⟨x, k, _, hx, hk⟩ := unbounded_depth N
    exact ⟨x, k, hx, hk⟩
  exact ⟨deep.oneEnded, deep.not_wordHyperbolic⟩

example : generators.HasEscapeDepth (full 0) 1 := escapeDepth_full 0
