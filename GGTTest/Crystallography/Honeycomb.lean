/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Crystallography.Honeycomb
import GGT.Crystallography.Honeycomb

/-!
# Exact layers of the honeycomb

**Source.** Graf and Porta,
[§3.1, equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
provide the edge table. We compute the initial coordination numbers.
-/

open Honeycomb SimpleGraph

example : ∃ y ∈ bfsBall net.neighbors origin 1,
    y ∉ Set.range (fun d ↦ translate d origin) := by
  obtain ⟨y, hy, hn⟩ := missed_neighbor
  refine ⟨y, (mem_bfsBall net.mem_neighbors).mpr ?_, hn⟩
  rw [edist_comm, net.mem_shell.mp hy]

example (y : Site) : (∃! n, y ∈ net.shell origin n) ↔ net.graph.Reachable origin y := by
  rw [← net.appears_iff_reachable]
  constructor
  · exact ExistsUnique.exists
  · rintro ⟨n, hn⟩
    refine ⟨n, hn, fun m hm ↦ ?_⟩
    by_contra h
    exact Finset.disjoint_left.mp (net.shell_disjoint origin h) hm hn

set_option linter.hashCommand false

#guard (List.range 6 |>.map fun n ↦ (net.shell origin n).card) == [1, 3, 6, 9, 12, 15]
