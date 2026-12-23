/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Cayley
public import GGT.GroupAction.SvarcMilnor

/-!
# Ends of a graph with a geometric action

**Sources.** Löh,
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
and Druţu and Kapovich, [Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=309).
We combine the graph versions using the orbit map.
-/

public section

open MulAction

namespace SimpleGraph.InvariantUnder

/-- A geometric action identifies ends of the group with ends of the graph. -/
theorem exists_ends_equiv {V G ι : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
    (ha : D.InvariantUnder G) (c : D.Connected) (o : V) [D.LocallyFinite]
    [Finite (orbitRel.Quotient G V)] [Finite (stabilizer G o)]
    [Finite ι] (P : Group.Generators G ι) :
    ∃ F : (mulCayley (Set.range P.val)).end ≃ D.end, ∀ e, MapsEnd (fun g : G ↦ g • o) e (F e) := by
  let := P.mulCayley_locallyFinite
  have h := P.mulCayley_connected.exists_ends_equiv c (f := fun g : G ↦ g • o)
  rw [P.mulCayley_vertexMetric] at h
  exact h (ha.svarc_milnor c o P)

end SimpleGraph.InvariantUnder
