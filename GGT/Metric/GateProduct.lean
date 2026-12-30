/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Gates
public import GGT.Metric.MedianProduct

/-!
# Convex subsets of Cartesian products

**Source.** [The G-Convexity and the G-Centroids of Composite Graphs,
§3.2, Proposition 20](https://www.mdpi.com/2227-7390/8/11/1927).
We use interval factorisation for arbitrary connected factors and also
give the coordinate formula for gates.
-/

@[expose] public section

namespace SimpleGraph

variable {V U : Type*} {D : SimpleGraph V} {H : SimpleGraph U}
  {s : Set V} {t : Set U} {x a : V} {y b : U}

theorem IsGate.boxProd (g : D.IsGate s x a) (h : H.IsGate t y b)
    (c : D.Connected) (d : H.Connected) :
    (D □ H).IsGate (s ×ˢ t) (x, y) (a, b) :=
  ⟨⟨g.1, h.1⟩, fun _ hz ↦ (c.mem_vertexInterval_boxProd d).mpr
    ⟨g.2 _ hz.1, h.2 _ hz.2⟩⟩

theorem IsIntervalConvex.boxProd (g : D.IsIntervalConvex s) (h : H.IsIntervalConvex t)
    (c : D.Connected) (d : H.Connected) :
    (D □ H).IsIntervalConvex (s ×ˢ t) := by
  intro p hp q hq r hr
  obtain ⟨h₁, h₂⟩ := (c.mem_vertexInterval_boxProd d).mp hr
  exact ⟨g _ hp.1 _ hq.1 h₁, h _ hp.2 _ hq.2 h₂⟩

/-- Convexity forces both missing corners of every rectangle spanned by
two vertices. This includes the empty product set. -/
theorem Connected.isIntervalConvex_boxProd_iff (c : D.Connected) (d : H.Connected)
    (r : Set (V × U)) :
    (D □ H).IsIntervalConvex r ↔
      ∃ s t, D.IsIntervalConvex s ∧ H.IsIntervalConvex t ∧ r = s ×ˢ t := by
  constructor
  · intro h
    have fill (p q : V × U) (hp : p ∈ r) (hq : q ∈ r) (v : V) (u : U)
        (hv : v ∈ D.vertexInterval p.1 q.1) (hu : u ∈ H.vertexInterval p.2 q.2) :
        (v, u) ∈ r :=
      h p hp q hq ((c.mem_vertexInterval_boxProd d).mpr ⟨hv, hu⟩)
    refine ⟨Prod.fst '' r, Prod.snd '' r, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ v hv
      exact ⟨(v, p.2), fill p q hp hq v p.2 hv (by simp [d.mem_vertexInterval]), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ u hu
      exact ⟨(p.1, u), fill p q hp hq p.1 u (by simp [c.mem_vertexInterval]) hu, rfl⟩
    · ext ⟨v, u⟩
      constructor
      · intro hmem
        exact ⟨⟨_, hmem, rfl⟩, ⟨_, hmem, rfl⟩⟩
      · rintro ⟨⟨p, hp, hv⟩, ⟨q, hq, hu⟩⟩
        change p.1 = v at hv
        change q.2 = u at hu
        subst v u
        exact fill p q hp hq p.1 q.2 (by simp [c.mem_vertexInterval])
          (by simp [d.mem_vertexInterval])
  · rintro ⟨_, _, g, h, rfl⟩
    exact g.boxProd h c d

end SimpleGraph
