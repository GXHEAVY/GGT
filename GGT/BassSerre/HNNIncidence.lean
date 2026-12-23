/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNN

/-!
# Incidence and stabilisers in the HNN tree

**Source.** *Groups acting on trees*,
[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
At each vertex, outgoing edges are indexed by cosets of B and incoming edges
by cosets of A. The description works for infinite indices.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension SimpleGraph MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

theorem invariant : (graph φ).InvariantUnder E := by
  apply InvariantUnder.of_smul_adj
  rintro g _ _ ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simpa only [smul_vertex, mul_assoc] using adj φ (g * u)
  · simpa only [smul_vertex, mul_assoc] using (adj φ (g * u)).symm

theorem stabilizer_vertex (g : E) :
    stabilizer E (vertex φ g) = (base φ).map (MulAut.conj g).toMonoidHom := by
  have h : stabilizer E (vertex φ 1) = base φ := by
    ext x
    rw [mem_stabilizer_iff, smul_vertex, mul_one, eq_comm, vertex_eq, inv_one, one_mul]
  simpa [h] using stabilizer_smul_eq_stabilizer_map_conj g (vertex φ 1)

theorem map_edge (g h : E) :
    Sym2.map (fun x ↦ h • x) (edge φ g) = edge φ (h * g) := by
  unfold edge
  rw [mul_assoc]
  rfl

theorem fixes_edge_iff (g h : E) :
    edge φ (h * g) = edge φ g ↔ g⁻¹ * h * g ∈ B.map of := by
  rw [eq_comm, edge_eq, mul_assoc]

theorem exists_edge {e : Sym2 (Vertex φ)} (he : e ∈ (graph φ).edgeSet) :
    ∃ g, edge φ g = e := by
  obtain ⟨x, y⟩ := e
  obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
  · exact ⟨g, rfl⟩
  · exact ⟨g, Sym2.eq_swap⟩

noncomputable def edgeEquiv : (E ⧸ B.map of) ≃ (graph φ).edgeSet := by
  refine quotientEquiv _ (fun g ↦ ⟨edge φ g, adj φ g⟩) ?_ ?_
  · intro g h
    exact Subtype.ext_iff.trans (edge_eq φ g h)
  · rintro ⟨e, he⟩
    obtain ⟨g, hg⟩ := exists_edge φ he
    exact ⟨g, Subtype.ext hg⟩

theorem no_reverse (g h : E) (ha : vertex φ g = vertex φ (h * t)) :
    vertex φ (g * t) ≠ vertex φ h := by
  intro hb
  have he : edge φ g = edge φ h := Sym2.eq_iff.mpr (Or.inr ⟨ha, hb⟩)
  exact vertex_ne φ h ((endpoints_eq φ ((edge_eq φ g h).mp he)).1.symm.trans ha)

/-- Labelling the same edge from the other endpoint exchanges B for A. -/
theorem incoming_eq (g h : E) :
    edge φ (g * t⁻¹) = edge φ (h * t⁻¹) ↔ g⁻¹ * h ∈ A.map of := by
  rw [edge_eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ g⁻¹]
  constructor
  · rintro ⟨b, hb, he⟩
    refine ⟨_, (φ.symm ⟨b, hb⟩).property, ?_⟩
    rw [equiv_symm_eq_conj, he]
    simp [mul_assoc]
  · rintro ⟨a, ha, he⟩
    exact ⟨_, (φ ⟨a, ha⟩).property, by rw [equiv_eq_conj, he]⟩

theorem fixes_incoming_iff (g h : E) :
    edge φ (h * g * t⁻¹) = edge φ (g * t⁻¹) ↔ g⁻¹ * h * g ∈ A.map of := by
  rw [eq_comm, incoming_eq, mul_assoc]

def out (g : E) (a : G) : (graph φ).neighborSet (vertex φ g) :=
  ⟨vertex φ (g * of a * t), by
    have ha := adj φ (g * of a)
    rw [vertex_mul_of] at ha
    exact ha⟩

def back (g : E) (a : G) : (graph φ).neighborSet (vertex φ g) :=
  ⟨vertex φ (g * of a * t⁻¹), by
    have ha := adj φ (g * of a * t⁻¹)
    rw [inv_mul_cancel_right, vertex_mul_of] at ha
    exact ha.symm⟩

theorem out_eq (g : E) (a b : G) :
    out φ g a = out φ g b ↔ a⁻¹ * b ∈ B := by
  have he := edge_eq φ (g * of a) (g * of b)
  rw [mul_inv_rev, mul_assoc (of a)⁻¹, inv_mul_cancel_left, ← map_inv, ← map_mul,
    Subgroup.mem_map_iff_mem (of_injective φ)] at he
  have hn := vertex_ne φ (g * of b)
  rw [vertex_mul_of] at hn
  simpa [edge, out, hn] using he

theorem back_eq (g : E) (a b : G) :
    back φ g a = back φ g b ↔ a⁻¹ * b ∈ A := by
  have he := incoming_eq φ (g * of a) (g * of b)
  rw [mul_inv_rev, mul_assoc (of a)⁻¹, inv_mul_cancel_left, ← map_inv, ← map_mul,
    Subgroup.mem_map_iff_mem (of_injective φ)] at he
  have hn := vertex_ne φ (g * of a * t⁻¹)
  rw [inv_mul_cancel_right, vertex_mul_of] at hn
  simpa [edge, back, hn] using he

theorem out_ne_back (g : E) (a b : G) : out φ g a ≠ back φ g b :=
  fun h ↦ no_reverse φ (g * of a) (g * of b * t⁻¹) (by simp) (congrArg Subtype.val h)

/-- The valence is the sum of the two indices, without finite-index hypotheses. -/
noncomputable def neighbors (g : E) :
    (G ⧸ B) ⊕ (G ⧸ A) ≃ (graph φ).neighborSet (vertex φ g) := by
  let f : (G ⧸ B) → (graph φ).neighborSet (vertex φ g) :=
    Quotient.lift (out φ g) fun _ _ h ↦ (out_eq φ g _ _).mpr (QuotientGroup.leftRel_apply.mp h)
  let k : (G ⧸ A) → (graph φ).neighborSet (vertex φ g) :=
    Quotient.lift (back φ g) fun _ _ h ↦ (back_eq φ g _ _).mpr (QuotientGroup.leftRel_apply.mp h)
  refine Equiv.ofBijective (Sum.elim f k) ⟨?_, ?_⟩
  · rintro (x | x) (y | y) he <;>
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x <;>
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    · exact congrArg Sum.inl (QuotientGroup.eq.mpr ((out_eq φ g a b).mp he))
    · exact (out_ne_back φ g a b he).elim
    · exact (out_ne_back φ g b a he.symm).elim
    · exact congrArg Sum.inr (QuotientGroup.eq.mpr ((back_eq φ g a b).mp he))
  · rintro ⟨_, h, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩
    · obtain ⟨a, ha⟩ := (vertex_eq φ _ _).mp he
      refine ⟨Sum.inl (a : G ⧸ B), Subtype.ext ?_⟩
      change vertex φ (g * of a * t) = _
      rw [ha, mul_inv_cancel_left]
    · obtain ⟨a, ha⟩ := (vertex_eq φ _ _).mp he
      refine ⟨Sum.inr (a : G ⧸ A), Subtype.ext ?_⟩
      change vertex φ (g * of a * t⁻¹) = _
      rw [ha, mul_inv_cancel_left, mul_inv_cancel_right]

end BassSerre.HNN
