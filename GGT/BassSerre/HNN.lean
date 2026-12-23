/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Cut
public import GGT.BassSerre.Incidence
public import Mathlib.GroupTheory.HNNExtension

/-!
# The Bass–Serre tree of an HNN extension

**Source.** *Groups acting on trees*,
[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
With Mathlib's relation `t a = φ(a) t`, the edge from `gG` to `gtG` has label `gB`.
We use the universal property to separate endpoints by cuts.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension SimpleGraph MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

abbrev base : Subgroup E := (of : G →* E).range

abbrev Vertex := E ⧸ base φ

def vertex (g : E) : Vertex φ := (g : E ⧸ base φ)

theorem vertex_eq (g h : E) : vertex φ g = vertex φ h ↔ g⁻¹ * h ∈ base φ :=
  QuotientGroup.eq

@[simp] theorem vertex_mul_of (g : E) (a : G) : vertex φ (g * of a) = vertex φ g :=
  ((vertex_eq φ _ _).mpr (by rw [inv_mul_cancel_left]; exact ⟨a, rfl⟩)).symm

@[simp] theorem smul_vertex (g h : E) : g • vertex φ h = vertex φ (g * h) := rfl

/-- Every vertex is a translate of the coset of the base group. -/
theorem exists_vertex (v : Vertex φ) : ∃ g : E, vertex φ g = v :=
  QuotientGroup.mk_surjective v

/-- The stable letter shifts the labelling and flips precisely the bits in the image of B. -/
private def ρ : E →* Equiv.Perm (E → Prop) :=
  lift ((shift E).comp of) (flipOn (B.map of) * shift E t) (by
    intro a
    simp only [MonoidHom.comp_apply, mul_assoc, ← map_mul, t_mul_of]
    rw [map_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    apply Equiv.ext
    intro f
    funext z
    change ((z ∈ B.map (of : G →* E)) ≠ f (z * of (φ a : G))) =
      ((z * of (φ a : G) ∈ B.map of) ≠ f (z * of (φ a : G)))
    rw [Subgroup.mul_mem_cancel_right _ (Subgroup.mem_map_of_mem of (φ a).property)])

private theorem label_eq (g : E) (f k : E → Prop) (z : E) :
    ρ φ g f z = ρ φ g k z ↔ f (z * g) = k (z * g) := by
  induction g using HNNExtension.induction_on generalizing f k z with
  | of a => simp only [ρ, lift_of]; rfl
  | t =>
    simp only [ρ, lift_t]
    change ((z ∈ B.map (of : G →* E)) ≠ f (z * t)) =
      ((z ∈ B.map of) ≠ k (z * t)) ↔ _
    by_cases hz : z ∈ B.map (of : G →* E) <;> simp [hz, not_iff_not]
  | mul a b ha hb => rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb, mul_assoc]
  | inv a ha =>
    have h := ha (ρ φ a⁻¹ f) (ρ φ a⁻¹ k) (z * a⁻¹)
    simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply, inv_mul_cancel_right] using h.symm

private def label : Vertex φ → (E → Prop) :=
  Quotient.lift (fun g ↦ ρ φ g (fun _ ↦ False)) (by
    intro x y h
    obtain ⟨a, ha⟩ := (vertex_eq φ x y).mp (Quotient.sound h)
    have he : y = x * of a := by rw [ha, mul_inv_cancel_left]
    rw [he, map_mul, Equiv.Perm.mul_apply]
    simp only [ρ, lift_of]
    rfl)

private theorem separates (g z : E) :
    label φ (vertex φ g) z ≠ label φ (vertex φ (g * t)) z ↔ z * g ∈ B.map of := by
  change ρ φ g (fun _ ↦ False) z ≠ ρ φ (g * t) (fun _ ↦ False) z ↔ _
  rw [map_mul, Equiv.Perm.mul_apply, ne_eq, label_eq]
  simp only [ρ, lift_t]
  change (False ≠ ((z * g ∈ B.map (of : G →* E)) ≠ False)) ↔ _
  simp

theorem vertex_ne (g : E) : vertex φ g ≠ vertex φ (g * t) := by
  have h := (separates φ g g⁻¹).mpr (by simp)
  exact fun he ↦ h (congrArg (fun v ↦ label φ v g⁻¹) he)

def graph : SimpleGraph (Vertex φ) where
  Adj x y := ∃ g, x = vertex φ g ∧ y = vertex φ (g * t) ∨
    x = vertex φ (g * t) ∧ y = vertex φ g
  symm := ⟨by
    rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro _ ⟨g, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact vertex_ne φ g h
    · exact vertex_ne φ g h.symm⟩

theorem adj (g : E) : (graph φ).Adj (vertex φ g) (vertex φ (g * t)) :=
  ⟨g, Or.inl ⟨rfl, rfl⟩⟩

theorem connected : (graph φ).Connected := by
  have reach (g h : E) : (graph φ).Reachable (vertex φ h) (vertex φ (h * g)) := by
    induction g using HNNExtension.induction_on generalizing h with
    | of a => rw [vertex_mul_of]
    | t => exact (adj φ h).reachable
    | mul x y hx hy => rw [← mul_assoc]; exact (hx h).trans (hy _)
    | inv x hx => simpa only [inv_mul_cancel_right] using (hx (h * x⁻¹)).symm
  constructor
  intro x y
  obtain ⟨g, rfl⟩ := exists_vertex φ x
  obtain ⟨h, rfl⟩ := exists_vertex φ y
  simpa using reach (g⁻¹ * h) g

def edge (g : E) : Sym2 (Vertex φ) := s(vertex φ g, vertex φ (g * t))

/-- Right multiplication by an element of B fixes both endpoints. -/
theorem endpoints_eq {g h : E} (hm : g⁻¹ * h ∈ B.map of) :
    vertex φ g = vertex φ h ∧ vertex φ (g * t) = vertex φ (h * t) := by
  obtain ⟨b, hb, he⟩ := hm
  have e : h = g * of b := by rw [he, mul_inv_cancel_left]
  rw [e, mul_assoc g (of b), of_mul_t (φ := φ) (⟨b, hb⟩ : B), ← mul_assoc]
  simp

/-- Reading one bit recovers the coset label even from an unordered pair. -/
theorem edge_eq (g h : E) : edge φ g = edge φ h ↔ g⁻¹ * h ∈ B.map of := by
  rw [edge, edge, Sym2.eq_iff]
  constructor
  · have hn := (separates φ g g⁻¹).mpr (by simp)
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · apply (separates φ h g⁻¹).mp
      rwa [← h₁, ← h₂]
    · apply (separates φ h g⁻¹).mp
      rw [← h₁, ← h₂]
      exact hn.symm
  · exact fun hm ↦ Or.inl (endpoints_eq φ hm)

theorem isTree : (graph φ).IsTree := by
  refine ⟨connected φ, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  have bridge (e : E) : (graph φ).IsBridge (edge φ e) := by
    refine isBridge_of_cut (fun v ↦ label φ v e⁻¹) ((separates φ e e⁻¹).mpr (by simp)) ?_
    rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h
    · exact ((edge_eq φ e g).mpr ((separates φ g e⁻¹).mp h)).symm
    · exact Sym2.eq_swap.trans ((edge_eq φ e g).mpr ((separates φ g e⁻¹).mp h.symm)).symm
  rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact bridge g
  · rw [Sym2.eq_swap]
    exact bridge g

end BassSerre.HNN
