/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.CosetGraph
public import GGT.Combinatorics.Bridge

/-!
# Separating the endpoints of a coset edge

**Source.** *Groups acting on trees*,
[Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
The notes use normal forms. Here we use the universal property to act on binary
labellings of the group. For each edge, one coordinate changes value precisely
when that edge is crossed. Thus every edge is a bridge.
-/

@[expose] public section

namespace BassSerre

open SimpleGraph

variable {G : Type*} [Group G]

/-- Right multiplication on the argument gives a left action on labellings. -/
def shift (G : Type*) [Group G] : G →* Equiv.Perm (G → Prop) where
  toFun g :=
    { toFun := fun f x ↦ f (x * g)
      invFun := fun f x ↦ f (x * g⁻¹)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp }
  map_one' := by ext; simp
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro f
    funext x
    exact congrArg f (mul_assoc x g h).symm

def toggle (C : Subgroup G) (f : G → Prop) (x : G) : Prop :=
  (x ∈ C) ≠ f x

theorem toggle_twice (C : Subgroup G) (f : G → Prop) (x : G) :
    toggle C (toggle C f) x = f x := by
  unfold toggle
  by_cases h : x ∈ C <;> simp [h]

def flipOn (C : Subgroup G) : Equiv.Perm (G → Prop) where
  toFun := toggle C
  invFun := toggle C
  left_inv f := funext (toggle_twice C f)
  right_inv f := funext (toggle_twice C f)

/-- Conjugate the shift by flipping the labels on the common subgroup. -/
def twistedShift (C : Subgroup G) : G →* Equiv.Perm (G → Prop) :=
  (MulAut.conj (flipOn C)).toMonoidHom.comp (shift G)

private theorem twisted_apply (C : Subgroup G) (g : G) (f : G → Prop) (x : G) :
    twistedShift C g f x = ((x ∈ C) ≠ ((x * g ∈ C) ≠ f (x * g))) := rfl

/-- The two representations agree on the subgroup used for amalgamation. -/
theorem twistedShift_eq {C : Subgroup G} {g : G} (hg : g ∈ C) :
    twistedShift C g = shift G g := by
  apply Equiv.ext
  intro f
  funext x
  rw [twisted_apply, C.mul_mem_cancel_right hg]
  change _ = f (x * g)
  by_cases hx : x ∈ C <;> simp [hx]

private theorem twisted_fixed (C : Subgroup G) (g : G) :
    twistedShift C g (fun x ↦ x ∈ C) = (fun x ↦ x ∈ C) := by
  funext x
  simp [twisted_apply]

/-- If a function on the vertices changes value only across a given edge, that
edge separates its endpoints. -/
theorem isBridge_of_cut {V X : Type*} {D : SimpleGraph V} {x y : V}
    (c : V → X) (h : c x ≠ c y)
    (hc : ∀ u v, D.Adj u v → c u ≠ c v → s(u, v) = s(x, y)) : D.IsBridge s(x, y) := by
  exact SimpleGraph.isBridge_of_labelling c h hc

variable (A B : Subgroup G) (ρ : G →* Equiv.Perm (G → Prop))

private def label (S : Subgroup G) (f : G → Prop) (hf : ∀ g ∈ S, ρ g f = f) :
    (G ⧸ S) → (G → Prop) :=
  Quotient.lift (fun g ↦ ρ g f) (by
    intro x y h
    have hm := hf (x⁻¹ * y) ((QuotientGroup.eq).mp (Quotient.sound h))
    have e := congrArg (ρ x) hm
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at e
    exact e.symm)

variable (ht : A ⊔ B = ⊤) (ha : ∀ a ∈ A, ρ a = shift G a)
    (hb : ∀ b ∈ B, ρ b = twistedShift (A ⊓ B) b)

include ht ha hb

private theorem label_eq (g : G) (f k : G → Prop) (z : G) :
    ρ g f z = ρ g k z ↔ f (z * g) = k (z * g) := by
  refine factor_induction A B ht
    (P := fun a ↦ ∀ u v : G → Prop, ρ a u z = ρ a v z ↔ u (z * a) = v (z * a))
    ?_ ?_ g f k
  · simp
  intro x a h ih u v
  rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, ← mul_assoc]
  rcases h with h | h
  · rw [ha a h]
    rfl
  · rw [hb a h, twisted_apply, twisted_apply]
    by_cases h₁ : z * x ∈ A ⊓ B <;> by_cases h₂ : z * x * a ∈ A ⊓ B <;>
      simp [h₁, h₂, not_iff_not]

/-- The universal property supplies the representation in both free products
and amalgamated products. -/
theorem isTree_of_shift : (graph A B).IsTree := by
  refine ⟨connected A B ht, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  have bridge (e : G) : (graph A B).IsBridge (edge A B e) := by
    let L := label ρ A (fun _ ↦ False) (by intro g hg; rw [ha g hg]; rfl)
    let R := label ρ B (fun x ↦ x ∈ A ⊓ B)
      (by intro g hg; rw [hb g hg]; exact twisted_fixed _ _)
    let c := fun v : Vertex A B ↦ Sum.elim L R v e⁻¹
    have sep (g : G) : c (left A B g) ≠ c (right A B g) ↔ edge A B e = edge A B g := by
      change ρ g (fun _ ↦ False) e⁻¹ ≠ ρ g (fun x ↦ x ∈ A ⊓ B) e⁻¹ ↔ _
      rw [ne_eq, label_eq A B ρ ht ha hb, edge_eq]
      simp
    refine isBridge_of_cut c ((sep e).mpr rfl) ?_
    rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h
    · exact ((sep g).mp h).symm
    · exact Sym2.eq_swap.trans ((sep g).mp h.symm).symm
  rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact bridge g
  · rw [Sym2.eq_swap]
    exact bridge g

end BassSerre
