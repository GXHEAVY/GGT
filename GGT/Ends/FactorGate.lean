/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.LocalGate
public import GGT.Ends.WallProduct
public import GGT.Ends.BoxProd

/-!
# Projection to a slice of a Cartesian product

**Sources.** Lyons and Peres,
[Exercise 7.5](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259),
ask for the one-end result on products of two infinite connected graphs. Bowditch,
[Ex11.4](https://bhbowditch.com/papers/median-algebras.pdf#page=113),
describes product orientations. We compare two tests for projection, without
local finiteness. The second uses the indicated product coordinates.
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V U ι κ : Type*} {D : SimpleGraph V} {E : SimpleGraph U}

def sliceGate (o : U) (x : V × U) : V × U := (x.1, o)

theorem Connected.isGate_slice (c : D.Connected) (d : E.Connected) (o : U) (x : V × U) :
    (D □ E).IsGate (univ ×ˢ {o}) x (sliceGate o x) := by
  refine ⟨⟨mem_univ _, rfl⟩, fun y hy ↦ ?_⟩
  have he : y.2 = o := hy.2
  rw [c.mem_vertexInterval_boxProd d, c.mem_vertexInterval, d.mem_vertexInterval, he]
  simp [sliceGate]

/-- Every infinite subset approaches the unique end. -/
theorem Connected.approachesEnd_boxProd [Infinite V] [Infinite U]
    (c : D.Connected) (d : E.Connected) (e : (D □ E).end) {s : Set (V × U)}
    (hs : s.Infinite) : ApproachesEnd s e := by
  intro K
  obtain ⟨C, hC⟩ := c.boxProd_exterior d K
  have hf : C.suppᶜ.Finite :=
    ((K.finite_toSet.image _).prod (K.finite_toSet.image _)).subset hC
  have he : e.val (op K) = C := (ComponentCompl.unique_infinite hf).unique
    (end_component_infinite e K) (Set.infinite_of_finite_compl hf)
  rw [he]
  by_contra! h
  exact hs (hf.subset h)

theorem Connected.not_mapsEnd_fst [Infinite V] [Infinite U]
    (c : D.Connected) (d : E.Connected) (e : (D □ E).end)
    {X : Type*} {H : SimpleGraph X} (f : V → X) (u : H.end) :
    ¬ MapsEnd (fun x ↦ f x.1) e u := by
  obtain ⟨a⟩ := c.nonempty
  intro hm
  apply hm.not_approaches_fibre (f a)
  apply c.approachesEnd_boxProd d
  have hi : Function.Injective (Prod.mk a : U → V × U) := fun _ _ h ↦ (Prod.mk.inj h).2
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨_, rfl⟩
  rfl

theorem Connected.sliceGate_mapsEnd_iff [Infinite V]
    (c : D.Connected) (d : E.Connected) (o : U) :
    (∀ e : (D □ E).end, MapsEnd (sliceGate o) e e) ↔ Finite U := by
  constructor
  · intro hm
    by_contra h
    let : Infinite U := ⟨h⟩
    obtain ⟨e⟩ := (Nat.card_eq_one_iff_unique.mp (c.card_ends_boxProd d)).2
    exact c.not_mapsEnd_fst d e (fun x ↦ (x, o)) e (hm e)
  · intro h
    apply IsGate.mapsEnd_of_finite (c.boxProd d) (c.isGate_slice d o)
    intro a
    apply (finite_range (Prod.mk a.1 : U → V × U)).subset
    rintro ⟨x, y⟩ he
    exact ⟨y, Prod.ext (congrArg Prod.fst he).symm rfl⟩

namespace WallDual

variable {W : V → Set ι} {T : U → Set κ} {r : Set ι} {t : Set κ}

theorem gateRow_slice [Nonempty V] (hr : Consistent W r) (T : U → Set κ) (o : U) :
    gateRow (productWalls W T) (univ ×ˢ {o}) (sumRow r t) = sumRow r (T o) := by
  have h₁ : gateRow W univ r = r := by
    ext i
    obtain ⟨x, hx, _⟩ := hr i i
    exact (agree_gateRow _ _ _ i).mpr ⟨x, mem_univ _, hx⟩
  have h₂ : gateRow T {o} t = T o := by
    ext j
    simp only [gateRow, mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, side]
    tauto
  rw [gateRow_product univ_nonempty (singleton_nonempty _), h₁, h₂]

theorem gateRow_slice_iff [Nonempty V] (W : V → Set ι) (T : U → Set κ) (o : U) :
    (∀ b : Boundary (productWalls W T),
      gateRow (productWalls W T) (univ ×ˢ {o}) b.val ∉ range (productWalls W T)) ↔
      IsEmpty (Boundary T) := by
  constructor
  · intro h
    refine ⟨fun b ↦ ?_⟩
    let : Nonempty U := ⟨o⟩
    obtain ⟨a⟩ := ‹Nonempty V›
    have ha : Consistent W (W a) := fun _ _ ↦ ⟨a, Iff.rfl, Iff.rfl⟩
    apply h ⟨sumRow (W a) b.val, ha.boxProd b.property.1,
      fun he ↦ b.property.2 (sumRow_mem_range.mp he).2⟩
    exact ⟨(a, o), (gateRow_slice ha T o).symm⟩
  · intro h b
    let r := Sum.inl ⁻¹' b.val
    let t := Sum.inr ⁻¹' b.val
    have he : b.val = sumRow r t := by ext (i | i) <;> rfl
    have hr : Consistent W r := by
      intro i j
      obtain ⟨x, hx, hy⟩ := b.property.1 (.inl i) (.inl j)
      exact ⟨x.1, hx, hy⟩
    have ht : Consistent T t := by
      intro i j
      obtain ⟨x, hx, hy⟩ := b.property.1 (.inr i) (.inr j)
      exact ⟨x.2, hx, hy⟩
    rw [he, gateRow_slice hr, sumRow_mem_range]
    intro ha
    apply b.property.2
    rw [he, sumRow_mem_range]
    exact ⟨ha.1, Classical.byContradiction fun hn ↦ h.false ⟨t, ht, hn⟩⟩

end WallDual
end SimpleGraph
