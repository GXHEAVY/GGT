/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampVisit
public import GGT.Presentation.Conjugacy

/-!
# Stationary cyclic geodesics with abelian lamps

**Source.** Mercier, [Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9),
computes conjugacy length by minimising a walk and lamp costs. For stationary
words with abelian lamps we compare words directly by cutting at a lit site.
This works with arbitrary generating families on both factors.
-/

@[expose] public section

namespace RestrictedWreath

variable {D Q ι κ : Type*} [CommGroup D] [Group Q]
  (A : Group.Generators D ι) (B : Group.Generators Q κ)
  {w : List ((ι ⊕ κ) × Bool)}

local notation "P" => generators A B

/-- A shortest closed tour starting at a lit site minimises length up to conjugacy. -/
theorem isConjugacyGeodesic_of_lit (hw : (P).IsGeodesic w)
    (hp : ((P).wordProd w).val.right = 1) (hl : ((P).wordProd w).val.left 1 ≠ 1) :
    (P).IsConjugacyGeodesic w := by
  intro z
  rw [← hw.eq]
  exact wordLength_le_conj_of_lit A B hp hl z

/-- A nonempty shortest stationary word leaves some lamp lit. -/
theorem exists_lit_of_stationary (hw : (P).IsGeodesic w) (hne : 0 < w.length)
    (hp : ((P).wordProd w).val.right = 1) : ∃ q, ((P).wordProd w).val.left q ≠ 1 := by
  by_contra! h
  have he : (P).wordProd w = 1 := by
    apply Subtype.ext
    ext i
    · exact h i
    · exact hp
  have hzero := hw.eq
  rw [he] at hzero
  simp at hzero
  omega

/-- Among words with stationary cursor the cyclic geodesics are precisely the
conjugacy geodesics. If any lamp is lit, rotate to a visit to that site. -/
theorem stationary_cyclic_iff_conjugacy (hp : ((P).wordProd w).val.right = 1) :
    (P).HasLocalPowers w.length w ↔ (P).IsConjugacyGeodesic w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hasLocalPowers⟩
  by_cases hne : 0 < w.length
  · have hall := ((P).hasLocalPowers_length_iff w).mp h
    have hw : (P).IsGeodesic w := by simpa using hall 0 hne
    obtain ⟨q, hq⟩ := exists_lit_of_stationary A B hw hne hp
    obtain ⟨u, v, he, hu⟩ := exists_split_of_lit A B w hq
    have hi : u.length ≤ w.length := by simp [he]
    have ht : ((P).wordProd (w.take u.length)).val.right = q := by simpa [he] using hu
    have hg : (P).IsGeodesic (w.rotate u.length) := by
      rcases hi.eq_or_lt with heq | hlt
      · simpa [heq] using hw
      · exact hall _ hlt
    apply ((P).isConjugacyGeodesic_rotate_iff hi).mp
    apply isConjugacyGeodesic_of_lit A B hg
    · rw [(P).wordProd_rotate w hi]
      simp [hp]
    · rw [(P).wordProd_rotate w hi]
      simpa [hp, ht, mul_comm] using hq
  · intro z
    omega

end RestrictedWreath
