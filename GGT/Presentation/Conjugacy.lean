/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Rotations

/-!
# Conjugacy geodesics and cyclic rotations

**Source.** Ciobanu, Hermiller, Holt and Rees,
[§1, p. 2](https://www.math.unl.edu/~shermiller2/webppr/conjugacylanguages.pdf#page=2)
distinguish conjugacy geodesics from cyclic geodesics. We allow infinite
generating families and express the cyclic condition using periodic windows.
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) {w : List (ι × Bool)}

/-- No word for a conjugate of the product is shorter. -/
def IsConjugacyGeodesic (w : List (ι × Bool)) : Prop :=
  ∀ z : G, w.length ≤ P.wordLength (z * P.wordProd w * z⁻¹)

theorem IsConjugacyGeodesic.isGeodesic {P : Generators G ι} (h : P.IsConjugacyGeodesic w) :
    P.IsGeodesic w :=
  Nat.le_antisymm (P.wordLength_wordProd_le _) (by simpa using h 1)

theorem isConjugacyGeodesic_rotate_iff {i : ℕ} (hi : i ≤ w.length) :
    P.IsConjugacyGeodesic (w.rotate i) ↔ P.IsConjugacyGeodesic w := by
  simp only [IsConjugacyGeodesic, List.length_rotate, P.wordProd_rotate w hi]
  set y := P.wordProd (w.take i)
  constructor
  · intro h z
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h (z * y)
  · intro h z
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h (z * y⁻¹)

/-- Every conjugacy geodesic is a cyclic geodesic. -/
theorem IsConjugacyGeodesic.hasLocalPowers {P : Generators G ι} (h : P.IsConjugacyGeodesic w) :
    P.HasLocalPowers w.length w := by
  rw [hasLocalPowers_length_iff]
  exact fun _ hi ↦ ((P.isConjugacyGeodesic_rotate_iff hi.le).mpr h).isGeodesic

end Group.Generators
