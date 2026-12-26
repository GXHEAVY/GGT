/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampConjugacy
public import GGT.Growth.LampSpeed
import GGT.Growth.RestrictedWreath
import GGT.Growth.UnitStepLength

/-!
# Bounding the cost of a closed lamp tour by the diameter of the support

**Sources.** Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26), separate travel
and adjustment costs. Mercier, [Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9),
minimises over conjugates. For stationary integer lamps we visit the lit sites
in an arbitrary order, allowing the starting site to vary.
-/

@[expose] public section

namespace RestrictedWreath

open Function Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- The sites with nonzero final lamp values. -/
noncomputable def lampSites (x : RestrictedWreath D Q) : Finset Q :=
  (show (mulSupport x.val.left).Finite from x.property).toFinset

@[simp] theorem mem_lampSites (x : RestrictedWreath D Q) (q : Q) :
    q ∈ lampSites x ↔ x.val.left q ≠ 1 := by
  simp [lampSites, mem_mulSupport]

theorem lampMass_eq_sum (x : RestrictedWreath D Q) :
    lampMass x = ∑ q ∈ lampSites x, (x.val.left q).toAdd.natAbs := by
  apply finsum_eq_sum_of_support_subset
  intro q hq
  apply (mem_lampSites _ _).mpr
  change (x.val.left q).toAdd.natAbs ≠ 0 at hq
  exact fun h ↦ hq (by rw [h]; rfl)

theorem card_lampSites_le_lampMass (x : RestrictedWreath D Q) :
    (lampSites x).card ≤ lampMass x := by
  rw [lampMass_eq_sum, show (lampSites x).card = ∑ _ ∈ lampSites x, (1 : ℕ) by simp]
  apply Finset.sum_le_sum
  intro q hq
  have h : (x.val.left q).toAdd ≠ 0 :=
    fun he ↦ (mem_lampSites _ _).mp hq (toAdd.injective he)
  omega

private noncomputable def clearLamp (x : RestrictedWreath D Q) (q : Q) :
    RestrictedWreath D Q := lamp D Q q (x.val.left q)⁻¹ * x

private theorem clearLamp_position (x : RestrictedWreath D Q) (q : Q) :
    (clearLamp x q).val.right = x.val.right := by simp [clearLamp]

private theorem clearLamp_sites (x : RestrictedWreath D Q) (q : Q) [DecidableEq Q] :
    lampSites (clearLamp x q) = (lampSites x).erase q := by
  ext i
  by_cases hi : i = q <;> simp [clearLamp, hi]

private theorem clearLamp_mass (x : RestrictedWreath D Q) (q : Q) :
    lampMass (clearLamp x q) + (x.val.left q).toAdd.natAbs = lampMass x := by
  simpa [clearLamp] using lampMass_lamp_mul q (x.val.left q)⁻¹ x

private theorem visit (x : RestrictedWreath D Q) (r q p : Q) :
    (P).wordLength (move D Q r⁻¹ * x * move D Q p) ≤
      B.wordLength (r⁻¹ * q) + (x.val.left q).toAdd.natAbs +
        (P).wordLength (move D Q q⁻¹ * clearLamp x q * move D Q p) := by
  have he : move D Q r⁻¹ * x * move D Q p =
      move D Q (r⁻¹ * q) * lamp D Q 1 (x.val.left q) *
        (move D Q q⁻¹ * clearLamp x q * move D Q p) := by
    conv_rhs =>
      rw [map_mul, map_inv _ q, ← mul_assoc, ← mul_assoc,
        mul_assoc (move _ _ r⁻¹), mul_assoc (move _ _ r⁻¹), move_lamp, mul_one,
        clearLamp, map_inv (lamp D Q q), mul_assoc _ _ (_ * x), mul_inv_cancel_left]
  rw [he]
  refine ((P).wordLength_mul_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine ((P).wordLength_mul_le _ _).trans (Nat.add_le_add (length_move _ _ _) ?_)
  exact (length_lamp _ _ _).trans_eq (Int.unitStep_length _)

/-- Visit every remaining lamp, with a final step to the designated endpoint. -/
private theorem route {s : Finset Q} {d : ℕ}
    (hd : ∀ a ∈ s, ∀ b ∈ s, B.wordLength (a⁻¹ * b) ≤ d)
    (x : RestrictedWreath D Q) (hx : x.val.right = 1) (hs : lampSites x ⊆ s)
    {r p : Q} (hr : r ∈ s) (hp : p ∈ s) :
    (P).wordLength (move D Q r⁻¹ * x * move D Q p) ≤
      lampMass x + ((lampSites x).card + 1) * d := by
  classical
  induction hn : (lampSites x).card using Nat.strong_induction_on generalizing x r with
  | ind n ih =>
    by_cases he : (lampSites x).Nonempty
    · obtain ⟨q, hq⟩ := he
      have hc : (lampSites (clearLamp x q)).card + 1 = n := by
        rw [clearLamp_sites, Finset.card_erase_add_one hq, hn]
      have ht := ih _ (Nat.lt_of_succ_le hc.le) (clearLamp x q)
        (by rw [clearLamp_position, hx])
        (by rw [clearLamp_sites]; exact (Finset.erase_subset _ _).trans hs) (hs hq) rfl
      refine (visit B x r q p).trans ?_
      rw [hc] at ht
      have hm := clearLamp_mass x q
      have hq' := hd r hr q (hs hq)
      rw [Nat.succ_mul]
      omega
    · have hx' : x = 1 := by
        apply Subtype.ext
        ext q
        · exact of_not_not fun h ↦ he ⟨q, (mem_lampSites _ _).mpr h⟩
        · exact hx
      rw [hx', mul_one, ← map_mul, lampMass_one, zero_add]
      exact (length_move _ _ _).trans ((hd _ hr _ hp).trans (Nat.le_mul_of_pos_left _ (by omega)))

variable {w : List ((Unit ⊕ κ) × Bool)} {d : ℕ}

/-- If every pair of lit sites is at distance at most `d`, pay at most `d` moves per site.
The basepoint need not itself be lit. -/
theorem length_le_lampMass_add_card_mul (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1)
    (hd : ∀ a ∈ lampSites ((P).wordProd w), ∀ b ∈ lampSites ((P).wordProd w),
      B.wordLength (a⁻¹ * b) ≤ d) :
    w.length ≤ lampMass ((P).wordProd w) + (lampSites ((P).wordProd w)).card * d := by
  classical
  have hc := (stationary_cyclic_iff_conjugacy Int.unitStep B hp).mp hw
  by_cases hn : 0 < w.length
  · obtain ⟨q, hq⟩ := exists_lit_of_stationary Int.unitStep B hc.isGeodesic hn hp
    let x := (P).wordProd w
    have hq' : q ∈ lampSites x := (mem_lampSites _ _).mpr hq
    have h := hc (move D Q q⁻¹)
    rw [← map_inv, inv_inv] at h
    refine h.trans ((visit B x q q q).trans ?_)
    have ht := route B hd (clearLamp x q) (by rw [clearLamp_position]; exact hp)
      (by rw [clearLamp_sites]; exact Finset.erase_subset _ _) hq' hq'
    rw [clearLamp_sites, Finset.card_erase_add_one hq'] at ht
    have hm := clearLamp_mass x q
    rw [inv_mul_cancel, Group.Generators.wordLength_one]
    change _ ≤ lampMass x + (lampSites x).card * d
    omega
  · omega

/-- The stable length cannot be less than a `1/(d+1)` share of the period. -/
theorem length_le_stableWordLength_mul (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1)
    (hd : ∀ a ∈ lampSites ((P).wordProd w), ∀ b ∈ lampSites ((P).wordProd w),
      B.wordLength (a⁻¹ * b) ≤ d) :
    (w.length : ℝ) ≤ (P).stableWordLength ((P).wordProd w) * (d + 1 : ℝ) := by
  rw [stableWordLength_eq_lampMass B _ hp, mul_add, mul_one, add_comm]
  have h := (length_le_lampMass_add_card_mul B hw hp hd).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right d (card_lampSites_le_lampMass _)) _)
  exact_mod_cast h

/-- If a particular pair is closer than `d`, place them consecutively to save the difference. -/
theorem length_add_diameter_le_of_pair (hw : (P).HasLocalPowers w.length w)
    (hp : ((P).wordProd w).val.right = 1)
    (hd : ∀ a ∈ lampSites ((P).wordProd w), ∀ b ∈ lampSites ((P).wordProd w),
      B.wordLength (a⁻¹ * b) ≤ d)
    {p q : Q} (h₁ : p ∈ lampSites ((P).wordProd w)) (h₂ : q ∈ lampSites ((P).wordProd w))
    (hne : p ≠ q) :
    w.length + d ≤ lampMass ((P).wordProd w) + (lampSites ((P).wordProd w)).card * d +
      B.wordLength (p⁻¹ * q) := by
  classical
  let x := (P).wordProd w
  let y := clearLamp x p
  have hc := (stationary_cyclic_iff_conjugacy Int.unitStep B hp).mp hw (move D Q p⁻¹)
  rw [← map_inv, inv_inv] at hc
  have hq : q ∈ lampSites y := by
    dsimp only [y]
    rw [clearLamp_sites]
    exact Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  have hy : lampSites y ⊆ lampSites x := by
    dsimp only [y]
    rw [clearLamp_sites]
    exact Finset.erase_subset _ _
  have ht := route B hd (clearLamp y q)
    (by dsimp only [y]; rw [clearLamp_position, clearLamp_position]; exact hp)
    (by rw [clearLamp_sites]; exact (Finset.erase_subset _ _).trans hy) h₂ h₁
  rw [clearLamp_sites, Finset.card_erase_add_one hq] at ht
  have ha := (visit B y p q p).trans (Nat.add_le_add_left ht _)
  have hb := hc.trans ((visit B x p p p).trans (Nat.add_le_add_left ha _))
  rw [inv_mul_cancel, Group.Generators.wordLength_one] at hb
  have hm := clearLamp_mass y q
  have hm' : lampMass y + (x.val.left p).toAdd.natAbs = lampMass x := clearLamp_mass x p
  have hy' : (lampSites y).card + 1 = (lampSites x).card := by
    dsimp only [y]
    rw [clearLamp_sites, Finset.card_erase_add_one h₁]
  change _ ≤ lampMass x + (lampSites x).card * d + _
  rw [← hy', Nat.succ_mul]
  omega

end RestrictedWreath
