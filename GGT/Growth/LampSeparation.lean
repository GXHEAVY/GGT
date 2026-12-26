/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampTravel
public import GGT.Growth.LampDiameter

/-!
# Separated lamps force travel

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate the travel cost from the lamp cost. We cut a closed walk at its
first visits to a separated set of sites and bound each intervening length.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

private def visits (r : Q) (w : List ((Unit ⊕ κ) × Bool)) (s : Finset Q) : Prop :=
  ∀ q ∈ s, ∃ i ≤ w.length, r * ((P).wordProd (w.take i)).val.right = q

private theorem first_visit [DecidableEq Q] (r : Q) (w : List ((Unit ⊕ κ) × Bool))
    (s : Finset Q) (hv : visits B r w s) (hne : s.Nonempty) :
    ∃ q ∈ s, ∃ u v, w = u ++ v ∧ r * ((P).wordProd u).val.right = q ∧
      visits B q v (s.erase q) := by
  classical
  have h : ∃ i ≤ w.length, r * ((P).wordProd (w.take i)).val.right ∈ s := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, hi, he⟩ := hv q hq
    exact ⟨i, hi, he.symm ▸ hq⟩
  let i := Nat.find h
  let q := r * ((P).wordProd (w.take i)).val.right
  have hq : q ∈ s := (Nat.find_spec h).2
  refine ⟨q, hq, w.take i, w.drop i, (List.take_append_drop _ _).symm, rfl, ?_⟩
  intro a ha
  have ha' := (Finset.mem_erase.mp ha).2
  obtain ⟨j, hj, he⟩ := hv a ha'
  have hi : i ≤ j := Nat.find_min' h ⟨hj, he.symm ▸ ha'⟩
  refine ⟨j - i, by rw [List.length_drop]; omega, ?_⟩
  have ht : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_of_le hi]
  rw [ht, Group.Generators.wordProd_append] at he
  exact (mul_assoc _ _ _).trans he

variable {d : ℕ} {s : Finset Q}

private theorem visit_cost (r q : Q) (w : List ((Unit ⊕ κ) × Bool))
    (hw : r * ((P).wordProd w).val.right = q) (hd : d ≤ B.wordLength (r⁻¹ * q)) :
    lampCount w + d ≤ w.length := by
  rw [← hw, inv_mul_cancel_left] at hd
  exact (Nat.add_le_add_left hd _).trans (lampCount_add_cursor_le B w)

private theorem separated_cost (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → d ≤ B.wordLength (a⁻¹ * b))
    (p : Q) (hp : p ∈ s) (r : Q) (hr : r ∈ s) (w : List ((Unit ⊕ κ) × Bool))
    (hw : r * ((P).wordProd w).val.right = p)
    (t : Finset Q) (ht : t ⊆ s) (h₁ : r ∉ t) (h₂ : p ∉ t) (hne : r = p → t.Nonempty)
    (hv : visits B r w t) :
    lampCount w + (t.card + 1) * d ≤ w.length := by
  classical
  induction hn : t.card using Nat.strong_induction_on generalizing r w t with
  | ind n ih =>
    by_cases h : t.Nonempty
    · obtain ⟨q, hq, u, v, rfl, hu, hv'⟩ := first_visit B r w t hv h
      have hc : (t.erase q).card + 1 = n := (Finset.card_erase_add_one hq).trans hn
      have hq' : q ∈ s := ht hq
      have hu' := visit_cost B r q u hu (hd r hr q hq' (fun h ↦ h₁ (h ▸ hq)))
      have hv'' : q * ((P).wordProd v).val.right = p := by
        rw [← hu, mul_assoc]
        rw [Group.Generators.wordProd_append] at hw
        exact hw
      have hne' : q = p → (t.erase q).Nonempty := fun he ↦ (h₂ (he ▸ hq)).elim
      have hb := ih _ (Nat.lt_of_succ_le hc.le) q hq' v hv'' (t.erase q)
        ((Finset.erase_subset _ _).trans ht) (Finset.notMem_erase _ _)
        (fun ha ↦ h₂ (Finset.mem_erase.mp ha).2) hne' hv' rfl
      rw [hc] at hb
      rw [lampCount_append, List.length_append, Nat.succ_mul]
      omega
    · have he : r ≠ p := fun he ↦ h (hne he)
      rw [← hn, Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,
        zero_add, one_mul]
      exact visit_cost B r p w hw (hd r hr p hp he)

/-- For a stationary configuration, every separated subset of at least two lit sites
forces a closed tour with at least as many legs as sites. -/
theorem lampMass_add_card_mul_le_wordLength (x : RestrictedWreath D Q) (hx : x.val.right = 1)
    (hs : s ⊆ lampSites x) (hc : 2 ≤ s.card)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → d ≤ B.wordLength (a⁻¹ * b)) :
    lampMass x + s.card * d ≤ (P).wordLength x := by
  classical
  obtain ⟨w, hw, rfl⟩ := (P).exists_isGeodesic x
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨u, v, rfl, hu⟩ := exists_split_of_lit Int.unitStep B w
    ((mem_lampSites _ _).mp (hs hp))
  have hrot : (P).wordProd (v ++ u) =
      ((P).wordProd u)⁻¹ * (P).wordProd (u ++ v) * (((P).wordProd u)⁻¹)⁻¹ := by
    rw [inv_inv, (P).wordProd_append, (P).wordProd_append, inv_mul_cancel_left]
  have hpos : p * ((P).wordProd (v ++ u)).val.right = p := by simp [hrot, hx]
  have hv : visits B p (v ++ u) (s.erase p) := by
    intro q hq
    have ht : ((P).wordProd (v ++ u)).val.left (p⁻¹ * q) ≠ 1 := by
      rw [hrot, conj_left_of_stationary hx]
      simpa [hu] using (mem_lampSites _ _).mp (hs (Finset.mem_erase.mp hq).2)
    obtain ⟨a, b, he, ha⟩ := exists_split_of_lit Int.unitStep B _ ht
    refine ⟨a.length, by simp [he], ?_⟩
    simp [he, ha]
  have hcard := Finset.card_erase_add_one hp
  have hn : (s.erase p).Nonempty := Finset.card_pos.mp (by omega)
  have h := separated_cost B hd p hp p hp _ hpos (s.erase p) (Finset.erase_subset _ _)
    (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) (fun _ ↦ hn) hv
  rw [lampCount_append, hcard, List.length_append] at h
  rw [lampMass_wordProd B hw, hw.eq, lampCount_append, List.length_append]
  omega

theorem card_lampSites_eq_lampMass_iff (x : RestrictedWreath D Q) :
    (lampSites x).card = lampMass x ↔
      ∀ q ∈ lampSites x, (x.val.left q).toAdd.natAbs = 1 := by
  have h (q : Q) (hq : q ∈ lampSites x) : 1 ≤ (x.val.left q).toAdd.natAbs := by
    have h' : (x.val.left q).toAdd ≠ 0 :=
      fun he ↦ (mem_lampSites _ _).mp hq (toAdd.injective he)
    omega
  rw [lampMass_eq_sum, show (lampSites x).card = ∑ _ ∈ lampSites x, (1 : ℕ) by simp,
    Finset.sum_eq_sum_iff_of_le h]
  simp only [eq_comm]

/-- For two or more lit sites, equality in the diameter bound means unit lamp
magnitudes and equal distances between every two distinct lit sites. -/
theorem length_eq_stableWordLength_mul_iff {w : List ((Unit ⊕ κ) × Bool)}
    (hw : (P).HasLocalPowers w.length w) (hp : ((P).wordProd w).val.right = 1)
    (hc : 2 ≤ (lampSites ((P).wordProd w)).card) (hd₀ : 0 < d)
    (hd : ∀ a ∈ lampSites ((P).wordProd w), ∀ b ∈ lampSites ((P).wordProd w),
      B.wordLength (a⁻¹ * b) ≤ d) :
    (w.length : ℝ) = (P).stableWordLength ((P).wordProd w) * (d + 1 : ℝ) ↔
      (∀ q ∈ lampSites ((P).wordProd w), (((P).wordProd w).val.left q).toAdd.natAbs = 1) ∧
      ∀ a ∈ lampSites ((P).wordProd w), ∀ b ∈ lampSites ((P).wordProd w),
        a ≠ b → B.wordLength (a⁻¹ * b) = d := by
  rw [stableWordLength_eq_lampMass B _ hp, mul_add, mul_one, add_comm,
    ← card_lampSites_eq_lampMass_iff]
  norm_cast
  have hu := length_le_lampMass_add_card_mul B hw hp hd
  constructor
  · intro he
    have hm := card_lampSites_le_lampMass ((P).wordProd w)
    have he' : (lampSites ((P).wordProd w)).card = lampMass ((P).wordProd w) := by
      refine hm.antisymm (Nat.le_of_mul_le_mul_right ?_ hd₀)
      omega
    refine ⟨he', ?_⟩
    intro a ha b hb hn
    have h := length_add_diameter_le_of_pair B hw hp hd ha hb hn
    rw [he'] at h
    exact (hd a ha b hb).antisymm (by omega)
  · rintro ⟨he, hsep⟩
    have hl := lampMass_add_card_mul_le_wordLength B _ hp (Finset.Subset.refl _) hc
      (fun a ha b hb hn ↦ (hsep a ha b hb hn).ge)
    rw [he] at hu hl
    exact hu.antisymm (hl.trans ((P).wordLength_wordProd_le _))

end RestrictedWreath
