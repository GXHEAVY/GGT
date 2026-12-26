/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Star
public import GGT.Coxeter.Windows
public import GGT.Presentation.StablePowers

/-!
# A one-period test in right-angled Coxeter groups

**Sources.** [Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
describes reduced words in a graph product.
[Antolín and Minasyan, Proposition 3.13](https://arxiv.org/pdf/1111.2448#page=11)
identify parabolic normalisers. We use the singleton case to decide which
one-letter extensions of a cyclic geodesic are shortest.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (hr : M.IsRightAngled) {w : List (B × Bool)}

local notation "P" => cs.generators

/-- A letter that commutes with every generator occurring in the word. -/
def Floating (w : List (B × Bool)) (a : B × Bool) : Prop :=
  ∀ b ∈ w, Commute (cs.simple a.1) (cs.simple b.1)

include hr in
private theorem sandwich_iff {a b : B × Bool} {u : List (B × Bool)}
    (hl : (P).IsGeodesic (a :: u)) (hs : (P).IsGeodesic (u ++ [b])) :
    (P).IsGeodesic ((a :: u) ++ [b]) ↔ ¬(a.1 = b.1 ∧ cs.Floating (a :: u) b) := by
  rw [cs.generators_isGeodesic_iff, List.map_append, List.map_cons, List.map_singleton]
  rw [cs.generators_isGeodesic_iff, List.map_cons] at hl
  rw [cs.generators_isGeodesic_iff, List.map_append, List.map_singleton] at hs
  rw [cs.isReduced_sandwich_iff hl hs, Ne, MulAut.conj_apply, mul_inv_eq_iff_eq_mul,
    eq_comm, cs.simple_mul_wordProd_eq_iff hr _ hl]
  simp only [Floating, List.forall_mem_cons, List.forall_mem_map]

private theorem take_period {k i : ℕ} (hi : i < w.length) (hk : w.length ≤ k) :
    (w.periodicWindow k i).take w.length = w.rotate i := by
  rw [← w.periodicWindow_length hi, List.periodicWindow, List.take_take, Nat.min_eq_left hk,
    List.periodicWindow, List.take_drop, List.take_drop,
    w.take_repeatedWord_eq (n := w.length + 1)
      ((Nat.add_le_add_left hk _).trans (w.periodicWindow_bound k hi))
      (w.periodicWindow_bound _ hi)]

private theorem split_window {k i : ℕ} (hi : i < w.length) (hk : 0 < k)
    (h : (P).HasLocalPowers k w) :
    ∃ a u b, w.periodicWindow (k + 1) i = (a :: u) ++ [b] ∧
      (P).IsGeodesic (a :: u) ∧ (P).IsGeodesic (u ++ [b]) := by
  let z := (List.replicate (k + 1 + 1) w).flatten
  have hb := w.periodicWindow_bound (k + 1) hi
  have hm : k < (z.drop i).length := by
    rw [List.length_drop, show z.length = _ from w.length_repeatedWord _]
    omega
  have ht := List.take_succ_eq_append_getElem hm
  have hl := h (k + 1 + 1) i (i + k) (by omega) (by omega) (by omega)
  have hr := h (k + 1 + 1) (i + 1) (i + (k + 1)) (by omega) hb (by omega)
  rw [Nat.add_sub_cancel_left] at hl
  rw [show i + (k + 1) - (i + 1) = k by omega, ← List.drop_drop] at hr
  have hs : ((z.drop i).take (k + 1)).drop 1 = ((z.drop i).drop 1).take k :=
    by rw [Nat.add_comm k]; exact List.take_drop.symm
  rw [ht] at hs
  have he := List.length_take_of_le hm.le
  cases hu : (z.drop i).take k with
  | nil => simp [hu] at he; omega
  | cons a u =>
    refine ⟨a, u, (z.drop i)[k], ht.trans (by rw [hu]), ?_, ?_⟩
    · rw [Group.Generators.IsGeodesic, ← hu, he]
      exact hl
    · rw [hu, List.cons_append, List.drop_one, List.tail_cons] at hs
      rw [Group.Generators.IsGeodesic, hs, List.length_take_of_le
        (by rw [List.length_drop]; omega)]
      exact hr

include hr

/-- A cyclic geodesic extends at exactly the nonfloating letters. -/
theorem mem_geodesicOffsets_iff_not_floating (h : (P).HasLocalPowers w.length w)
    {i : ℕ} (hi : i < w.length) :
    i ∈ (P).geodesicOffsets (w.length + 1) w ↔ ¬cs.Floating w w[i] := by
  have hg := (cs.generators_isGeodesic_iff _).mp
    (((P).hasLocalPowers_length_iff w).mp h i hi)
  rw [cs.mem_geodesicOffsets_iff_rotated h hi, cs.generators_wordProd, Ne,
    MulAut.conj_apply, mul_inv_eq_iff_eq_mul, eq_comm,
    cs.simple_mul_wordProd_eq_iff hr _ hg]
  simp only [true_and, Floating, List.forall_mem_map, List.mem_rotate]

private theorem extend_window {k i : ℕ} (hi : i < w.length) (hk : w.length ≤ k)
    (h : (P).HasLocalPowers k w) (hf : ¬cs.Floating w w[i]) :
    (P).IsGeodesic (w.periodicWindow (k + 1) i) := by
  obtain ⟨a, u, b, he, hl, hs⟩ := cs.split_window hi (by omega) h
  rw [he, cs.sandwich_iff hr hl hs]
  have ht := take_period hi (Nat.le_succ_of_le hk)
  rw [he, List.take_append_of_le_length] at ht
  · have ha := List.head?_rotate hi
    rw [List.getElem?_eq_getElem hi, ← ht] at ha
    have heq : a = w[i] := by
      have hw : w.length ≠ 0 := by omega
      have hh : (List.take w.length (a :: u)).head? = some a := by
        cases hn : w.length
        · contradiction
        · rfl
      exact Option.some.inj (hh.symm.trans ha)
    rintro ⟨hab, hb⟩
    apply hf
    intro c hc
    rw [← heq, hab]
    have hm := (List.mem_rotate (n := i)).mpr hc
    rw [← ht] at hm
    exact hb c (List.mem_of_mem_take hm)
  · have hlen := w.length_periodicWindow (k + 1) hi
    rw [he, List.length_append, List.length_singleton] at hlen
    omega

/-- Once every window one longer than the period is shortest, no later
failure is possible in a right-angled system. -/
theorem rightAngled_local_iff_all :
    (P).HasLocalPowers (w.length + 1) w ↔ ∀ k, (P).HasLocalPowers k w := by
  refine ⟨fun h k ↦ ?_, fun h ↦ h _⟩
  have hg : (P).HasLocalPowers w.length w :=
    fun m i j hij hj hk ↦ h m i j hij hj (hk.trans (Nat.le_succ _))
  by_cases hk : k ≤ w.length
  · exact fun m i j hij hj ht ↦ hg m i j hij hj (ht.trans hk)
  replace hk := Nat.le_of_not_ge hk
  induction k, hk using Nat.le_induction with
  | base => exact hg
  | succ n hn ih =>
    rw [Group.Generators.hasLocalPowers_iff_windows]
    intro i hi
    have hf := (cs.mem_geodesicOffsets_iff_not_floating hr hg hi).mp
      (by rw [((P).geodesicOffsets_eq_range_iff _ _).mpr h]; exact Finset.mem_range.mpr hi)
    rw [(cs.extend_window hr hi hn ih hf).eq, w.length_periodicWindow _ hi]

end CoxeterSystem
