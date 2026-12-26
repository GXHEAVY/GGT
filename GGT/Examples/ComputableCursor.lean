/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.ComputableApprox
public import GGT.Examples.DelayedWordProblem
import GGT.Computability.List
import Mathlib.Tactic.FinCases

/-!
# Computability of the diagonal cursor word test

**Source.** Brieussel and Zheng,
[§2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11),
use a diagonal product with switches at different separations. For the
dihedral example we implement the scan as a primitive recursive left fold.
Pairs of natural numbers represent signed differences.
-/

public section

namespace DelayedCursor

private abbrev State := (ℕ × ℕ) × Bool × ℕ × ℕ

private def coord (s : State) : ℤ := (s.1.1 : ℤ) - s.1.2

private def mark (s : State) : Mark := (s.2.1, (s.2.2.1 : ℤ) - s.2.2.2)

private def initial (L : ℕ) : State := ((L, 0), false, 0, 0)

private def update (e : ℕ) (s : State) : State :=
  (s.1, !s.2.1, e + s.2.2.2, s.2.2.1)

private def step (p : ℕ × ℕ) (s : State) (a : Fin 3 × Bool) : State :=
  if a.1 = 0 then
    if a.2 then ((s.1.1 + 1, s.1.2), s.2) else ((s.1.1, s.1.2 + 1), s.2)
  else if a.1 = 1 then
    if p.1 + s.1.2 = s.1.1 then update 1 s else s
  else if p.1 + s.1.2 = p.2 + s.1.1 then update 0 s else s

private theorem coord_fold (w : Word) (p : ℕ × ℕ) (s : State) :
    coord (w.foldl (step p) s) = coord s + offset w := by
  induction w generalizing s with
  | nil => simp [offset]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    rw [List.foldl_cons, ih]
    fin_cases a
    · cases b <;> simp [step, offset, coord] <;> omega
    all_goals simp [step, offset]; split_ifs <;> rfl

private def combine (x y : Mark) : Mark :=
  (xor x.1 y.1, if y.1 then y.2 - x.2 else x.2 + y.2)

private theorem combine_reflect (s : State) (e : ℕ) (y : Mark) :
    combine (mark (update e s)) y = combine (mark s) (reflect e y) := by
  obtain ⟨b, z⟩ := y
  obtain ⟨p, c, a, d⟩ := s
  cases b <;> cases c <;> simp [combine, mark, update, reflect] <;> omega

private theorem mark_fold (w : Word) (p : ℕ × ℕ) (s : State) :
    mark (w.foldl (step p) s) =
      combine (mark s) (scan w (p.1 - coord s) (p.1 - coord s - p.2)) := by
  induction w generalizing s with
  | nil => simp [scan, combine]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    rw [List.foldl_cons, ih]
    fin_cases a
    · cases b <;> simp [step, scan, mark, coord] <;>
        congr 2 <;> omega
    · have he : p.1 + s.1.2 = s.1.1 ↔ (p.1 : ℤ) - coord s = 0 := by
        unfold coord
        omega
      by_cases h : p.1 + s.1.2 = s.1.1
      · simp [step, scan, h, he.mp h, combine_reflect, show coord (update 1 s) = coord s from rfl]
      · simp [step, scan, h, mt he.mpr h]
    · have he : p.1 + s.1.2 = p.2 + s.1.1 ↔ (p.1 : ℤ) - coord s - p.2 = 0 := by
        unfold coord
        omega
      by_cases h : p.1 + s.1.2 = p.2 + s.1.1
      · simp [step, scan, h, he.mp h, combine_reflect, show coord (update 0 s) = coord s from rfl]
      · simp [step, scan, h, mt he.mpr h]

private theorem primrec_update (e : ℕ) : Primrec (update e) :=
  Primrec.fst.pair ((Primrec.not.comp (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.nat_add.comp (Primrec.const e) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))

private theorem primrec_step :
    Primrec₂ (fun p : ℕ × ℕ ↦ fun v : State × Fin 3 × Bool ↦ step p v.1 v.2) := by
  let X := (ℕ × ℕ) × State × Fin 3 × Bool
  have hs : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have ha : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hi : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hj : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hx := Primrec.fst.comp (Primrec.fst.comp hs)
  have hy := Primrec.snd.comp (Primrec.fst.comp hs)
  have hz := Primrec.snd.comp hs
  have hv := Primrec.fst.comp ha
  have hit := Primrec.nat_add.comp hi hy
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp ha) (Primrec.const true))
      (((Primrec.succ.comp hx).pair hy).pair hz) ((hx.pair (Primrec.succ.comp hy)).pair hz))
    (Primrec.ite (Primrec.eq.comp hv (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hit hx) ((primrec_update 1).comp hs) hs)
      (Primrec.ite (Primrec.eq.comp hit (Primrec.nat_add.comp hj hx))
        ((primrec_update 0).comp hs) hs))

private theorem primrec_fold {α : Type*} [Primcodable α] {p : α → ℕ × ℕ}
    {w : α → Word} {L : α → ℕ} (hp : Primrec p) (hw : Primrec w) (hL : Primrec L) :
    Primrec fun x ↦ (w x).foldl (step (p x)) (initial (L x)) :=
  Primrec.list_foldl hw
    ((hL.pair (Primrec.const 0)).pair (Primrec.const (false, 0, 0)))
    (primrec_step.comp (hp.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_offset_zero : Primrec fun w : Word ↦ decide (offset w = 0) := by
  let f : Word → State := fun w ↦ w.foldl (step (0, 0)) (initial 0)
  have hf : Primrec f := primrec_fold (Primrec.const _) Primrec.id (Primrec.const _)
  have hx := Primrec.fst.comp hf
  refine (Primrec.eq.decide.comp (Primrec.fst.comp hx) (Primrec.snd.comp hx)).of_eq ?_
  intro w
  have he : coord (f w) = offset w := by simp [f, coord_fold, show coord (initial 0) = 0 from rfl]
  rw [← he, coord]
  simp [sub_eq_zero]

private theorem primrec_trivial :
    Primrec₂ fun (d : ℕ) (s : State) ↦ trivialMark d (mark s) := by
  have hm : Primrec fun x : ℕ × State ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hx := Primrec.fst.comp (Primrec.snd.comp hm)
  have hy := Primrec.snd.comp (Primrec.snd.comp hm)
  have ha := Primrec.nat_add.comp (Primrec.nat_sub.comp hx hy) (Primrec.nat_sub.comp hy hx)
  have hd := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst (β := State))
  refine (Primrec.and.comp (Primrec.not.comp (Primrec.fst.comp hm))
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp ha hd) (Primrec.const 0))).of_eq ?_
  rintro ⟨d, s⟩
  have he : ((s.2.2.1 : ℤ) - s.2.2.2).natAbs = s.2.2.1 - s.2.2.2 + (s.2.2.2 - s.2.2.1) :=
    by omega
  simp only [trivialMark, mark, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by simp,
    Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero, he]

private theorem mark_initial (w : Word) (j n : ℕ) :
    mark (w.foldl (step (j, n)) (initial w.length)) =
      scan w (j - (w.length : ℤ)) (j - (w.length : ℤ) - n) := by
  have hc : coord (initial w.length) = w.length := by simp [coord, initial]
  rw [mark_fold, hc]
  generalize scan w _ _ = y
  obtain ⟨b, z⟩ := y
  cases b <;> simp [combine, initial, mark]

theorem primrec_sliceTest :
    Primrec fun x : (ℕ × ℕ) × Word ↦ sliceTest x.1.1 x.1.2 x.2 := by
  let X := (ℕ × ℕ) × Word
  have hw : Primrec fun x : X ↦ x.2 := Primrec.snd
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hd : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hl := Primrec.list_length.comp hw
  have ht := Primrec.succ.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hl) hn)
  have hp : Primrec fun x : X × ℕ ↦ (x.2, x.1.1.2) :=
    Primrec.snd.pair (hn.comp Primrec.fst)
  have hf := primrec_fold hp (hw.comp Primrec.fst) (hl.comp Primrec.fst)
  refine (Primrec.list_all (Primrec.list_range.comp ht)
    (primrec_trivial.comp (hd.comp Primrec.fst) hf).to₂).of_eq ?_
  intro x
  simp only [sliceTest, mark_initial]

/-- The finite cursor checker is computable whenever the supplied order
approximations are computable. -/
theorem computable_test_of_approx {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    Computable (test f) := by
  have hlen : Computable fun x : Word × ℕ ↦ x.1.length :=
    Primrec.list_length.to_comp.comp Computable.fst
  have hpoint := primrec_sliceTest.to_comp.comp
    (((hf.comp Computable.snd hlen).pair Computable.snd).pair Computable.fst)
  have hp : Computable₂ fun w : Word ↦ fun n : ℕ ↦ sliceTest (f n w.length) n w :=
    hpoint.to₂
  have hr : Primrec fun w : Word ↦ List.range (2 * w.length + 2) :=
    Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length) (Primrec.const 2))
  refine (Primrec.and.to_comp.comp primrec_offset_zero.to_comp
    (Computable.list_all hr.to_comp hp)).of_eq ?_
  intro w
  rw [test]

/-- The cursor word problem admits a computable test for the sparse order sequence. -/
theorem computable_test : Computable (test SparseOrders.approx) :=
  computable_test_of_approx SparseOrders.computable_approx

end DelayedCursor
