/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Vendor.Grigorchuk.Basic

/-!
# The word problem and contraction in the first Grigorchuk group

**Source.** I. Lysenok, A. Myasnikov and A. Ushakov,
*The conjugacy problem in the Grigorchuk group is polynomial time decidable* (2010),
[§2.2, Algorithm 2.4](https://arxiv.org/pdf/0808.2502#page=6), builds a decision tree
using conjugation. We compute a Boolean directly, without conjugation. We prove
correctness and termination here and leave time complexity aside.

Words in the letters `a, b, c, d` are evaluated in `TreeAut`. To decide whether a word acts
trivially, reduce it. Accept the empty word and reject a single letter. For a longer
reduced word, reject a root swap. Otherwise test both first-level sections recursively.
Both section words are strictly shorter in this case.

The same length estimate shows that every element of `G` has all sufficiently deep sections
in `{1, a, b, c, d}`. We call this set `nucleus` and prove closure under sections.
Minimality remains to be formalised.

## Conventions

`eval (l :: w) = l.toAut * eval w`, so the last letter acts first: Lean's `f * g` applies `g`
first. Every generator is an involution, so reversing a word gives the inverse automorphism
(`eval_reverse`).

## Main statements

* `Grigorchuk.isTrivial_iff : isTrivial w = true ↔ eval w = 1`
* `Grigorchuk.eval_eq_iff : eval u = eval v ↔ isTrivial (u ++ v.reverse) = true`
* `Grigorchuk.mem_G_iff : g ∈ G ↔ ∃ w, eval w = g`
* `Grigorchuk.exists_nucleusAt : g ∈ G → ∃ n, NucleusAt n g`
* `Grigorchuk.exists_sectionAt_mem_nucleus`: the same with sections at explicit vertices.
-/

@[expose] public section

open InfiniteBinaryTree InfiniteBinaryTree.TreeAut

namespace Grigorchuk

/-! ## More relations -/

lemma mul_comm_of_involutions {x y z : TreeAut} (hx : x * x = 1) (hy : y * y = 1)
    (hz : z * z = 1) (h : x * y = z) : y * x = z := by
  have := mul_inv_rev x y
  rw [h, inv_eq_of_mul_eq_one_right hz, inv_eq_of_mul_eq_one_right hy,
    inv_eq_of_mul_eq_one_right hx] at this
  exact this.symm

lemma cb_eq_d : c * b = d := mul_comm_of_involutions b_mul_self c_mul_self d_mul_self bc_eq_d

lemma dc_eq_b : d * c = b := mul_comm_of_involutions c_mul_self d_mul_self b_mul_self cd_eq_b

lemma bd_eq_c : b * d = c := mul_comm_of_involutions d_mul_self b_mul_self c_mul_self db_eq_c

lemma a_ne_one : a ≠ 1 := by
  intro h
  have := activity_a
  rw [h, activity_one] at this
  exact absurd this (by decide)

lemma b_ne_one : b ≠ 1 := fun h ↦ a_ne_one (by rw [← restrict_b_zero, h, restrict_one])

lemma c_ne_one : c ≠ 1 := fun h ↦ a_ne_one (by rw [← restrict_c_zero, h, restrict_one])

lemma d_ne_one : d ≠ 1 := fun h ↦ b_ne_one (by rw [← restrict_d_one, h, restrict_one])

lemma swapRoot_mul_phi (x y : TreeAut) : swapRoot * phi x y = phi y x * swapRoot := by
  calc swapRoot * phi x y = swapRoot * phi x y * swapRoot * swapRoot := by
        rw [mul_assoc (swapRoot * phi x y), swapRoot_mul_self, mul_one]
    _ = phi y x * swapRoot := by rw [swapRoot_mul_phi_mul_swapRoot]

/-- `swapRoot` when `e` is true, `1` otherwise. -/
def rootSwap (e : Bool) : TreeAut := bif e then swapRoot else 1

/-- An element written as `phi x y * swapRootᵉ` is trivial exactly when `e` is false and both
sections are trivial. -/
lemma phi_mul_rootSwap_eq_one {x y : TreeAut} {e : Bool} :
    phi x y * rootSwap e = 1 ↔ e = false ∧ x = 1 ∧ y = 1 := by
  cases e
  · change phi x y * 1 = 1 ↔ false = false ∧ x = 1 ∧ y = 1
    rw [mul_one]
    constructor
    · intro h
      refine ⟨rfl, ?_, ?_⟩
      · rw [← restrict_phi_zero x y, h, restrict_one]
      · rw [← restrict_phi_one x y, h, restrict_one]
    · rintro ⟨-, rfl, rfl⟩
      exact phi_one
  · change phi x y * swapRoot = 1 ↔ true = false ∧ x = 1 ∧ y = 1
    constructor
    · intro h
      have h1 := activity_phi_mul_swapRoot x y
      rw [h, show root = ([] : InfiniteBinaryTree) from rfl, activity_one] at h1
      exact absurd h1 (by decide)
    · rintro ⟨h, -⟩
      exact absurd h (by decide)

/-! ## Letters and words -/

/-- The four generator letters. -/
inductive Letter
  | a | b | c | d
  deriving DecidableEq, Repr

/-- A word in the generators. -/
abbrev Word := List Letter

namespace Letter

/-- Whether a letter is `a`, the only generator that swaps the root's children. -/
def isA : Letter → Bool
  | .a => true
  | _ => false

/-- The tree automorphism a letter names. -/
def toAut : Letter → TreeAut
  | .a => Grigorchuk.a
  | .b => Grigorchuk.b
  | .c => Grigorchuk.c
  | .d => Grigorchuk.d

@[simp] lemma toAut_mul_self (l : Letter) : l.toAut * l.toAut = 1 := by
  cases l
  · exact a_mul_self
  all_goals simp [toAut]

lemma toAut_inv (l : Letter) : l.toAut⁻¹ = l.toAut :=
  inv_eq_of_mul_eq_one_right (toAut_mul_self l)

lemma toAut_ne_one (l : Letter) : l.toAut ≠ 1 := by
  cases l
  exacts [a_ne_one, b_ne_one, c_ne_one, d_ne_one]

lemma toAut_mem_G (l : Letter) : l.toAut ∈ G := by
  cases l
  exacts [a_mem_G, b_mem_G, c_mem_G, d_mem_G]

/-- The product of two distinct letters among `b, c, d` is the remaining one. -/
def third : Letter → Letter → Letter
  | .b, .c | .c, .b => .d
  | .b, .d | .d, .b => .c
  | .c, .d | .d, .c => .b
  | _, _ => .a

lemma toAut_third {x y : Letter} (hx : x.isA = false) (hy : y.isA = false) (hxy : x ≠ y) :
    (third x y).toAut = x.toAut * y.toAut := by
  cases x <;> cases y <;>
    simp_all [isA, third, toAut, bc_eq_d, cd_eq_b, db_eq_c, cb_eq_d, dc_eq_b, bd_eq_c]

lemma isA_third {x y : Letter} (hx : x.isA = false) (hy : y.isA = false) (hxy : x ≠ y) :
    (third x y).isA = false := by
  cases x <;> cases y <;> simp_all [isA, third]

/-- The section of a letter at the left child of the root, as a word. -/
def left : Letter → Word
  | .b | .c => [.a]
  | .a | .d => []

/-- The section of a letter at the right child of the root, as a word. -/
def right : Letter → Word
  | .a => []
  | .b => [.c]
  | .c => [.d]
  | .d => [.b]

end Letter

/-- The automorphism a word names. The last letter acts first. -/
def eval : Word → TreeAut
  | [] => 1
  | l :: w => l.toAut * eval w

@[simp] lemma eval_nil : eval [] = 1 := rfl

@[simp] lemma eval_cons (l : Letter) (w : Word) : eval (l :: w) = l.toAut * eval w := rfl

lemma eval_append (u v : Word) : eval (u ++ v) = eval u * eval v := by
  induction u with
  | nil => simp
  | cons l u ih => simp [ih, mul_assoc]

lemma eval_reverse (w : Word) : eval w.reverse = (eval w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.reverse_cons, eval_append, ih, eval_cons, eval_cons, eval_nil, mul_one, mul_inv_rev,
      Letter.toAut_inv]

/-- The elements of `G` are exactly the automorphisms named by words. -/
theorem mem_G_iff {g : TreeAut} : g ∈ G ↔ ∃ w : Word, eval w = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [⟨[.a], by simp [Letter.toAut]⟩, ⟨[.b], by simp [Letter.toAut]⟩,
        ⟨[.c], by simp [Letter.toAut]⟩, ⟨[.d], by simp [Letter.toAut]⟩]
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, eval_append u v⟩
    | inv x _ hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨u.reverse, eval_reverse u⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact one_mem G
    | cons l w ih => exact mul_mem l.toAut_mem_G ih

/-! ## Local reduction -/

/-- Adjacent letters alternate between `a` and a letter among `b, c, d`. -/
def Reduced : Word → Prop
  | [] | [_] => True
  | x :: y :: w => x.isA ≠ y.isA ∧ Reduced (y :: w)

/-- Put a letter in front of a reduced word, cancelling or merging with its first letter. -/
def push (g : Letter) : Word → Word
  | [] => [g]
  | h :: t =>
    if g = h then t
    else if g.isA || h.isA then g :: h :: t
    else Letter.third g h :: t

lemma eval_push (g : Letter) (r : Word) : eval (push g r) = g.toAut * eval r := by
  cases r with
  | nil => simp [push]
  | cons h t =>
    simp only [push]
    split_ifs with h1 h2
    · subst h1
      simp [← mul_assoc]
    · rfl
    · have h2' : g.isA = false ∧ h.isA = false := by simpa using h2
      simp [Letter.toAut_third h2'.1 h2'.2 h1, mul_assoc]

lemma reduced_push (g : Letter) {r : Word} (hr : Reduced r) : Reduced (push g r) := by
  cases r with
  | nil => simp [push, Reduced]
  | cons h t =>
    simp only [push]
    split_ifs with h1 h2
    · cases t with
      | nil => simp [Reduced]
      | cons y t =>
        simp only [Reduced] at hr
        exact hr.2
    · simp only [Reduced]
      refine ⟨?_, hr⟩
      cases g <;> cases h <;> simp_all [Letter.isA]
    · have h2' : g.isA = false ∧ h.isA = false := by simpa using h2
      cases t with
      | nil => simp [Reduced]
      | cons y t =>
        simp only [Reduced] at hr ⊢
        refine ⟨?_, hr.2⟩
        rw [Letter.isA_third h2'.1 h2'.2 h1]
        have := hr.1
        rwa [h2'.2] at this

lemma length_push_le (g : Letter) (r : Word) : (push g r).length ≤ r.length + 1 := by
  cases r with
  | nil => simp [push]
  | cons h t =>
    simp only [push]
    split_ifs <;> simp
    omega

/-- Reduce a word by repeatedly applying `push`. -/
def reduce : Word → Word
  | [] => []
  | l :: w => push l (reduce w)

lemma eval_reduce (w : Word) : eval (reduce w) = eval w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [reduce, eval_push, ih]

lemma reduced_reduce (w : Word) : Reduced (reduce w) := by
  induction w with
  | nil => simp [reduce, Reduced]
  | cons l w ih => exact reduced_push l ih

lemma length_reduce_le (w : Word) : (reduce w).length ≤ w.length := by
  induction w with
  | nil => simp [reduce]
  | cons l w ih =>
    have := length_push_le l (reduce w)
    simp only [reduce, List.length_cons]
    omega

/-! ## Sections and the length bound -/

/-- The number of letters other than `a`. -/
def weight : Word → ℕ
  | [] => 0
  | l :: w => (if l.isA then 0 else 1) + weight w

lemma weight_le_length (w : Word) : weight w ≤ w.length := by
  induction w with
  | nil => simp [weight]
  | cons l w ih =>
    simp only [weight, List.length_cons]
    split <;> omega

/-- A reduced word of length at least two contains an `a`, so its weight is below its length. -/
lemma weight_lt_length {w : Word} (hw : Reduced w) (h2 : 2 ≤ w.length) :
    weight w < w.length := by
  rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h2
  · simp at h2
  · simp only [Reduced] at hw
    have := weight_le_length t
    have hxy := hw.1
    simp only [weight, List.length_cons]
    cases hx : x.isA <;> cases hy : y.isA <;> simp_all <;> omega

/-- The root swap and the words for the two first-level sections. -/
def sections : Word → Bool × Word × Word
  | [] => (false, [], [])
  | l :: w =>
    let s := sections w
    if l.isA then (!s.1, s.2.2, s.2.1)
    else (s.1, l.left ++ s.2.1, l.right ++ s.2.2)

lemma Letter.toAut_eq_phi {l : Letter} (hl : l.isA = false) :
    l.toAut = phi (eval l.left) (eval l.right) := by
  cases l
  · simp [Letter.isA] at hl
  · simpa [Letter.toAut, Letter.left, Letter.right] using b_eq_phi
  · simpa [Letter.toAut, Letter.left, Letter.right] using c_eq_phi
  · simpa [Letter.toAut, Letter.left, Letter.right] using d_eq_phi

lemma eval_sections (w : Word) :
    eval w = phi (eval (sections w).2.1) (eval (sections w).2.2) * rootSwap (sections w).1 := by
  induction w with
  | nil => simp [sections, rootSwap, phi_one]
  | cons l w ih =>
    rcases hs : sections w with ⟨e, u₁, u₂⟩
    rw [hs] at ih
    cases hl : l.isA
    · simp only [sections, hs, hl, Bool.false_eq_true, ite_false, eval_cons, eval_append]
      rw [ih, Letter.toAut_eq_phi hl, ← mul_assoc, ← phi_mul]
    · obtain rfl : l = .a := by cases l <;> simp_all [Letter.isA]
      simp only [sections, hs, hl, ite_true, eval_cons, Letter.toAut]
      rw [ih, ← mul_assoc, a_eq_swapRoot, swapRoot_mul_phi, mul_assoc]
      cases e <;> simp [rootSwap]

lemma length_sections_le (w : Word) :
    (sections w).2.1.length ≤ weight w ∧ (sections w).2.2.length ≤ weight w := by
  induction w with
  | nil => simp [sections, weight]
  | cons l w ih =>
    cases hl : l.isA
    · have h₁ : l.left.length ≤ 1 := by cases l <;> simp [Letter.left]
      have h₂ : l.right.length ≤ 1 := by cases l <;> simp [Letter.right]
      simp only [sections, weight, hl, Bool.false_eq_true, ite_false, List.length_append]
      omega
    · simp only [sections, weight, hl, ite_true]
      omega

/-- The sections of a reduced word of length at least two are shorter than the original word. -/
lemma length_sections_lt {w : Word} {x y : Letter} {t : Word} (h : reduce w = x :: y :: t) :
    (sections (x :: y :: t)).2.1.length < w.length ∧
      (sections (x :: y :: t)).2.2.length < w.length := by
  have hr := reduced_reduce w
  have hl := length_reduce_le w
  rw [h] at hr hl
  have h₁ := length_sections_le (x :: y :: t)
  have h₂ := weight_lt_length hr (by simp)
  omega

/-! ## The word problem -/

/-- Exact test for whether a word names the identity. -/
def isTrivial (w : Word) : Bool :=
  match _h : reduce w with
  | [] => true
  | [_] => false
  | x :: y :: t =>
    !(sections (x :: y :: t)).1 && isTrivial (sections (x :: y :: t)).2.1 &&
      isTrivial (sections (x :: y :: t)).2.2
termination_by w.length
decreasing_by
  · exact (length_sections_lt _h).1
  · exact (length_sections_lt _h).2

theorem isTrivial_iff (w : Word) : isTrivial w = true ↔ eval w = 1 := by
  rw [isTrivial, ← eval_reduce w]
  split
  next h => simp [h]
  next x h => simp [h, Letter.toAut_ne_one]
  next x y t h =>
    have ih₁ := isTrivial_iff (sections (x :: y :: t)).2.1
    have ih₂ := isTrivial_iff (sections (x :: y :: t)).2.2
    rw [h, eval_sections, phi_mul_rootSwap_eq_one, ← ih₁, ← ih₂]
    simp [and_assoc]
termination_by w.length
decreasing_by
  · exact (length_sections_lt (by assumption)).1
  · exact (length_sections_lt (by assumption)).2

instance : DecidablePred (fun w : Word ↦ eval w = 1) :=
  fun w ↦ decidable_of_iff _ (isTrivial_iff w)

/-- Two words name the same element exactly when `u v⁻¹` is trivial. -/
theorem eval_eq_iff (u v : Word) : eval u = eval v ↔ isTrivial (u ++ v.reverse) = true := by
  rw [isTrivial_iff, eval_append, eval_reverse, mul_inv_eq_one]

/-! ## Eventual membership in a finite set of sections -/

/-- The candidate nucleus for the first Grigorchuk group. -/
def nucleus : Set TreeAut := {1, a, b, c, d}

lemma restrict_swapRoot (i : Fin 2) : restrict swapRoot i = 1 := by
  have h : swapRoot = phi 1 1 * swapRoot := by rw [phi_one, one_mul]
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · rw [h, restrict_phi_mul_swapRoot_zero]
  · rw [h, restrict_phi_mul_swapRoot_one]

/-- The set `nucleus` is closed under taking sections. -/
lemma restrict_mem_nucleus {f : TreeAut} (hf : f ∈ nucleus) (i : Fin 2) :
    restrict f i ∈ nucleus := by
  simp only [nucleus, Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    simp [restrict_one, restrict_swapRoot, restrict_b_zero, restrict_b_one, restrict_c_zero,
      restrict_c_one, restrict_d_zero, restrict_d_one]

/-- `NucleusAt n f` means that every section of `f` at level `n` lies in `nucleus`. -/
def NucleusAt : ℕ → TreeAut → Prop
  | 0, f => f ∈ nucleus
  | n + 1, f => NucleusAt n (restrict f 0) ∧ NucleusAt n (restrict f 1)

lemma NucleusAt.succ : ∀ {n : ℕ} {f : TreeAut}, NucleusAt n f → NucleusAt (n + 1) f
  | 0, _, h => ⟨restrict_mem_nucleus h 0, restrict_mem_nucleus h 1⟩
  | _ + 1, _, h => ⟨NucleusAt.succ h.1, NucleusAt.succ h.2⟩

lemma NucleusAt.mono {n m : ℕ} {f : TreeAut} (h : NucleusAt n f) (hnm : n ≤ m) :
    NucleusAt m f := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem exists_nucleusAt_eval (w : Word) : ∃ n, NucleusAt n (eval w) := by
  rw [← eval_reduce w]
  rcases h : reduce w with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact ⟨0, by simp [NucleusAt, nucleus]⟩
  · exact ⟨0, by cases x <;> simp [NucleusAt, nucleus, Letter.toAut]⟩
  · obtain ⟨n₁, h₁⟩ := exists_nucleusAt_eval (sections (x :: y :: t)).2.1
    obtain ⟨n₂, h₂⟩ := exists_nucleusAt_eval (sections (x :: y :: t)).2.2
    have m₁ := h₁.mono (le_max_left n₁ n₂)
    have m₂ := h₂.mono (le_max_right n₁ n₂)
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [eval_sections]
    cases (sections (x :: y :: t)).1
    · change NucleusAt _ (phi _ _ * 1)
      rw [mul_one]
      exact ⟨by rw [restrict_phi_zero]; exact m₁, by rw [restrict_phi_one]; exact m₂⟩
    · exact ⟨by rw [rootSwap, Bool.cond_true, restrict_phi_mul_swapRoot_zero]; exact m₂,
        by rw [rootSwap, Bool.cond_true, restrict_phi_mul_swapRoot_one]; exact m₁⟩
termination_by w.length
decreasing_by
  · exact (length_sections_lt h).1
  · exact (length_sections_lt h).2

/-- Every element of the Grigorchuk group has a level at which all its sections lie in
`{1, a, b, c, d}`. -/
theorem exists_nucleusAt {g : TreeAut} (hg : g ∈ G) : ∃ n, NucleusAt n g := by
  obtain ⟨w, rfl⟩ := mem_G_iff.mp hg
  exact exists_nucleusAt_eval w

/-- The section of `f` at a vertex: restrict to the subtree hanging from that vertex. -/
def sectionAt (f : TreeAut) : InfiniteBinaryTree → TreeAut
  | [] => f
  | i :: v => sectionAt (restrict f i) v

lemma nucleusAt_iff {n : ℕ} {f : TreeAut} :
    NucleusAt n f ↔ ∀ v : InfiniteBinaryTree, v.length = n → sectionAt f v ∈ nucleus := by
  induction n generalizing f with
  | zero =>
    constructor
    · intro h v hv
      rw [List.length_eq_zero_iff.mp hv]
      exact h
    · intro h
      exact h [] rfl
  | succ n ih =>
    constructor
    · rintro ⟨h₀, h₁⟩ v hv
      rcases v with _ | ⟨i, v⟩
      · simp at hv
      · have hv' : v.length = n := by simpa using hv
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact ih.mp h₀ v hv'
        · exact ih.mp h₁ v hv'
    · intro h
      exact ⟨ih.mpr fun v hv ↦ h (0 :: v) (by simp [hv]),
        ih.mpr fun v hv ↦ h (1 :: v) (by simp [hv])⟩

/-- Eventual membership in `nucleus`, stated with sections at explicit vertices. -/
theorem exists_sectionAt_mem_nucleus {g : TreeAut} (hg : g ∈ G) :
    ∃ n, ∀ v : InfiniteBinaryTree, v.length = n → sectionAt g v ∈ nucleus := by
  obtain ⟨n, hn⟩ := exists_nucleusAt hg
  exact ⟨n, nucleusAt_iff.mp hn⟩

end Grigorchuk
