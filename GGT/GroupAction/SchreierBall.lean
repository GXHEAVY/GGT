/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Group.WordMetric

/-!
# Schreier balls and word length

**Source.** Yaroslav Vorobets,
[*Notes on the Schreier graphs of the Grigorchuk group*](https://arxiv.org/abs/1112.4574),
§4, gives the graph definition and the correspondence between paths and words.
Here we track lengths and derive a criterion for equality of ball sizes.

We use Mathlib's labelled Schreier graph of a left action, with each edge traversable
in either direction. A path may repeat vertices. The last letter in a product acts first,
so the last edge traversed contributes the leftmost letter.

`Group.Generators.schreierBall_eq_image` identifies the closed ball about a point with the
image of the word ball under the orbit map. Neither transitivity nor finiteness is needed.

For a finite generating family, `Group.Generators.ncard_schreierBall_eq_iff` characterises
equality of the two ball sizes in terms of the stabiliser. With an enumeration of the
generators and decidable equality on vertices, `Group.Generators.schreierBallFinset`
computes the ball even when the whole orbit is infinite.
-/

@[expose] public section

namespace Quiver

@[simp]
lemma Path.length_cast {V : Type*} [Quiver V] {x y x' y' : V} (p : Path x y)
    (hx : x = x') (hy : y = y') : (p.cast hx hy).length = p.length := by
  subst_vars
  rfl

namespace SchreierGraph

variable {G ι X : Type*} [Group G] [MulAction G X] (s : ι → G)

/-- Traversing a word uses one edge per letter, including loops and backward steps. -/
@[simp]
theorem length_pathFromWord (x : SchreierGraph X s) (w : List (ι × Bool)) :
    (pathFromWord s x w).length = w.length := by
  induction w with
  | nil => erw [pathFromWord, Path.length_cast, Path.length_nil, List.length_nil]
  | cons letter w ih =>
    obtain ⟨i, b⟩ := letter
    cases b <;> erw [pathFromWord, Path.length_cast, Path.length_cons, ih, List.length_cons]

/-- Read a path as a word of exactly the same length taking its source to its target. -/
theorem exists_evalWord_of_path {x : SchreierGraph X s} {y : Symmetrify (SchreierGraph X s)}
    (p : Path (Symmetrify.of.obj x) y) :
    ∃ w : List (ι × Bool), w.length = p.length ∧ evalWord s w • x = y := by
  induction p with
  | nil => exact ⟨[], rfl, one_smul G x⟩
  | cons _ e ih =>
    obtain ⟨w, hw, hx⟩ := ih
    rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(i, true) :: w, by simp [hw], by rw [evalWord_cons_true, mul_smul, hx, hi]⟩
    · refine ⟨(i, false) :: w, by simp [hw], ?_⟩
      rw [evalWord_cons_false, mul_smul, hx, ← hi]
      exact inv_smul_smul _ _

end SchreierGraph

end Quiver

namespace Group.Generators

open Quiver Quiver.SchreierGraph

variable {G ι X : Type*} [Group G] [MulAction G X] (P : Generators G ι)

/-- The points reachable from `x` by at most `r` steps along generators or their inverses. -/
def schreierBall (x : X) (r : ℕ) : Set X :=
  {y | ∃ p : Path (Symmetrify.of.obj (ofVertex x : SchreierGraph X P.val))
    (Symmetrify.of.obj (ofVertex y : SchreierGraph X P.val)), p.length ≤ r}

/-- A bound on path length is equivalent to the same bound on the word length of
some group element carrying the source to the target. -/
theorem mem_schreierBall_iff {x y : X} {r : ℕ} :
    y ∈ P.schreierBall x r ↔ ∃ g : G, P.wordLength g ≤ r ∧ g • x = y := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨w, hw, hxy⟩ := exists_evalWord_of_path P.val p
    exact ⟨P.wordProd w, (P.wordLength_wordProd_le w).trans (hw.trans_le hp),
      congrArg toVertex hxy⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (P.wordLength_le_iff g).mp hg
    exact ⟨pathFromWord P.val (ofVertex x) w,
      (length_pathFromWord P.val (ofVertex x) w).trans_le hw⟩

/-- The Schreier ball is the image of the word ball under the orbit map at `x`. -/
theorem schreierBall_eq_image (x : X) (r : ℕ) :
    P.schreierBall x r = (fun g : G ↦ g • x) '' {g | P.wordLength g ≤ r} := by
  ext y
  exact P.mem_schreierBall_iff

@[simp]
theorem schreierBall_zero (x : X) : P.schreierBall x 0 = {x} := by
  ext y
  rw [Set.mem_singleton_iff, eq_comm]
  simp [mem_schreierBall_iff]

/-- For the left regular action, the unique element taking `x` to `y` is `y * x⁻¹`. -/
theorem mem_schreierBall_mul_iff {x y : G} {r : ℕ} :
    y ∈ P.schreierBall x r ↔ P.wordLength (y * x⁻¹) ≤ r := by
  rw [mem_schreierBall_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · exact fun h ↦ ⟨_, h, by simp⟩

/-- Increasing the radius preserves reachability. -/
theorem schreierBall_mono (x : X) : Monotone (P.schreierBall x) := by
  rintro r t h y ⟨p, hp⟩
  exact ⟨p, hp.trans h⟩

/-- A point in the next ball either belongs to the current ball or is one step from it. -/
theorem mem_schreierBall_succ {x y : X} {r : ℕ} :
    y ∈ P.schreierBall x (r + 1) ↔ y ∈ P.schreierBall x r ∨
      ∃ z ∈ P.schreierBall x r, ∃ i : ι × Bool, P.wordProd [i] • z = y := by
  simp only [mem_schreierBall_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (P.wordLength_le_iff g).mp hg
    cases w with
    | nil => exact .inl ⟨1, by simp, by rw [wordProd_nil]⟩
    | cons i w =>
      refine .inr ⟨_, ⟨P.wordProd w, ?_, rfl⟩, i, ?_⟩
      · exact (P.wordLength_wordProd_le w).trans (Nat.le_of_succ_le_succ hw)
      · rw [← mul_smul, ← wordProd_append]
        rfl
  · rintro (⟨g, hg, rfl⟩ | ⟨z, ⟨g, hg, rfl⟩, i, rfl⟩)
    · exact ⟨g, Nat.le_succ_of_le hg, rfl⟩
    · refine ⟨P.wordProd [i] * g, (P.wordLength_mul_le _ _).trans ?_, mul_smul _ _ _⟩
      rw [Nat.add_comm r]
      exact Nat.add_le_add (P.wordLength_wordProd_le [i]) hg

/-- If one step adds no new vertices, all larger balls coincide with this one. -/
theorem schreierBall_eq_of_succ_eq {x : X} {r t : ℕ}
    (h : P.schreierBall x (r + 1) = P.schreierBall x r) (ht : r ≤ t) :
    P.schreierBall x t = P.schreierBall x r := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    refine Eq.trans ?_ h
    ext y
    simp only [mem_schreierBall_succ, ih]

section Finite

variable [Fintype ι] [DecidableEq X]

/-- Compute a Schreier ball by expanding the previous ball by one step. Only vertices
need decidable equality. Different words reaching the same point contribute one entry. -/
def schreierBallFinset (x : X) : ℕ → Finset X
  | 0 => {x}
  | r + 1 =>
    let B := schreierBallFinset x r
    B ∪ B.biUnion fun z ↦ Finset.univ.image fun i : ι × Bool ↦
      (if i.2 then P.val i.1 else (P.val i.1)⁻¹) • z

/-- The finite computation gives exactly the path-defined ball. -/
@[simp]
theorem mem_schreierBallFinset {x y : X} {r : ℕ} :
    y ∈ P.schreierBallFinset x r ↔ y ∈ P.schreierBall x r := by
  induction r generalizing y with
  | zero => simp [schreierBallFinset]
  | succ r ih =>
    simp [schreierBallFinset, mem_schreierBall_succ, ih, Finset.mem_biUnion,
      Finset.mem_image, Prod.exists, wordProd_singleton, Bool.cond_eq_ite]

theorem coe_schreierBallFinset (x : X) (r : ℕ) :
    (P.schreierBallFinset x r : Set X) = P.schreierBall x r := by
  ext
  exact P.mem_schreierBallFinset

end Finite

/-! ## Counting distinct images -/

/-- Split a word after at most `r` letters, leaving at most `t` more letters. -/
theorem wordLength_le_add_iff {g : G} {r t : ℕ} :
    P.wordLength g ≤ r + t ↔
      ∃ a b : G, P.wordLength a ≤ r ∧ P.wordLength b ≤ t ∧ a * b = g := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := (P.wordLength_le_iff g).mp h
    refine ⟨P.wordProd (w.take r), P.wordProd (w.drop r),
      (P.wordLength_wordProd_le _).trans (List.length_take_le _ _),
      (P.wordLength_wordProd_le _).trans ?_, ?_⟩
    · rw [List.length_drop, Nat.sub_le_iff_le_add, Nat.add_comm]
      exact hw
    · rw [← wordProd_append, List.take_append_drop]
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add ha hb)

/-- The orbit map separates elements of a word ball exactly when the stabiliser
contains no nonidentity element of at most twice the radius. -/
theorem injOn_smul_wordBall_iff (x : X) (r : ℕ) :
    Set.InjOn (fun g : G ↦ g • x) {g | P.wordLength g ≤ r} ↔
      ∀ g ∈ MulAction.stabilizer G x, P.wordLength g ≤ 2 * r → g = 1 := by
  simp only [two_mul, MulAction.mem_stabilizer_iff]
  constructor
  · intro hinj g hfix hg
    obtain ⟨a, b, ha, hb, rfl⟩ := P.wordLength_le_add_iff.mp hg
    rw [mul_smul, ← eq_inv_smul_iff] at hfix
    have ha' : P.wordLength a⁻¹ ≤ r := by rwa [wordLength_inv]
    have h : b = a⁻¹ := hinj hb ha' hfix
    rw [h, mul_inv_cancel]
  · intro h g hg k hk heq
    apply inv_mul_eq_one.mp
    apply h
    · rw [mul_smul, inv_smul_eq_iff]
      exact heq.symm
    · apply (P.wordLength_mul_le _ _).trans
      rw [wordLength_inv]
      exact Nat.add_le_add hg hk

variable [Finite ι]

theorem finite_schreierBall (x : X) (r : ℕ) : (P.schreierBall x r).Finite := by
  classical
  let := Fintype.ofFinite ι
  rw [← coe_schreierBallFinset]
  exact Finset.finite_toSet _

theorem finite_wordBall (r : ℕ) : {g | P.wordLength g ≤ r}.Finite := by
  simpa [schreierBall_eq_image] using P.finite_schreierBall (1 : G) r

/-- The number of distinct points reached is bounded by the number of group elements. -/
theorem ncard_schreierBall_le (x : X) (r : ℕ) :
    (P.schreierBall x r).ncard ≤ {g | P.wordLength g ≤ r}.ncard := by
  rw [schreierBall_eq_image]
  exact Set.ncard_image_le (P.finite_wordBall r)

/-- For a finite generating family the two counts agree exactly when no nontrivial
stabiliser element has word length at most `2 * r`. -/
theorem ncard_schreierBall_eq_iff (x : X) (r : ℕ) :
    (P.schreierBall x r).ncard = {g | P.wordLength g ≤ r}.ncard ↔
      ∀ g ∈ MulAction.stabilizer G x, P.wordLength g ≤ 2 * r → g = 1 := by
  rw [schreierBall_eq_image, Set.ncard_image_iff (P.finite_wordBall r),
    injOn_smul_wordBall_iff]

end Group.Generators
