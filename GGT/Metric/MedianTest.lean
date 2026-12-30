/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Semicube
public import GGT.Metric.RootedMedian

/-!
# Testing a finite graph for medians

**Sources.** [Ovchinnikov, Theorem 3.4](https://arxiv.org/pdf/0704.0010#page=10)
gives coordinates from semicubes. We check them by breadth-first layers and apply
[hypercube majority](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4)
or, for Cayley graphs, intersection at the identity.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.MedianTest

variable {V : Type*} [Fintype V] [DecidableEq V] {D : SimpleGraph V}
  {next : V → Finset V}

/-- Counts missed balls. Unreachable vertices give the sentinel value |V|. -/
def steps (next : V → Finset V) (z u : V) : ℕ :=
  ((Finset.range (Fintype.card V)).filter fun k ↦ z ∉ bfsBall next u k).card

theorem steps_eq (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) {z u : V} (hr : D.Reachable z u) :
    steps next z u = D.dist z u := by
  obtain ⟨p, hp, he⟩ := hr.exists_path_of_dist
  have h := hp.length_lt
  rw [he] at h
  unfold steps
  suffices ((Finset.range (Fintype.card V)).filter fun k ↦ z ∉ bfsBall next u k) =
      Finset.range (D.dist z u) by rw [this, Finset.card_range]
  ext k
  rw [Finset.mem_filter, Finset.mem_range, mem_bfsBall hn, ← hr.coe_dist_eq_edist,
    Nat.cast_le, Finset.mem_range]
  omega

theorem steps_of_unreachable (hn : ∀ x y, y ∈ next x ↔ D.Adj x y)
    {z u : V} (hr : ¬ D.Reachable z u) : steps next z u = Fintype.card V := by
  simp [steps, mem_bfsBall hn, edist_eq_top_of_not_reachable hr]

def side (next : V → Finset V) (u v : V) : Finset V :=
  Finset.univ.filter fun z ↦ steps next z u < steps next z v

/-- Several directed edges can contribute the same set. Count it only once. -/
def cuts (next : V → Finset V) : Finset (Finset V) :=
  Finset.univ.biUnion fun u ↦ (next u).image (side next u)

def select (sides : Finset (Finset V)) (o x : V) : Finset (Finset V) :=
  sides.filter fun s ↦ x ∈ s ∧ o ∉ s

def rows (next : V → Finset V) (o : V) : V → Finset (Finset V) :=
  select (cuts next) o

theorem rows_self (next : V → Finset V) (o : V) : rows next o o = ∅ := by
  ext
  simp [rows, select]

theorem image_rows (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (c : D.Connected) (o x : V) :
    (fun s : Finset V ↦ (s : Set V)) '' (rows next o x : Set (Finset V)) = D.edgeSides o x := by
  have he (u v : V) : (side next u v : Set V) = D.semicube u v := by
    ext z
    simp [side, steps_eq hn (c z u), steps_eq hn (c z v), semicube]
  ext s
  simp only [mem_image, Finset.mem_coe, rows, select, Finset.mem_filter, cuts, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, hn, edgeSides, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨⟨u, v, a, rfl⟩, hx, ho⟩, rfl⟩
    exact ⟨hx, ho, u, v, a, he u v⟩
  · rintro ⟨hx, ho, u, v, a, rfl⟩
    rw [← he] at hx ho
    exact ⟨_, ⟨⟨u, v, a, rfl⟩, hx, ho⟩, he u v⟩

/-- Check ordered pairs by actual layers, including reachability. -/
def exactTest (next : V → Finset V) (o : V) : Bool :=
  let sides := cuts next
  let f := select sides o
  decide (∀ x y, x ∈ bfsLayer next y (f x ∆ f y).card)

theorem certified (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) {o : V}
    (ht : exactTest next o = true) :
    D.Connected ∧ D.IsWallMap (fun v ↦ (rows next o v : Set (Finset V))) := by
  let : Nonempty V := ⟨o⟩
  exact walls_of_layers (rows next o) next hn (of_decide_eq_true ht)

private theorem exact_of_sides (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (c : D.Connected)
    {o : V} (h : D.IsWallMap (D.edgeSides o)) : exactTest next o = true := by
  have hi : Function.Injective (fun s : Finset V ↦ (s : Set V)) := Finset.coe_injective
  apply decide_eq_true
  intro x y
  rw [mem_bfsLayer hn, ← (c x y).coe_dist_eq_edist, h.dist_eq c,
    ← image_rows hn c, ← image_rows hn c, ← image_symmDiff hi, ncard_image_of_injective _ hi,
    ← Finset.coe_symmDiff, ncard_coe_finset, rows]

/-- Completeness holds even if the original coordinates use a different label type. -/
theorem exact_of_wallMap {ι : Type*} {W : V → Set ι}
    (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (c : D.Connected) (h : D.IsWallMap W) (o : V) :
    exactTest next o = true :=
  exact_of_sides hn c (h.isWallMap_edgeSides c o)

/-- In the forward direction the computed rows themselves supply the witness. -/
theorem exactTest_iff (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (o : V) :
    exactTest next o = true ↔ D.Connected ∧ ∃ W : V → Set (Finset V), D.IsWallMap W := by
  constructor
  · intro ht
    obtain ⟨c, h⟩ := certified hn ht
    exact ⟨c, _, h⟩
  · rintro ⟨c, W, h⟩
    exact exact_of_wallMap hn c h o

theorem exact_of_median (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (g : D.IsMedianGraph) (o : V) :
    exactTest next o = true :=
  exact_of_sides hn g.connected (g.isWallMap_edgeSides o)

/-- After verifying the distances, look for a majority row for every triple. -/
def medianTest (next : V → Finset V) (o : V) : Bool :=
  let sides := cuts next
  let f := select sides o
  exactTest next o && decide (∀ x y z, ∃ m,
    f m = (f x ∩ f y) ∪ (f y ∩ f z) ∪ (f z ∩ f x))

theorem medianTest_iff (hn : ∀ x y, y ∈ next x ↔ D.Adj x y) (o : V) :
    medianTest next o = true ↔ D.IsMedianGraph := by
  by_cases ht : exactTest next o = true
  · obtain ⟨c, h⟩ := certified hn ht
    rw [h.isMedianGraph_iff c]
    simp only [medianTest, rows, ht, Bool.true_and, decide_eq_true_eq, wallMajority, mem_range,
      ← Finset.coe_inter, ← Finset.coe_union, Finset.coe_inj]
  · simp [medianTest, ht, show ¬ D.IsMedianGraph from fun g ↦ ht (exact_of_median hn g o)]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}

/-- For Cayley graphs the pair test suffices once the distances agree. -/
def cayleyTest (next : G → Finset G) : Bool :=
  let sides := cuts next
  exactTest next 1 && interTest (select sides 1)

theorem cayleyTest_iff {next : G → Finset G}
    (hn : ∀ x y, y ∈ next x ↔ (mulCayley S).Adj x y) :
    cayleyTest next = true ↔ (mulCayley S).IsMedianGraph := by
  by_cases ht : exactTest next 1 = true
  · obtain ⟨c, h⟩ := certified hn ht
    simp only [cayleyTest, ht, Bool.true_and]
    exact interTest_cayley _ h c (rows_self _ _)
  · have hg : ¬ (mulCayley S).IsMedianGraph := fun g ↦ ht (exact_of_median hn g 1)
    simp [cayleyTest, ht, hg]

end SimpleGraph.MedianTest
