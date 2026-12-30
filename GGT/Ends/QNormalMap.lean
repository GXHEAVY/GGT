/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.OverlapChain
public import GGT.Ends.IntersectionMap

/-!
# Matching left cosets preserves q-normality

**Sources.** Adapt the infinitude comparison of Abbott and Martínez-Pedroza,
[Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
to two selected matches under a quasi-isometric embedding. Compare Uschold's
[graphs from q-normality](https://ems.press/content/serial-article-files/51229#page=8).
We only assume finite Hausdorff distance for each match individually.
-/

@[expose] public section

open SimpleGraph Set
open scoped Pointwise

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] {A : Subgroup G} {B : Subgroup H}
    {f : G → H}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)

/-- Two representatives whose cosets match at finite Hausdorff distance. -/
def MatchesCosets (Q : Generators H κ) (f : G → H) (A : Subgroup G) (B : Subgroup H)
    (x : G) (y : H) : Prop :=
  (mulCayley (range Q.val)).CoarselyEqual (f '' (x • (A : Set G))) (y • (B : Set H))

include hf

theorem overlap_iff_of_matches {x y : G} {u v : H}
    (hx : Q.MatchesCosets f A B x u) (hy : Q.MatchesCosets f A B y v) :
    A.Overlap x y ↔ B.Overlap u v := by
  have h := P.coset_intersection_infinite_iff Q hf
    (g := fun i : Bool ↦ if i then y else x) (A := fun _ ↦ A)
    (h := fun i ↦ if i then v else u) (B := fun _ ↦ B) (by
      intro i
      cases i
      · exact hx
      · exact hy)
  simp only [iInf_bool_eq, Bool.false_eq_true, ↓reduceIte] at h
  rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff] at h
  simp only [Subgroup.Overlap, inf_comm] at h ⊢
  exact h

theorem qNormal_iff_of_matches
    (hl : ∀ x, ∃ u, Q.MatchesCosets f A B x u)
    (hr : ∀ u, ∃ x, Q.MatchesCosets f A B x u) : A.IsQNormal ↔ B.IsQNormal :=
  ⟨fun ha ↦ ha.transfer hl hr fun hx hy ↦ (P.overlap_iff_of_matches Q hf hx hy).mp,
    fun hb ↦ hb.transfer (R := fun u x ↦ Q.MatchesCosets f A B x u) hr hl
      fun hx hy ↦ (P.overlap_iff_of_matches Q hf hx hy).mpr⟩

end Group.Generators
