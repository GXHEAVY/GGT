/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Median
public import GGT.Metric.WallLabels

/-!
# Recovering reflection sides from the rooted Cayley graph

**Sources.** [Dyer, equations (4.1.1) and (4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
give the left inversion set and its product rule. [Cashen, Definitions 1.2.16 and
1.2.19 and Figure 3, pp. 102–103](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=102)
orient walls and label crossings. We retain the side opposite the base vertex.
-/

@[expose] public section

open SimpleGraph Set
open scoped symmDiff

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "D" => (mulCayley (range cs.simple))

/-- The changed label at a right step, regardless of the change of length. -/
theorem changed_reflection (x : W) (i : B) :
    cs.leftInversions x ∆ cs.leftInversions (x * cs.simple i) = {x * cs.simple i * x⁻¹} := by
  rw [cs.symmDiff_leftInversions, inv_mul_cancel_left, cs.leftInversions_simple,
    image_singleton, MulAut.conj_apply]

/-- The semicube towards the initial endpoint consists of exactly the vertices
agreeing with that endpoint on the conjugated generator. -/
theorem mem_step_semicube (x : W) (i : B) (z : W) :
    z ∈ semicube D x (x * cs.simple i) ↔
      (x * cs.simple i * x⁻¹ ∈ cs.leftInversions z ↔
        x * cs.simple i * x⁻¹ ∈ cs.leftInversions x) :=
  cs.isWallMap_leftInversions.mem_semicube_iff cs.generators.mulCayley_connected
    (cs.adj_simpleCayley.mpr ⟨i, rfl⟩) (cs.changed_reflection x i) z

/-- Neither an ascent nor a descent needs to be selected first. -/
theorem mem_inversions_iff_separated (x : W) (i : B) (z : W) :
    x * cs.simple i * x⁻¹ ∈ cs.leftInversions z ↔
      ¬ (z ∈ semicube D x (x * cs.simple i) ↔ 1 ∈ semicube D x (x * cs.simple i)) := by
  rw [cs.mem_step_semicube, cs.mem_step_semicube, cs.leftInversions_one]
  simp only [notMem_empty]
  tauto

/-- Two different reflections cannot yield the same set of vertices. -/
theorem reflectionSide_injective :
    InjOn (labelSide cs.leftInversions) {t | cs.IsReflection t} := by
  intro t ht u _ he
  obtain ⟨x, i, rfl⟩ := ht
  have hm : x * cs.simple i * x⁻¹ ∈
      cs.leftInversions x ∆ cs.leftInversions (x * cs.simple i) := by
    rw [cs.changed_reflection]
    exact mem_singleton _
  have same (z : W) : x * cs.simple i * x⁻¹ ∈ cs.leftInversions z ↔
      u ∈ cs.leftInversions z := Set.ext_iff.mp he z
  rw [mem_symmDiff, same, same, ← mem_symmDiff, cs.changed_reflection,
    mem_singleton_iff] at hm
  exact hm.symm

/-- All the sides seen from the identity can be read off from left inversions. -/
theorem edgeSides_one (x : W) :
    edgeSides D 1 x = labelSide cs.leftInversions '' cs.leftInversions x :=
  cs.isWallMap_leftInversions.edgeSides_eq_image cs.generators.mulCayley_connected
    cs.leftInversions_one x

/-- The right weak order is determined by the rooted graph. -/
theorem weakPrefix_iff_edgeSides (x y : W) :
    cs.WeakPrefix x y ↔ edgeSides D 1 x ⊆ edgeSides D 1 y := by
  rw [WeakPrefix, ← cs.mem_vertexInterval_one_iff]
  have c := cs.generators.mulCayley_connected
  exact (cs.isWallMap_leftInversions.isWallMap_edgeSides c 1).mem_vertexInterval_of_empty_iff
    c (by rw [cs.edgeSides_one, cs.leftInversions_one, image_empty])

/-- Graph rows detect when the raw intersection itself is realized. -/
theorem edgeSides_inter_one_iff (x y m : W) :
    edgeSides D 1 m = edgeSides D 1 x ∩ edgeSides D 1 y ↔
      cs.leftInversions m = cs.leftInversions x ∩ cs.leftInversions y :=
  cs.isWallMap_leftInversions.edgeSides_inter_iff cs.generators.mulCayley_connected
    cs.leftInversions_one x y m

/-- A rooted graph isomorphism preserves right weak order. There is no assumption
that it respects group multiplication or matches the names of the generators. -/
theorem weakPrefix_iso_iff {B' W' : Type*} [Group W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (f : D ≃g mulCayley (range cs'.simple))
    (h : f 1 = 1) (x y : W) : cs'.WeakPrefix (f x) (f y) ↔ cs.WeakPrefix x y := by
  have c : (D).Connected := cs.generators.mulCayley_connected
  have c' : (mulCayley (range cs'.simple)).Connected := cs'.generators.mulCayley_connected
  rw [WeakPrefix, WeakPrefix, ← cs'.mem_vertexInterval_one_iff, ← cs.mem_vertexInterval_one_iff,
    c'.mem_vertexInterval, c.mem_vertexInterval, ← h, f.dist_eq, f.dist_eq, f.dist_eq]

end CoxeterSystem
