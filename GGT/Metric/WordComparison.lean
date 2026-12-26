/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Bilipschitz

/-!
# Comparing groups independently of generators

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.2.5 and Definition 4.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101).
We quantify over families indexed by `Fin n` for existence and allow arbitrary
finite index types when testing a map. All changes of generators keep the map fixed.
-/

@[expose] public section

namespace Group

open Metric

variable {G H K ι κ τ : Type*} [Group G] [Group H] [Group K]
  {X : Type*} [PseudoMetricSpace X]

namespace Generators

variable (P : Generators G ι) (Q : Generators H κ)

/-- A quasi-isometry from a word metric to a space. -/
def QuasiIsometryTo (f : G → X) : Prop :=
  let := P.normedGroup
  QuasiIsometry f

/-- A bi-Lipschitz equivalence from a word metric to a space. -/
def BilipschitzTo (e : G ≃ X) : Prop :=
  let := P.normedGroup
  Bilipschitz e

/-- A quasi-isometry from a space to a word metric. -/
def QuasiIsometryFrom (f : X → G) : Prop :=
  let := P.normedGroup
  QuasiIsometry f

/-- A bi-Lipschitz equivalence from a space to a word metric. -/
def BilipschitzFrom (e : X ≃ G) : Prop :=
  let := P.normedGroup
  Bilipschitz e

theorem IsBilipschitz.trans {P : Generators G ι} {Q : Generators H κ} {R : Generators K τ}
    {e : G ≃ H} {d : H ≃ K} (he : P.IsBilipschitz Q e) (hd : Q.IsBilipschitz R d) :
    P.IsBilipschitz R (e.trans d) := by
  obtain ⟨a, ha, h⟩ := he
  obtain ⟨b, hb, k⟩ := hd
  refine ⟨b * a, Nat.mul_pos hb ha, fun x y ↦ ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, mul_assoc, mul_assoc]
  refine ⟨(k _ _).1.trans (Nat.mul_le_mul_left b (h x y).1), ?_⟩
  rw [Nat.mul_left_comm]
  exact (h x y).2.trans (Nat.mul_le_mul_left a (k _ _).2)

theorem IsBilipschitz.bilipschitz {P : Generators G ι} {Q : Generators H κ}
    {e : G ≃ H} (h : P.IsBilipschitz Q e) :
    let := P.normedGroup
    let := Q.normedGroup
    Bilipschitz e := by
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨C, _, hc⟩ := h
  refine ⟨C, C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ ?_⟩
  · change (Q.wordLength ((e x)⁻¹ * e y) : ℝ) ≤ _ * (P.wordLength (x⁻¹ * y) : ℝ)
    exact_mod_cast (hc x y).1
  · change (P.wordLength (x⁻¹ * y) : ℝ) ≤ _ * (Q.wordLength ((e x)⁻¹ * e y) : ℝ)
    exact_mod_cast (hc x y).2

section

variable {P : Generators G ι} {Q : Generators H κ}

theorem QuasiIsometryTo.precomp {f : G → H} {g : H → X} (hg : Q.QuasiIsometryTo g)
    (hf : P.IsQuasiIsometry Q f) : P.QuasiIsometryTo (g ∘ f) := by
  let := P.normedGroup
  let := Q.normedGroup
  exact QuasiIsometry.comp (g := g) (f := f) hg hf

theorem QuasiIsometryFrom.postcomp {f : X → G} {g : G → H} (hf : P.QuasiIsometryFrom f)
    (hg : P.IsQuasiIsometry Q g) : Q.QuasiIsometryFrom (g ∘ f) := by
  let := P.normedGroup
  let := Q.normedGroup
  exact QuasiIsometry.comp (g := g) (f := f) hg hf

theorem BilipschitzTo.precomp {e : G ≃ H} {u : H ≃ X} (hu : Q.BilipschitzTo u)
    (he : P.IsBilipschitz Q e) : P.BilipschitzTo (e.trans u) := by
  let := P.normedGroup
  let := Q.normedGroup
  exact he.bilipschitz.trans (u := u) hu

theorem BilipschitzFrom.postcomp {e : X ≃ G} {u : G ≃ H} (he : P.BilipschitzFrom e)
    (hu : P.IsBilipschitz Q u) : Q.BilipschitzFrom (e.trans u) := by
  let := P.normedGroup
  let := Q.normedGroup
  exact Bilipschitz.trans (e := e) he hu.bilipschitz

end

variable [Finite ι] [Finite κ] (S : Generators G κ)

theorem isBilipschitz_refl : P.IsBilipschitz S (Equiv.refl G) := by
  obtain ⟨C, hc, h⟩ := P.exists_wordLength_comparison S
  exact ⟨C, hc, fun x y ↦ h (x⁻¹ * y)⟩

theorem quasiIsometryTo_iff (f : G → X) : P.QuasiIsometryTo f ↔ S.QuasiIsometryTo f :=
  ⟨fun h ↦ h.precomp (S.isQuasiIsometry_id P), fun h ↦ h.precomp (P.isQuasiIsometry_id S)⟩

theorem quasiIsometryFrom_iff (f : X → G) :
    P.QuasiIsometryFrom f ↔ S.QuasiIsometryFrom f :=
  ⟨fun h ↦ h.postcomp (P.isQuasiIsometry_id S), fun h ↦ h.postcomp (S.isQuasiIsometry_id P)⟩

theorem bilipschitzTo_iff (e : G ≃ X) : P.BilipschitzTo e ↔ S.BilipschitzTo e :=
  ⟨fun h ↦ h.precomp (S.isBilipschitz_refl P), fun h ↦ h.precomp (P.isBilipschitz_refl S)⟩

theorem bilipschitzFrom_iff (e : X ≃ G) :
    P.BilipschitzFrom e ↔ S.BilipschitzFrom e :=
  ⟨fun h ↦ by simpa only [Equiv.trans_refl] using h.postcomp (P.isBilipschitz_refl S),
    fun h ↦ by simpa only [Equiv.trans_refl] using h.postcomp (S.isBilipschitz_refl P)⟩

variable {σ : Type*} [Finite τ] [Finite σ] (P' : Generators G τ) (Q' : Generators H σ)

theorem isQuasiIsometry_iff (f : G → H) :
    P.IsQuasiIsometry Q f ↔ P'.IsQuasiIsometry Q' f :=
  ⟨fun h ↦ (Q.isQuasiIsometry_id Q').comp (h.comp (P'.isQuasiIsometry_id P)),
    fun h ↦ (Q'.isQuasiIsometry_id Q).comp (h.comp (P.isQuasiIsometry_id P'))⟩

theorem isBilipschitz_iff (e : G ≃ H) :
    P.IsBilipschitz Q e ↔ P'.IsBilipschitz Q' e :=
  ⟨fun h ↦ ((P'.isBilipschitz_refl P).trans h).trans (Q.isBilipschitz_refl Q'),
    fun h ↦ ((P.isBilipschitz_refl P').trans h).trans (Q'.isBilipschitz_refl Q)⟩

end Generators

/-- A quasi-isometry to a space for some finite generating family. -/
def QuasiIsometricTo (G X : Type*) [Group G] [PseudoMetricSpace X] : Prop :=
  ∃ (n : ℕ) (P : Generators G (Fin n)) (f : G → X), P.QuasiIsometryTo f

/-- A bi-Lipschitz equivalence to a space for some finite generating family. -/
def BilipschitzEquivalentTo (G X : Type*) [Group G] [PseudoMetricSpace X] : Prop :=
  ∃ (n : ℕ) (P : Generators G (Fin n)) (e : G ≃ X), P.BilipschitzTo e

/-- Quasi-isometry between groups with finite generating families. -/
def QuasiIsometric (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (n m : ℕ) (P : Generators G (Fin n)) (Q : Generators H (Fin m)) (f : G → H),
    P.IsQuasiIsometry Q f

/-- Bi-Lipschitz equivalence between groups with finite generating families. -/
def BilipschitzEquivalent (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (n m : ℕ) (P : Generators G (Fin n)) (Q : Generators H (Fin m)) (e : G ≃ H),
    P.IsBilipschitz Q e

namespace Generators

variable (P : Generators G ι) (Q : Generators H κ) [Finite ι] [Finite κ]

theorem quasiIsometricTo_iff :
    QuasiIsometricTo G X ↔ ∃ f : G → X, P.QuasiIsometryTo f := by
  constructor
  · rintro ⟨_, S, f, h⟩
    exact ⟨f, (S.quasiIsometryTo_iff P f).mp h⟩
  · rintro ⟨f, h⟩
    obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    exact ⟨n, S, f, (P.quasiIsometryTo_iff S f).mp h⟩

theorem bilipschitzEquivalentTo_iff :
    BilipschitzEquivalentTo G X ↔ ∃ e : G ≃ X, P.BilipschitzTo e := by
  constructor
  · rintro ⟨_, S, e, h⟩
    exact ⟨e, (S.bilipschitzTo_iff P e).mp h⟩
  · rintro ⟨e, h⟩
    obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    exact ⟨n, S, e, (P.bilipschitzTo_iff S e).mp h⟩

theorem quasiIsometric_iff :
    QuasiIsometric G H ↔ ∃ f : G → H, P.IsQuasiIsometry Q f := by
  constructor
  · rintro ⟨_, _, S, T, f, h⟩
    exact ⟨f, (S.isQuasiIsometry_iff T P Q f).mp h⟩
  · rintro ⟨f, h⟩
    obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    obtain ⟨m, ⟨T⟩⟩ := fg_iff_nonempty_finite_generators.mp Q.fg
    exact ⟨n, m, S, T, f, (P.isQuasiIsometry_iff Q S T f).mp h⟩

theorem bilipschitzEquivalent_iff :
    BilipschitzEquivalent G H ↔ ∃ e : G ≃ H, P.IsBilipschitz Q e := by
  constructor
  · rintro ⟨_, _, S, T, e, h⟩
    exact ⟨e, (S.isBilipschitz_iff T P Q e).mp h⟩
  · rintro ⟨e, h⟩
    obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    obtain ⟨m, ⟨T⟩⟩ := fg_iff_nonempty_finite_generators.mp Q.fg
    exact ⟨n, m, S, T, e, (P.isBilipschitz_iff Q S T e).mp h⟩

end Generators

namespace QuasiIsometric

@[refl] theorem refl (G : Type*) [Group G] [FG G] : QuasiIsometric G G := by
  obtain ⟨n, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)
  exact ⟨n, n, P, P, id, P.isQuasiIsometry_id P⟩

@[symm] theorem symm (h : QuasiIsometric G H) : QuasiIsometric H G := by
  obtain ⟨_, _, P, Q, _, h⟩ := h
  exact (Q.quasiIsometric_iff P).mpr h.exists_inverse

theorem trans (h : QuasiIsometric G H) (k : QuasiIsometric H K) :
    QuasiIsometric G K := by
  obtain ⟨_, _, P, Q, f, hf⟩ := h
  obtain ⟨_, _, S, T, g, hg⟩ := k
  exact (P.quasiIsometric_iff T).mpr ⟨g ∘ f, ((S.isQuasiIsometry_iff T Q T g).mp hg).comp hf⟩

end QuasiIsometric

end Group
