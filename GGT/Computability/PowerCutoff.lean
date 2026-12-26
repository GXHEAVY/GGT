/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Computability.Words
public import GGT.Presentation.StablePowers

/-!
# From a decision on all powers to a computable cutoff

**Source.** [Elder and Rechnitzer, §2, Problems 3–5](https://arxiv.org/pdf/0907.3258#page=2)
distinguish geodesic representatives and length decisions. With no complexity
bound, a word problem algorithm suffices to test an individual word by a
finite search. We ask for an additional algorithm recognising those words
whose every repetition is shortest.
-/

@[expose] public section

namespace Group.Generators

open Computable

variable {G ι : Type*} [Group G] (P : Generators G ι)
  (A : List (ι × Bool)) (ha : ∀ a, a ∈ A)
  (wp : List (ι × Bool) → Bool) (hwp : ∀ w, wp w = true ↔ P.wordProd w = 1)

/-- Compare the word with every strictly shorter candidate. -/
def shortestTest (w : List (ι × Bool)) : Bool :=
  (words A w.length).all fun u ↦
    decide (w.length ≤ u.length) || !wp (w ++ FreeGroup.invRev u)

include ha hwp in
theorem shortestTest_iff (w : List (ι × Bool)) :
    shortestTest A wp w = true ↔ P.IsGeodesic w := by
  simp only [shortestTest, List.all_eq_true, words_mem_iff ha, Bool.or_eq_true,
    decide_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hwp,
    wordProd_append, wordProd_invRev, mul_inv_eq_one]
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := P.exists_isGeodesic (P.wordProd w)
    have ht := P.wordLength_wordProd_le w
    have hs : u.length ≤ w.length := by rwa [← hu.eq, he]
    exact ht.antisymm (by simpa [← hu.eq, he] using (h u hs).resolve_right (not_not.mpr he.symm))
  · intro h u _
    by_cases he : P.wordProd w = P.wordProd u
    · exact Or.inl (by rw [← h.eq, he]; exact P.wordLength_wordProd_le _)
    · exact Or.inr he

theorem computable_shortestTest [Primcodable ι] (h : Computable wp) :
    Computable (shortestTest A wp) := by
  have hc : Computable₂ fun (w u : List (ι × Bool)) ↦
      decide (w.length ≤ u.length) || !wp (w ++ FreeGroup.invRev u) := by
    exact Primrec.or.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp (list_length.comp fst) (list_length.comp snd))
      (Primrec.not.to_comp.comp
        (h.comp (list_append.comp fst (Computable.invRev.comp snd))))
  exact list_all ((computable_words A).comp list_length) hc

/-- When this test passes, every rejected word of length at most L already
fails at the kth power. -/
def covered (straight : List (ι × Bool) → Bool) (L k : ℕ) : Bool :=
  (words A L).all fun w ↦ straight w || !shortestTest A wp (List.replicate k w).flatten

variable (straight : List (ι × Bool) → Bool)
  (hs : ∀ w, (∀ m, P.IsGeodesic (List.replicate m w).flatten) → straight w = true)

private theorem repetition_prefix {m n : ℕ} (hm : m ≤ n) {w : List (ι × Bool)}
    (hn : P.IsGeodesic (List.replicate n w).flatten) :
    P.IsGeodesic (List.replicate m w).flatten := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [List.replicate_add, List.flatten_append] at hn
  simpa using hn.take (List.replicate m w).flatten.length

include hs in
private theorem eventually_fails (l : List (List (ι × Bool))) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ w ∈ l,
      straight w = true ∨ ¬P.IsGeodesic (List.replicate k w).flatten := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons w l ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases he : straight w = true
    · refine ⟨n, fun k hk u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl he
      · exact hn k hk u hu
    · obtain ⟨m, hm⟩ := not_forall.mp (mt (hs w) he)
      refine ⟨max m n, fun k hk u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inr fun hg ↦ hm (P.repetition_prefix (by omega) hg)
      · exact hn k (by omega) u hu

include ha hwp in
theorem covered_iff (L k : ℕ) :
    covered A wp straight L k = true ↔ ∀ w : List (ι × Bool), w.length ≤ L →
      straight w = true ∨ ¬P.IsGeodesic (List.replicate k w).flatten := by
  simp only [covered, List.all_eq_true, words_mem_iff ha, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, shortestTest_iff P A ha wp hwp]

theorem computable_covered [Primcodable ι] (hcp : Computable wp) (hcs : Computable straight) :
    Computable₂ (covered A wp straight) := by
  have hc : Computable₂ fun (x : ℕ × ℕ) (w : List (ι × Bool)) ↦
      straight w || !shortestTest A wp (List.replicate x.2 w).flatten :=
    Primrec.or.to_comp.comp (hcs.comp snd) (Primrec.not.to_comp.comp
      ((computable_shortestTest A wp hcp).comp (list_repeat.comp snd (snd.comp fst))))
  exact (list_all ((computable_words A).comp fst) hc).to₂

include ha hwp hs in
/-- A word problem algorithm and a computable test accepting every word with
shortest powers give a computable bound on the first failure of any rejected word. -/
theorem exists_computable_cutoff [Primcodable ι] (hcp : Computable wp)
    (hcs : Computable straight) :
    ∃ F : ℕ → ℕ, Computable F ∧ ∀ L (w : List (ι × Bool)), w.length ≤ L →
      P.IsGeodesic (List.replicate (F L) w).flatten → straight w = true := by
  have hex (L : ℕ) : ∃ k, covered A wp straight L k = true := by
    obtain ⟨n, hn⟩ := P.eventually_fails straight hs (words A L)
    refine ⟨n, (P.covered_iff A ha wp hwp straight _ _).mpr fun w hw ↦ ?_⟩
    exact hn n le_rfl w ((words_mem_iff ha L w).mpr hw)
  refine ⟨fun L ↦ Nat.find (hex L), ?_, fun L w hw hg ↦ ?_⟩
  · refine (Partrec.rfind (computable_covered A wp straight hcp hcs).partrec₂).of_eq ?_
    intro L
    apply Part.eq_some_iff.mpr
    refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
    · simp [Nat.find_spec (hex L)]
    · intro k hk
      simp [Nat.find_min (hex L) hk]
  · have he := (P.covered_iff A ha wp hwp straight _ _).mp (Nat.find_spec (hex L)) w hw
    exact he.resolve_right (not_not.mpr hg)

end Group.Generators
