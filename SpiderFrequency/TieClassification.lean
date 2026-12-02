module

public import SpiderFrequency.TieBakerReduction
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.Semantics

open ThreeArms ThreeArms.Candidate TieBakerReduction

/-- Ordered triples of arm lengths for which the highest frequency is shared. -/
def tiedLengths (a b c : ℕ) : Prop :=
  (a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 4 ∧ b = 4 ∧ c = 4) ∨
    (a = 3 ∧ 4 ≤ b ∧ b = c) ∨ (a = 4 ∧ b = 4 ∧ 6 ≤ c) ∨
    (a = 4 ∧ b = 5 ∧ c = 5)

private theorem candidateVertex_inj {a b c : ℕ} {p q : Candidate}
    (hp : valid a b c p) (hq : valid a b c q)
    (he : candidateVertex a b c p hp = candidateVertex a b c q hq) : p = q := by
  cases p <;> cases q <;> simp [candidateVertex, leafNeighbor] at he ⊢
  all_goals
    have h := congrArg (fun x : Sigma (fun i : Fin 3 => Fin (threeLengths a b c i)) =>
      (x.1 : ℕ)) he
    norm_num at h

private def multiple (P : Candidate → Prop) : Prop := ∃ p q, p ≠ q ∧ P p ∧ P q

private theorem graph_ties_iff_multiple (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ v w : Vertex (threeLengths a b c), v ≠ w ∧
      isHighest (spider (threeLengths a b c)) v ∧ isHighest (spider (threeLengths a b c)) w) ↔
    multiple (classified a b c) := by
  constructor
  · rintro ⟨v, w, hne, hv, hw⟩
    obtain ⟨p, hp, rfl, hc⟩ := (classification_graph a b c ha hab hbc v).1 hv
    obtain ⟨q, hq, rfl, hd⟩ := (classification_graph a b c ha hab hbc w).1 hw
    exact ⟨p, q, fun h => by subst q; exact hne rfl, hc, hd⟩
  · rintro ⟨p, q, hne, hc, hd⟩
    have hp := ((classification a b c ha hab hbc p).2 hc).1
    have hq := ((classification a b c ha hab hbc q).2 hd).1
    exact ⟨_, _, fun he => hne (candidateVertex_inj hp hq he),
      (classification_graph a b c ha hab hbc _).2 ⟨p, hp, rfl, hc⟩,
      (classification_graph a b c ha hab hbc _).2 ⟨q, hq, rfl, hd⟩⟩

private theorem exists_candidate (P : Candidate → Prop) :
    (∃ p, P p) ↔ P center ∨ P first ∨ P second ∨ P third := by
  constructor
  · rintro ⟨p, hp⟩
    cases p <;> tauto
  · rintro (hc | hf | hs | ht)
    · exact ⟨center, hc⟩
    · exact ⟨first, hf⟩
    · exact ⟨second, hs⟩
    · exact ⟨third, ht⟩

private theorem multiple_eq {P : Candidate → Prop} (h : ∀ p, P p ↔ p = center) : ¬ multiple P := by
  rintro ⟨p, q, hne, hp, hq⟩
  exact hne ((h p).1 hp |>.trans ((h q).1 hq).symm)

private theorem multiple_when_three_and_long (BW : BakerWustholzThree) (b c : ℕ)
    (hb : 4 ≤ b) (hbc : b ≤ c) : multiple (classified 3 b c) ↔ b = c := by
  have hshape (p : Candidate) :
      classified 3 b c p ↔ (p = second ∧ score c ≤ score b) ∨ (p = third ∧ score b ≤ score c) := by
    simp [classified, show b ≠ 3 by omega]
  have hc2 : classified 3 b c second ↔
      isHighest (spider (threeLengths 3 b c)) (leafNeighbor (threeLengths 3 b c) 1 (by change 2 ≤ b; omega)) := by
    refine ⟨fun hc => (classification_graph 3 b c (by omega) (by omega) hbc _).2
      ⟨second, by change 2 ≤ b; omega, rfl, hc⟩, ?_⟩
    intro h
    obtain ⟨p, hp, he, hc⟩ := (classification_graph 3 b c (by omega) (by omega) hbc _).1 h
    have hEq : second = p := candidateVertex_inj (by change 2 ≤ b; omega) hp he
    simpa only [← hEq] using hc
  have hc3 : classified 3 b c third ↔
      isHighest (spider (threeLengths 3 b c)) (leafNeighbor (threeLengths 3 b c) 2 (by change 2 ≤ c; omega)) := by
    refine ⟨fun hc => (classification_graph 3 b c (by omega) (by omega) hbc _).2
      ⟨third, by change 2 ≤ c; omega, rfl, hc⟩, ?_⟩
    intro h
    obtain ⟨p, hp, he, hc⟩ := (classification_graph 3 b c (by omega) (by omega) hbc _).1 h
    have hEq : third = p := candidateVertex_inj (by change 2 ≤ c; omega) hp he
    simpa only [← hEq] using hc
  have hpair : multiple (classified 3 b c) ↔
      classified 3 b c second ∧ classified 3 b c third := by
    have hcases (p : Candidate) (hp : classified 3 b c p) : p = second ∨ p = third :=
      ((hshape p).1 hp).imp And.left And.left
    constructor
    · rintro ⟨p, q, hpq, hp, hq⟩
      rcases hcases p hp with rfl | rfl <;> rcases hcases q hq with rfl | rfl
      · exact False.elim (hpq rfl)
      · exact ⟨hp, hq⟩
      · exact ⟨hq, hp⟩
      · exact False.elim (hpq rfl)
    · rintro ⟨hp, hq⟩
      exact ⟨second, third, by decide, hp, hq⟩
  exact hpair.trans ((and_congr hc2 hc3).trans (graph_tie_iff_length_eq_of_baker BW b c hb hbc))

/-- The complete list of ties between distinct highest-frequency vertices, conditional
only on the three-term Baker–Wüstholz theorem. -/
theorem highest_ties_iff_tiedLengths_of_baker (BW : BakerWustholzThree)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ v w : Vertex (threeLengths a b c), v ≠ w ∧
      isHighest (spider (threeLengths a b c)) v ∧ isHighest (spider (threeLengths a b c)) w) ↔
    tiedLengths a b c := by
  rw [graph_ties_iff_multiple a b c ha hab hbc]
  by_cases hEdge : a ≤ 2 ∨ 5 ≤ a
  · have he : ¬ tiedLengths a b c := by unfold tiedLengths; omega
    simp only [he, iff_false]
    exact multiple_eq (fun p => by simp [classified, hEdge])
  by_cases h3 : a = 3
  · subst a
    by_cases hb : b = 3
    · subst b
      by_cases hc : c = 3
      · subst c
        simp [tiedLengths, multiple, exists_candidate, classified]
      · have hc' : ¬ tiedLengths 3 3 c := by unfold tiedLengths; omega
        simp [hc', multiple, classified, hc]
    · have hb4 : 4 ≤ b := by omega
      rw [multiple_when_three_and_long BW b c hb4 hbc]
      simp [tiedLengths, hb, hb4]
  have h4 : a = 4 := by omega
  subst a
  by_cases hb : b = 4
  · subst b
    by_cases hc : c = 4
    · subst c
      simp [tiedLengths, multiple, exists_candidate, classified]
    · by_cases hc5 : c = 5
      · subst c
        simp [tiedLengths, multiple, classified]
      · have hc6 : 6 ≤ c := by omega
        simp [tiedLengths, multiple, exists_candidate, classified, hc, hc5, hc6]
  by_cases hb5 : b = 5
  · subst b
    by_cases hc : c = 5
    · subst c
      simp [tiedLengths, multiple, exists_candidate, classified]
    · simp [tiedLengths, multiple, classified, hc]
  by_cases hc : c = 6 <;>
    simp [tiedLengths, multiple, classified, hb, hb5, hc]

/-- The maximizing candidate labels in each tied length triple. -/
def tiedWinningCandidate (a b c : ℕ) (p : Candidate) : Prop :=
  (((a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 4 ∧ b = 4 ∧ c = 4)) ∧ p ≠ center) ∨
    (((a = 3 ∧ 4 ≤ b ∧ b = c) ∨ (a = 4 ∧ b = 5 ∧ c = 5)) ∧ (p = second ∨ p = third)) ∨
    (a = 4 ∧ b = 4 ∧ 6 ≤ c ∧ (p = first ∨ p = second))

private theorem tied_candidate_table {a b c : ℕ} (ht : tiedLengths a b c) (p : Candidate) :
    classified a b c p ↔ tiedWinningCandidate a b c p := by
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, hb, rfl⟩ |
    ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, rfl⟩
  · simp [classified, tiedWinningCandidate]
  · simp [classified, tiedWinningCandidate]
  · simp [classified, tiedWinningCandidate, hb, show b ≠ 3 by omega]
  · simp [classified, tiedWinningCandidate, hc, show c ≠ 4 by omega, show c ≠ 5 by omega]
  · simp [classified, tiedWinningCandidate]

theorem highest_vertices_on_tiedLengths (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (ht : tiedLengths a b c) (v : Vertex (threeLengths a b c)) :
    isHighest (spider (threeLengths a b c)) v ↔
      ∃ (p : Candidate) (hp : valid a b c p),
        v = candidateVertex a b c p hp ∧ tiedWinningCandidate a b c p := by
  simpa only [tied_candidate_table ht] using classification_graph a b c ha hab hbc v

end SpiderFrequency.Semantics