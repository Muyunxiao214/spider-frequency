import SpiderAdapter
import SpiderFrequency.TieClassification
import Submission
import Lean.Util.CollectAxioms

set_option autoImplicit false

open SpiderFrequency.Semantics

theorem spider_baker_wustholz : SpiderFrequency.TieBakerReduction.BakerWustholzThree :=
  SpiderBWAdapter.specialize_public_baker
    (fun hr => Submission.bakerWustholz_linearForms_logs hr)

theorem spider_highest_ties_iff (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ v w : Vertex (threeLengths a b c), v ≠ w ∧
      isHighest (spider (threeLengths a b c)) v ∧ isHighest (spider (threeLengths a b c)) w) ↔
    tiedLengths a b c :=
  highest_ties_iff_tiedLengths_of_baker spider_baker_wustholz a b c ha hab hbc

theorem spider_edge_union_frequency_ties_iff (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ v w : Vertex (threeLengths a b c), v ≠ w ∧
      (∀ x, edgeUnionFrequency (spider (threeLengths a b c)) x ≤
        edgeUnionFrequency (spider (threeLengths a b c)) v) ∧
      (∀ x, edgeUnionFrequency (spider (threeLengths a b c)) x ≤
        edgeUnionFrequency (spider (threeLengths a b c)) w)) ↔ tiedLengths a b c := by
  simpa only [edgeUnionFrequency_eq, isHighest] using spider_highest_ties_iff a b c ha hab hbc

theorem spider_edge_union_frequency_tied_vertices (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (ht : tiedLengths a b c) (v : Vertex (threeLengths a b c)) :
    (∀ x, edgeUnionFrequency (spider (threeLengths a b c)) x ≤
      edgeUnionFrequency (spider (threeLengths a b c)) v) ↔
    ∃ (p : SpiderFrequency.ThreeArms.Candidate) (hp : SpiderFrequency.ThreeArms.valid a b c p),
      v = candidateVertex a b c p hp ∧ tiedWinningCandidate a b c p := by
  simpa only [edgeUnionFrequency_eq, isHighest] using highest_vertices_on_tiedLengths a b c ha hab hbc ht v

#check spider_baker_wustholz
#check spider_edge_union_frequency_ties_iff

#print axioms Submission.bakerWustholz_linearForms_logs
#print axioms SpiderBWAdapter.specialize_public_baker
#print axioms spider_baker_wustholz
#print axioms spider_edge_union_frequency_ties_iff
#print axioms spider_edge_union_frequency_tied_vertices
#print axioms SpiderFrequency.Semantics.classification_edgeUnion

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for thm in #[``Submission.bakerWustholz_linearForms_logs,
      ``SpiderBWAdapter.specialize_public_baker, ``spider_baker_wustholz,
      ``spider_edge_union_frequency_ties_iff, ``spider_edge_union_frequency_tied_vertices,
      ``SpiderFrequency.Semantics.classification_edgeUnion] do
    let used ← collectAxioms thm
    let unexpected := used.filter (fun n => !allowed.contains n)
    unless unexpected.isEmpty do
      throwError m!"Unexpected axioms for {thm}: {unexpected.toList}"
