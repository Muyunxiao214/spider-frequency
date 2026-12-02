import SpiderFrequency.TieClassification

-- Core audit. Run verify_end_to_end.py for the unconditional tie classification.

open SpiderFrequency

example (others : List ℕ) (hal : 2 ≤ others.length) (l j : ℕ)
    (hj : 1 ≤ j) (hjl : j ≤ l)
    (hc : centerFrequency others l ≤ pointFrequency others l j)
    (ha : ∀ i, 1 ≤ i → i ≤ l → pointFrequency others l i ≤ pointFrequency others l j) :
    j + 1 = l :=
  maximal_arm_is_penultimate others hal l j hj hjl hc ha

example (others : List ℕ) (hal : 3 ≤ others.length) (l j : ℕ)
    (hj : 1 ≤ j) (hjl : j ≤ l) :
    pointFrequency others l j < centerFrequency others l :=
  center_unique others hal l j hj hjl

#print axioms SpiderFrequency.edgeUnion_iff_support
#print axioms SpiderFrequency.frequency_eq_delete
#print axioms SpiderFrequency.maximal_arm_is_penultimate
#print axioms SpiderFrequency.center_unique

example (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (v : ThreeArms.Candidate) : ThreeArms.optimal a b c v ↔ ThreeArms.classified a b c v :=
  ThreeArms.classification a b c ha hab hbc v

#print axioms SpiderFrequency.ThreeArms.classification
#print axioms SpiderFrequency.ThreeArms.two_long_tie

open SpiderFrequency.Semantics

example (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (v : Vertex (threeLengths a b c)) :
    (∀ w, edgeUnionFrequency (spider (threeLengths a b c)) w ≤
      edgeUnionFrequency (spider (threeLengths a b c)) v) ↔
    ∃ (p : ThreeArms.Candidate) (hp : ThreeArms.valid a b c p),
      v = candidateVertex a b c p hp ∧ ThreeArms.classified a b c p :=
  classification_edgeUnion _ a b c ha hab hbc (Equiv.refl _) (fun _ _ ↦ Iff.rfl) v

#print axioms SpiderFrequency.Semantics.highest_is_leafNeighbor
#print axioms SpiderFrequency.Semantics.center_unique_graph
#print axioms SpiderFrequency.Semantics.classification_edgeUnion
#print axioms SpiderFrequency.Semantics.graph_tie
#print axioms SpiderFrequency.Semantics.graph_tie_residues

#print axioms SpiderFrequency.TieAnalyticReduction.index_cap_real
#print axioms SpiderFrequency.TieAnalyticReduction.no_distinct_tie_of_bounds
#print axioms SpiderFrequency.TieAnalyticReduction.no_graph_tie_of_determinants

example (h : TieSpectralReduction.EffectiveLogBounds) (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    ¬ (isHighest (spider L) p ∧ isHighest (spider L) q) :=
  TieSpectralReduction.no_graph_tie_of_effective_log_bounds h b c hb hbc

#print axioms SpiderFrequency.TieIntervalCertificate.rotation_power_close
#print axioms SpiderFrequency.TieIntervalCertificate.offset_power_separated
#print axioms SpiderFrequency.TieIntervalCertificate.gap_power_separated
#print axioms SpiderFrequency.TieSpectralReduction.determinant_error_bounds
#print axioms SpiderFrequency.TieSpectralReduction.offset_residual_ne_zero
#print axioms SpiderFrequency.TieSpectralReduction.gap_residual_ne_zero
#print axioms SpiderFrequency.TieSpectralReduction.index_cap_of_log_residuals
#print axioms SpiderFrequency.TieSpectralReduction.no_graph_tie_of_effective_log_bounds

example (h : TieBakerReduction.BakerWustholzThree) (b c : ℕ) (hb : 4 ≤ b) (hbc : b ≤ c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    (isHighest (spider L) p ∧ isHighest (spider L) q) ↔ b = c :=
  TieBakerReduction.graph_tie_iff_length_eq_of_baker h b c hb hbc

#print axioms SpiderFrequency.TieLogarithms.principal_log_form
#print axioms SpiderFrequency.TieLogarithms.effectiveLogBounds_of_form_bounds
#print axioms SpiderFrequency.TieNumberField.exists_root_field
#print axioms SpiderFrequency.TieHeight.input_height_bounds
#print axioms SpiderFrequency.TieBakerReduction.effectiveFormBounds_of_baker
#print axioms SpiderFrequency.TieBakerReduction.graph_tie_iff_length_eq_of_baker

example (h : TieBakerReduction.BakerWustholzThree) (a b c : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ v w : Vertex (threeLengths a b c), v ≠ w ∧
      (∀ x, edgeUnionFrequency (spider (threeLengths a b c)) x ≤
        edgeUnionFrequency (spider (threeLengths a b c)) v) ∧
      (∀ x, edgeUnionFrequency (spider (threeLengths a b c)) x ≤
        edgeUnionFrequency (spider (threeLengths a b c)) w)) ↔ tiedLengths a b c := by
  simpa only [edgeUnionFrequency_eq, isHighest] using highest_ties_iff_tiedLengths_of_baker h a b c ha hab hbc

#print axioms SpiderFrequency.Semantics.highest_ties_iff_tiedLengths_of_baker
#print axioms SpiderFrequency.Semantics.highest_vertices_on_tiedLengths
