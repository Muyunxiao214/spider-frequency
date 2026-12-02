module

public import SpiderFrequency.GraphSemantics
public import SpiderFrequency.ThreeArms
public import SpiderFrequency.TieResidues
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.Semantics

open ThreeArms Candidate

abbrev threeLengths (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

def leafNeighbor {ι : Type*} (L : ι → ℕ) (i : ι) (h : 2 ≤ L i) : Vertex L :=
  some ⟨i, ⟨L i - 2, by omega⟩⟩

def candidateVertex (a b c : ℕ) (p : Candidate) (hp : valid a b c p) : Vertex (threeLengths a b c) :=
  match p, hp with
  | center, _ => none
  | first, h => leafNeighbor _ 0 h
  | second, h => leafNeighbor _ 1 h
  | third, h => leafNeighbor _ 2 h

private theorem three_Z (L : Fin 3 → ℕ) :
    (Z (spider L) : ℚ) = count (path (L 0)) (path (L 1)) (path (L 2)) := by
  rw [spider_Z]
  simp only [Fin.prod_univ_three, count, (path_counts _).1, (path_counts _).2.1, (path_counts _).2.2]

private theorem closedCount_one : closedCount 1 = 1 := by
  rw [(path_counts 1).2.1]
  norm_num [path, appendPath, extend, total]

private theorem avoiding_leafNeighbor {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → ℕ) (i : ι) (h : 2 ≤ L i) :
    number (fun f ↦ selectedSupport (spider L) f ∧ f (leafNeighbor L i h) = false) =
      (Z (spider (Function.update L i (L i - 2))) : ℚ) := by
  let j : Fin (L i) := ⟨L i-2, by omega⟩
  have hj : j.val = L i-2 := rfl
  have hh := avoiding_actual_point L i j
  have he : L i-1-(L i-2) = 1 := by omega
  rw [hj, he, closedCount_one, mul_one, replacing_Z L i (L i - 2)] at hh
  exact hh

theorem candidate_avoiding (a b c : ℕ) (p : Candidate) (hp : valid a b c p) :
    number (fun f ↦ selectedSupport (spider (threeLengths a b c)) f ∧
      f (candidateVertex a b c p hp) = false) = absent p a b c := by
  classical
  cases p with
  | center =>
    simp only [candidateVertex, spider_avoiding_center, Fin.prod_univ_three, absent, cost]
    simp [(path_counts _).2.1, threeLengths]
  | first =>
    simp only [candidateVertex]
    rw [avoiding_leafNeighbor (threeLengths a b c) 0 hp, three_Z, first_absent _ _ _ hp]
    simp [threeLengths]
  | second =>
    simp only [candidateVertex]
    rw [avoiding_leafNeighbor (threeLengths a b c) 1 hp, three_Z, second_absent _ _ _ hp]
    simp [threeLengths]
  | third =>
    simp only [candidateVertex]
    rw [avoiding_leafNeighbor (threeLengths a b c) 2 hp, three_Z, third_absent _ _ _ hp]
    simp [threeLengths]

theorem candidate_frequency (a b c : ℕ) (p : Candidate) (hp : valid a b c p) :
    (vertexFrequency (spider (threeLengths a b c)) (candidateVertex a b c p hp) : ℚ) =
      (Z (spider (threeLengths a b c)) : ℚ) - absent p a b c := by
  have h := number_avoiding_add_frequency (spider (threeLengths a b c)) (candidateVertex a b c p hp)
  rw [candidate_avoiding a b c p hp] at h
  linarith

private theorem represented (a b c : ℕ) (hi : 1 ≤ a) (hij : a ≤ b) (hjk : b ≤ c)
    (v : Vertex (threeLengths a b c)) (hv : isHighest (spider (threeLengths a b c)) v) :
    ∃ (p : Candidate) (hp : valid a b c p), v = candidateVertex a b c p hp := by
  cases v with
  | none => exact ⟨center, trivial, rfl⟩
  | some v =>
    obtain ⟨i,j⟩ := v
    have hp : ∀ i, 1 ≤ threeLengths a b c i := by
      intro i
      fin_cases i <;> dsimp <;> omega
    have h := highest_is_leafNeighbor _ hp (by simp) i j hv
    have hj : j.val = threeLengths a b c i - 2 := by omega
    fin_cases i
    · have hp' : valid a b c first := by change 2 ≤ a; change j.val+2 = a at h; omega
      refine ⟨first, hp', ?_⟩
      simp only [candidateVertex, leafNeighbor]
      congr 2
      exact Fin.ext hj
    · have hp' : valid a b c second := by change 2 ≤ b; change j.val+2 = b at h; omega
      refine ⟨second, hp', ?_⟩
      simp only [candidateVertex, leafNeighbor]
      congr 2
      exact Fin.ext hj
    · have hp' : valid a b c third := by change 2 ≤ c; change j.val+2 = c at h; omega
      refine ⟨third, hp', ?_⟩
      simp only [candidateVertex, leafNeighbor]
      congr 2
      exact Fin.ext hj

/-- The classification of all maximizers in the actual edge-union family of a three-arm spider. -/
theorem classification_graph (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (v : Vertex (threeLengths a b c)) : isHighest (spider (threeLengths a b c)) v ↔
      ∃ (p : Candidate) (hp : valid a b c p), v = candidateVertex a b c p hp ∧ classified a b c p := by
  constructor
  · intro hv
    obtain ⟨p,hp,rfl⟩ := represented a b c ha hab hbc v hv
    refine ⟨p,hp,rfl,(classification a b c ha hab hbc p).1 ⟨hp, ?_⟩⟩
    intro q hq
    have h : (vertexFrequency (spider (threeLengths a b c)) (candidateVertex a b c q hq) : ℚ) ≤
        vertexFrequency (spider (threeLengths a b c)) (candidateVertex a b c p hp) := by
      exact_mod_cast hv (candidateVertex a b c q hq)
    rw [candidate_frequency, candidate_frequency] at h
    linarith
  · rintro ⟨p,hp,rfl,hclass⟩
    classical
    let G := spider (threeLengths a b c)
    obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (vertexFrequency G)
      ⟨none,Finset.mem_univ _⟩
    have hu' : isHighest G u := fun w ↦ hu w (Finset.mem_univ _)
    obtain ⟨q,hq,rfl⟩ := represented a b c ha hab hbc u hu'
    have hm := ((classification a b c ha hab hbc p).2 hclass).2 q hq
    have hc : vertexFrequency G (candidateVertex a b c q hq) ≤
        vertexFrequency G (candidateVertex a b c p hp) := by
      have hcc : (vertexFrequency G (candidateVertex a b c q hq) : ℚ) ≤
          vertexFrequency G (candidateVertex a b c p hp) := by
        dsimp only [G]
        rw [candidate_frequency, candidate_frequency]
        linarith
      exact_mod_cast hcc
    exact fun w ↦ (hu' w).trans hc

theorem graph_tie (b c : ℕ) (hb : 4 ≤ b) (hc : b ≤ c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    (isHighest (spider L) p ∧ isHighest (spider L) q) ↔
      denominator (path (b - 2)) * numerator (path (c - 2)) =
        numerator (path (b - 2)) * denominator (path (c - 2)) := by
  have hbn : valid 3 b c second := by change 2 ≤ b; omega
  have hcn : valid 3 b c third := by change 2 ≤ c; omega
  -- Optimality is equivalent to global maximality for a valid candidate.
  have he (p : Candidate) (hp : valid 3 b c p) :
      isHighest (spider (threeLengths 3 b c)) (candidateVertex 3 b c p hp) ↔ optimal 3 b c p := by
    constructor
    · intro hv
      refine ⟨hp, fun q hq ↦ ?_⟩
      have h : (vertexFrequency (spider (threeLengths 3 b c)) (candidateVertex 3 b c q hq) : ℚ) ≤
          vertexFrequency (spider (threeLengths 3 b c)) (candidateVertex 3 b c p hp) := by
        exact_mod_cast hv _
      rw [candidate_frequency, candidate_frequency] at h
      linarith
    · intro h
      exact (classification_graph 3 b c (by omega) (by omega) hc _).2
        ⟨p,hp,rfl,(classification 3 b c (by omega) (by omega) hc p).1 h⟩
  change (isHighest _ (candidateVertex 3 b c second hbn) ∧
    isHighest _ (candidateVertex 3 b c third hcn)) ↔ _
  rw [he second hbn, he third hcn, two_long_tie b c hb (by omega)]

theorem graph_tie_residues (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    (isHighest (spider L) p ∧ isHighest (spider L) q) →
      TieResidues.allowedLengths b c ∧ 15111 ≤ b := by
  intro L p q h
  have he := (graph_tie b c hb hbc.le).1 h
  have ha := TieResidues.length_residue_restriction b c hb hbc he
  exact ⟨ha,TieResidues.bound_of_allowedLengths b c hb ha⟩

/-- Relabeling the vertices of a three-arm spider preserves its classification. -/
theorem classification_edgeUnion {V : Type*} [Fintype V] (G : SimpleGraph V) (a b c : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (e : Vertex (threeLengths a b c) ≃ V)
    (he : ∀ v w, (spider (threeLengths a b c)).Adj v w ↔ G.Adj (e v) (e w)) (v : V) :
    (∀ w, edgeUnionFrequency G w ≤ edgeUnionFrequency G v) ↔
      ∃ (p : Candidate) (hp : valid a b c p), v = e (candidateVertex a b c p hp) ∧ classified a b c p := by
  have h : (∀ w, edgeUnionFrequency G w ≤ edgeUnionFrequency G v) ↔
      isHighest (spider (threeLengths a b c)) (e.symm v) := by
    simp only [edgeUnionFrequency_eq, isHighest]
    constructor
    · intro hv w
      simpa [frequency_equiv e _ G he] using hv (e w)
    · intro hv w
      simpa [frequency_equiv e _ G he] using hv (e.symm w)
  rw [h, classification_graph a b c ha hab hbc]
  constructor
  · rintro ⟨p,hp,hr,hc⟩
    exact ⟨p,hp,by simpa using congrArg e hr,hc⟩
  · rintro ⟨p,hp,hr,hc⟩
    exact ⟨p,hp,by simpa using congrArg e.symm hr,hc⟩

end SpiderFrequency.Semantics
