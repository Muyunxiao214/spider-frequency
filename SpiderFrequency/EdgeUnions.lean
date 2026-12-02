module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency

variable {V : Type*}

def IsEdgeUnion (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ edges : Set (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    ∀ x, x ∈ U ↔ ∃ y, (x,y) ∈ edges ∨ (y,x) ∈ edges

def HasSupport (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, G.Adj x y

/-- The admissible vertex sets are exactly the unions of available edges. -/
theorem edgeUnion_iff_support (G : SimpleGraph V) (U : Finset V) :
    IsEdgeUnion G U ↔ HasSupport G U := by
  constructor
  · rintro ⟨F,hF,hU⟩ x hx
    obtain ⟨y,hy | hy⟩ := (hU x).1 hx
    · exact ⟨y,(hU y).2 ⟨x, Or.inr hy⟩,hF _ hy⟩
    · exact ⟨y,(hU y).2 ⟨x, Or.inl hy⟩,G.adj_symm (hF _ hy)⟩
  · intro hu
    refine ⟨{e | e.1 ∈ U ∧ e.2 ∈ U ∧ G.Adj e.1 e.2}, fun e he ↦ he.2.2, ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hadj⟩ := hu x hx
      exact ⟨y, Or.inl ⟨hx,hy,hadj⟩⟩
    · rintro ⟨y,hy | hy⟩
      · exact hy.1
      · exact hy.2.1

open Classical

noncomputable def admissible [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (HasSupport G)

private lemma mem_admissible [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    U ∈ admissible G ↔ HasSupport G U := by
  simp [admissible]

noncomputable def Z [Fintype V] (G : SimpleGraph V) : ℕ := (admissible G).card

noncomputable def vertexFrequency [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ((admissible G).filter (fun U ↦ v ∈ U)).card

private lemma support_map_induce (G : SimpleGraph V) (p : Set V) (U : Finset p) :
    HasSupport (G.induce p) U ↔ HasSupport G (U.map (Function.Embedding.subtype (fun x : V ↦ x ∈ p))) := by
  constructor
  · intro hv x hx
    obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hy,ha⟩ := hv _ hx'
    exact ⟨y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,ha⟩
  · intro hv x hx
    obtain ⟨y,hy,ha⟩ := hv x.1 (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
    exact ⟨y',hy',ha⟩

private theorem avoiding_count [Fintype V] (G : SimpleGraph V) (v : V) :
    ((admissible G).filter (fun U ↦ v ∉ U)).card = Z (G.induce {x | x ≠ v}) := by
  let p : Set V := {x | x ≠ v}
  let e : p ↪ V := Function.Embedding.subtype (fun x : V ↦ x ∈ p)
  let inj : Finset p ↪ Finset V := ⟨Finset.map e, Finset.map_injective e⟩
  have heq : (admissible (G.induce p)).map inj =
      (admissible G).filter (fun U ↦ v ∉ U) := by
    ext U
    simp only [Finset.mem_map, Finset.mem_filter, mem_admissible]
    constructor
    · rintro ⟨S, hs, rfl⟩
      refine ⟨(support_map_induce G p S).1 hs, ?_⟩
      intro h
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp (show v ∈ S.map e from h)
      exact x.2 (show x.1 = v from he)
    · rintro ⟨hU,hv⟩
      let S := U.subtype (fun x : V ↦ x ∈ p)
      have hm : S.map e = U := by
        ext a
        constructor
        · intro h
          obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
          exact (show x.1 = a from he) ▸ (Finset.mem_subtype.mp hx)
        · intro ha
          have hne : a ≠ v := fun h ↦ hv (h ▸ ha)
          exact Finset.mem_map.mpr ⟨⟨a,hne⟩, Finset.mem_subtype.mpr ha, rfl⟩
      exact ⟨S,(support_map_induce G p S).2 (hm.symm ▸ hU),hm⟩
  rw [← heq, Finset.card_map]
  rfl

/-- Subtract the number of edge unions in the vertex-deleted graph. -/
theorem frequency_eq_delete [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexFrequency G v = Z G - Z (G.induce {x | x ≠ v}) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := admissible G) (fun (U : Finset V) ↦ v ∈ U)
  rw [avoiding_count] at h
  change vertexFrequency G v + Z (G.induce {x | x ≠ v}) = Z G at h
  omega

end SpiderFrequency

