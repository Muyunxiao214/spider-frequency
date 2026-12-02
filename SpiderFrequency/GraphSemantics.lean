module

public import SpiderFrequency.PathSemantics
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.Semantics

open Classical

def selectedSupport {V : Type*} (G : SimpleGraph V) (f : V → Bool) : Prop :=
  ∀ x, f x = true → ∃ y, f y = true ∧ G.Adj x y

private noncomputable def finsetBits {V : Type*} [Fintype V] : Finset V ≃ (V → Bool) :=
  { toFun := fun U v ↦ decide (v ∈ U)
    invFun := fun f ↦ Finset.univ.filter (fun v ↦ f v = true)
    left_inv := by intro U; ext v; simp
    right_inv := by intro f; funext v; cases h : f v <;> simp [h] }

private theorem bits_selected {V : Type*} [Fintype V] (U : Finset V) (v : V) :
    finsetBits U v = true ↔ v ∈ U := by simp [finsetBits]

private theorem number_finsets {V : Type*} [Fintype V] (P : Finset V → Prop) [DecidablePred P] :
    number P = ((Finset.univ.powerset.filter P).card : ℚ) := by
  unfold number
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : Finset.univ.powerset = (Finset.univ : Finset (Finset V)) := by
    ext U
    simp
  rw [h]

theorem number_supported {V : Type*} [Fintype V] (G : SimpleGraph V) :
    number (selectedSupport G) = (Z G : ℚ) := by
  rw [← number_congr (P := HasSupport G) finsetBits]
  · exact number_finsets _
  · intro U
    simp only [selectedSupport, HasSupport, bits_selected]

theorem number_avoiding_add_frequency {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    number (fun f ↦ selectedSupport G f ∧ f v = false) + (vertexFrequency G v : ℚ) = (Z G : ℚ) := by
  have h := number_partition (selectedSupport G) (fun f ↦ f v = true)
  have heq : number (fun f ↦ selectedSupport G f ∧ f v = true) = (vertexFrequency G v : ℚ) := by
    rw [← number_congr (P := fun U ↦ HasSupport G U ∧ v ∈ U) finsetBits]
    · unfold vertexFrequency admissible
      rw [Finset.filter_filter]
      exact number_finsets (fun U : Finset V ↦ HasSupport G U ∧ v ∈ U)
    · intro U
      simp only [selectedSupport, HasSupport, bits_selected]
  have hf : number (fun f ↦ selectedSupport G f ∧ ¬f v = true) =
      number (fun f ↦ selectedSupport G f ∧ f v = false) :=
    number_iff (fun f ↦ by cases f v <;> simp)
  rw [number_supported, heq, hf] at h
  linarith

variable {ι : Type*}

abbrev Vertex (L : ι → ℕ) := Option ((i : ι) × Fin (L i))

def spiderAdj (L : ι → ℕ) : Vertex L → Vertex L → Prop
  | none, none => False
  | none, some y => y.2.val = 0
  | some x, none => x.2.val = 0
  | some x, some y => x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

/-- The centre is `none`. On each arm, the point at distance `j+1` has index `j`. -/
def spider (L : ι → ℕ) : SimpleGraph (Vertex L) where
  Adj := spiderAdj L
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [spiderAdj, eq_comm, or_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp [spiderAdj]⟩

abbrev Words (L : ι → ℕ) := ∀ i, Fin (L i) → Bool

def wordsEquiv (L : ι → ℕ) : (Vertex L → Bool) ≃ Bool × Words L :=
  { toFun := fun f ↦ (f none, fun i j ↦ f (some ⟨i,j⟩))
    invFun := fun f ↦ fun v ↦ match v with
      | none => f.1
      | some s => f.2 s.1 s.2
    left_inv := by intro f; funext v; cases v <;> rfl
    right_inv := by intro f; rfl }

def spiderOK {L : ι → ℕ} (b : Bool) (f : Words L) : Prop :=
  (∀ i, pathOK b (f i)) ∧ (b = true → ∃ i, rootSelected (f i))

theorem supported_iff_spiderOK (L : ι → ℕ) (f : Vertex L → Bool) :
    selectedSupport (spider L) f ↔ spiderOK (f none) (fun i j ↦ f (some ⟨i,j⟩)) := by
  constructor
  · intro h
    constructor
    · intro i j hs
      obtain ⟨y, hy, ha⟩ := h (some ⟨i,j⟩) hs
      cases y with
      | none => exact Or.inl ⟨hy, ha⟩
      | some y =>
        obtain ⟨k,l⟩ := y
        change i = k ∧ _ at ha
        obtain ⟨rfl,ha⟩ := ha
        exact Or.inr ⟨l, hy, ha⟩
    · intro hb
      obtain ⟨y,hy,ha⟩ := h none hb
      cases y with
      | none => exact False.elim ha
      | some y => exact ⟨y.1, y.2, ha, hy⟩
  · rintro ⟨h, hc⟩ x hx
    cases x with
    | none =>
      obtain ⟨i,j,hj,hs⟩ := hc hx
      exact ⟨some ⟨i,j⟩, hs, hj⟩
    | some x =>
      obtain ⟨i,j⟩ := x
      rcases h i j hx with ⟨hb,hj⟩ | ⟨k,hk,ha⟩
      · exact ⟨none, hb, hj⟩
      · exact ⟨some ⟨i,k⟩, hk, ⟨rfl,ha⟩⟩

theorem number_bool_cases {α : Type*} [Fintype α] (P : Bool × α → Prop) :
    number P = number (fun f ↦ P (false,f)) + number (fun f ↦ P (true,f)) := by
  let e : Subtype P ≃ { f : α // P (false,f) } ⊕ { f : α // P (true,f) } :=
    { toFun := fun ⟨⟨b,f⟩,h⟩ ↦ match b with
        | false => Sum.inl ⟨f,h⟩
        | true => Sum.inr ⟨f,h⟩
      invFun := fun f ↦ match f with
        | Sum.inl ⟨f,h⟩ => ⟨(false,f),h⟩
        | Sum.inr ⟨f,h⟩ => ⟨(true,f),h⟩
      left_inv := by rintro ⟨⟨b,f⟩,h⟩; cases b <;> rfl
      right_inv := by rintro (⟨f,h⟩ | ⟨f,h⟩) <;> rfl }
  unfold number
  exact_mod_cast (Nat.card_congr e).trans Nat.card_sum

theorem number_bool_fixed {α : Type*} (P : Bool × α → Prop) (b : Bool) :
    number (fun f ↦ P f ∧ f.1 = b) = number (fun f ↦ P (b,f)) := by
  let e : { f : Bool × α // P f ∧ f.1 = b } ≃ { f : α // P (b,f) } :=
    { toFun := fun ⟨⟨c,f⟩,hp,hc⟩ ↦ ⟨f,hc ▸ hp⟩
      invFun := fun ⟨f,h⟩ ↦ ⟨(b,f),h,rfl⟩
      left_inv := by rintro ⟨⟨c,f⟩,hp,rfl⟩; rfl
      right_inv := by intro f; rfl }
  unfold number
  exact_mod_cast Nat.card_congr e

variable [Fintype ι]

theorem count_words (L : ι → ℕ) : number (fun f : Bool × Words L ↦ spiderOK f.1 f.2) =
    (∏ i, closedCount (L i)) + (∏ i, openCount (L i)) - ∏ i, offCount (L i) := by
  rw [number_bool_cases]
  have hf : number (fun f : Words L ↦ spiderOK false f) = ∏ i, closedCount (L i) := by
    calc
      _ = number (fun f : Words L ↦ ∀ i, pathOK false (f i)) := number_iff (by intro f; simp [spiderOK])
      _ = _ := number_pi _
  have ht := number_partition (fun f : Words L ↦ ∀ i, pathOK true (f i))
    (fun f ↦ ∃ i, rootSelected (f i))
  have hQ : number (fun f : Words L ↦ ∀ i, pathOK true (f i)) = ∏ i, openCount (L i) := number_pi _
  have hA : number (fun f : Words L ↦ (∀ i, pathOK true (f i)) ∧ ¬ ∃ i, rootSelected (f i)) =
      ∏ i, offCount (L i) := by
    unfold offCount
    rw [← number_pi (fun i (f : Fin (L i) → Bool) ↦ pathOK false f ∧ ¬ rootSelected f)]
    apply number_iff
    intro f
    constructor
    · rintro ⟨hp, hr⟩ i
      have h : ¬ rootSelected (f i) := fun his ↦ hr ⟨i,his⟩
      exact ⟨(pathOK_no_root _ h).1 (hp i),h⟩
    · intro h
      exact ⟨fun i ↦ pathOK_mono _ (h i).1, fun ⟨i,hi⟩ ↦ (h i).2 hi⟩
  have hs : number (fun f : Words L ↦ spiderOK true f) =
      number (fun f : Words L ↦ (∀ i, pathOK true (f i)) ∧ ∃ i, rootSelected (f i)) :=
    number_iff (by intro f; simp [spiderOK])
  rw [hQ, hA] at ht
  rw [hf, hs]
  linarith

theorem spider_Z (L : ι → ℕ) : (Z (spider L) : ℚ) =
    (∏ i, closedCount (L i)) + (∏ i, openCount (L i)) - ∏ i, offCount (L i) := by
  rw [← number_supported, ← count_words]
  exact number_congr (wordsEquiv L) (supported_iff_spiderOK L)

theorem spider_avoiding_center (L : ι → ℕ) :
    number (fun f ↦ selectedSupport (spider L) f ∧ f none = false) = ∏ i, closedCount (L i) := by
  calc
    _ = number (fun f : Bool × Words L ↦ spiderOK f.1 f.2 ∧ f.1 = false) :=
      number_congr (wordsEquiv L) (fun f ↦ and_congr (supported_iff_spiderOK L f) Iff.rfl)
    _ = number (fun f : Words L ↦ spiderOK false f) := number_bool_fixed _ _
    _ = number (fun f : Words L ↦ ∀ i, pathOK false (f i)) := number_iff (by intro f; simp [spiderOK])
    _ = _ := number_pi _

abbrev armLengths (L : ι → ℕ) (n : ℕ) : Option ι → ℕ
  | none => n
  | some i => L i

def joinWords (L : ι → ℕ) (n : ℕ) (s : Fin n → Bool) (f : Words L) : Words (armLengths L n)
  | none => s
  | some i => f i

omit [Fintype ι] in
@[simp] theorem joinWords_none (L : ι → ℕ) (n : ℕ) (s : Fin n → Bool) (f : Words L) :
    joinWords L n s f none = s := by rfl

omit [Fintype ι] in
@[simp] theorem joinWords_some (L : ι → ℕ) (n : ℕ) (s : Fin n → Bool) (f : Words L) (i : ι) :
    joinWords L n s f (some i) = f i := by rfl

omit [Fintype ι] in
theorem spiderOK_join (L : ι → ℕ) (b : Bool) {n : ℕ} (s : Fin n → Bool) (f : Words L) :
    spiderOK b (joinWords L n s f) ↔
      pathOK b s ∧ (∀ i, pathOK b (f i)) ∧
        (b = true → rootSelected s ∨ ∃ i, rootSelected (f i)) := by
  have hf : (∀ i, pathOK b (joinWords L n s f i)) ↔ pathOK b s ∧ ∀ i, pathOK b (f i) :=
    ⟨fun h ↦ ⟨h none, fun i ↦ h (some i)⟩, fun ⟨hs,h⟩ i ↦ by cases i; exact hs; exact h _⟩
  have hr : (∃ i, rootSelected (joinWords L n s f i)) ↔ rootSelected s ∨ ∃ i, rootSelected (f i) := by
    constructor
    · rintro ⟨i, h⟩
      cases i with
      | none => exact Or.inl h
      | some i => exact Or.inr ⟨i,h⟩
    · rintro (h | ⟨i,h⟩)
      · exact ⟨none,h⟩
      · exact ⟨some i,h⟩
  unfold spiderOK
  rw [hf, hr, and_assoc]

private def cutWordEquiv (L : ι → ℕ) (k n : ℕ) :
    ((Bool × Words (armLengths L n)) × (Fin k → Bool)) ≃
      { f : Bool × Words (armLengths L (k+1+n)) // f.2 none (gap k n) = false } :=
  { toFun := fun f ↦ ⟨(f.1.1, joinWords L _ (withGap k n (f.1.2 none) f.2)
       (fun i ↦ f.1.2 (some i))), withGap_at_gap _ _ _ _⟩
    invFun := fun f ↦
      let parts := (gapEquiv k n).symm ⟨f.1.2 none, f.2⟩
      ((f.1.1, joinWords L n parts.1 (fun i ↦ f.1.2 (some i))), parts.2)
    left_inv := by
      rintro ⟨⟨b,f⟩,g⟩
      have h : (gapEquiv k n).symm ⟨withGap k n (f none) g, withGap_at_gap _ _ _ _⟩ = (f none, g) := by
        apply (Equiv.symm_apply_eq _).2
        exact (Subtype.ext (gapEquiv_apply ..)).symm
      dsimp only
      simp only [joinWords_none, joinWords_some]
      rw [h]
      congr 1
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      cases i <;> rfl
    right_inv := by
      intro f
      let g := (gapEquiv k n).symm ⟨f.1.2 none, f.2⟩
      have h : withGap k n g.1 g.2 = f.1.2 none := by
        rw [← gapEquiv_apply]
        exact congrArg Subtype.val ((gapEquiv k n).apply_symm_apply ⟨f.1.2 none, f.2⟩)
      apply Subtype.ext
      dsimp only
      simp only [joinWords_none, joinWords_some]
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      cases i with
      | none => exact h
      | some i => rfl }

theorem spider_avoiding_arm (L : ι → ℕ) (k n : ℕ) :
    number (fun f ↦ selectedSupport (spider (armLengths L (k+1+n))) f ∧
      f (some ⟨none, gap k n⟩) = false) =
      (Z (spider (armLengths L n)) : ℚ) * closedCount k := by
  let W := Bool × Words (armLengths L (k+1+n))
  let P : W → Prop := fun f ↦ spiderOK f.1 f.2
  let Q : W → Prop := fun f ↦ f.2 none (gap k n) = false
  have h₁ : number (fun f : W ↦ P f ∧ Q f) = number (fun f : Subtype Q ↦ P f.val) := by
    unfold number
    exact_mod_cast Nat.card_congr ((Equiv.subtypeEquivRight (fun _ ↦ and_comm)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter Q P).symm)
  have h₂ : number (fun f : Subtype Q ↦ P f.val) = number
      (fun f : (Bool × Words (armLengths L n)) × (Fin k → Bool) ↦
        spiderOK f.1.1 f.1.2 ∧ pathOK false f.2) := by
    symm
    apply number_congr (cutWordEquiv L k n)
    rintro ⟨⟨b,f⟩,g⟩
    have hf : joinWords L n (f none) (fun i ↦ f (some i)) = f := by
      funext i
      cases i <;> rfl
    change (spiderOK b f ∧ pathOK false g) ↔
      spiderOK b (joinWords L _ (withGap k n (f none) g) (fun i ↦ f (some i)))
    rw [spiderOK_join, pathOK_gap, rootSelected_gap]
    have H := spiderOK_join L b (f none) (fun i ↦ f (some i))
    rw [hf] at H
    rw [H]
    tauto
  calc
    _ = number (fun f : W ↦ P f ∧ Q f) := number_congr (wordsEquiv _)
      (fun f ↦ and_congr (supported_iff_spiderOK _ f) Iff.rfl)
    _ = _ := h₁
    _ = _ := h₂
    _ = number (fun f : Bool × Words (armLengths L n) ↦ spiderOK f.1 f.2) * closedCount k :=
      number_prod (fun f : Bool × Words (armLengths L n) ↦ spiderOK f.1 f.2) (pathOK false)
    _ = _ := by rw [count_words, spider_Z]

theorem spider_Z_arm (L : ι → ℕ) (n : ℕ) :
    (Z (spider (armLengths L n)) : ℚ) =
      total (appendPath ⟨∏ i, closedCount (L i),
        (∏ i, openCount (L i)) - ∏ i, offCount (L i), ∏ i, offCount (L i)⟩ n) := by
  rw [spider_Z, ← glue_path]
  simp only [Fintype.prod_option, armLengths, glue]
  obtain ⟨ha, hb, hc⟩ := path_counts n
  rw [ha, hb, hc]
  unfold total
  ring

theorem number_equiv_supported {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (H : SimpleGraph W)
    (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (f : V → Bool) :
    selectedSupport G f ↔ selectedSupport H (e.arrowCongr (Equiv.refl Bool) f) := by
  constructor
  · intro h y hy
    obtain ⟨z,hz,ha⟩ := h (e.symm y) hy
    exact ⟨e z, by simpa using hz, by simpa using (he _ _).mp ha⟩
  · intro h x hx
    obtain ⟨z,hz,ha⟩ := h (e x) (by simpa using hx)
    exact ⟨e.symm z, hz, (he _ _).mpr (by simpa using ha)⟩

theorem avoiding_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph V) (H : SimpleGraph W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (v : V) :
    number (fun f ↦ selectedSupport G f ∧ f v = false) =
      number (fun f ↦ selectedSupport H f ∧ f (e v) = false) := by
  apply number_congr (e.arrowCongr (Equiv.refl Bool))
  intro f
  exact and_congr (number_equiv_supported e G H he f) (by simp)

theorem frequency_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph V) (H : SimpleGraph W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) (v : V) :
    vertexFrequency G v = vertexFrequency H (e v) := by
  have hZ : (Z G : ℚ) = (Z H : ℚ) := by
    simp only [← number_supported]
    exact number_congr (e.arrowCongr (Equiv.refl Bool)) (number_equiv_supported e G H he)
  have h := number_avoiding_add_frequency G v
  have h' := number_avoiding_add_frequency H (e v)
  rw [avoiding_equiv e G H he v, hZ] at h
  exact_mod_cast (show (vertexFrequency G v : ℚ) = vertexFrequency H (e v) by linarith)

theorem Z_equiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph V) (H : SimpleGraph W) (he : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) :
    (Z G : ℚ) = (Z H : ℚ) := by
  simp only [← number_supported]
  exact number_congr (e.arrowCongr (Equiv.refl Bool)) (number_equiv_supported e G H he)

abbrev remaining {ι : Type*} (L : ι → ℕ) (i : ι) : {j : ι // j ≠ i} → ℕ := fun j ↦ L j.1

noncomputable instance (priority := 1100) remainingFintype {ι : Type*} [Fintype ι] (i : ι) :
    Fintype {j : ι // j ≠ i} := Fintype.ofFinite _

noncomputable def otherArms {ι : Type*} [Fintype ι] (L : ι → ℕ) : List ℕ :=
  (Finset.univ.toList : List ι).map (fun i ↦ L i - 1)

theorem otherArms_length {ι : Type*} [Fintype ι] (L : ι → ℕ) : (otherArms L).length = Fintype.card ι := by
  simp [otherArms]

theorem state_otherArms {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) :
    otherState (otherArms L) = ⟨∏ i, closedCount (L i),
        (∏ i, openCount (L i)) - ∏ i, offCount (L i), ∏ i, offCount (L i)⟩ := by
  have he : ∀ i, L i - 1 + 1 = L i := fun i ↦ by have h := hL i; omega
  simp only [otherState, product, otherArms, List.map_map, Finset.prod_map_toList,
    Function.comp_apply, he, pathCount]
  have ha (n : ℕ) := (path_counts n).1
  have hb (n : ℕ) := (path_counts n).2.1
  have hc (n : ℕ) := (path_counts n).2.2
  simp only [ha, hb, hc]

theorem spider_graph_Z {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (n : ℕ) :
    (Z (spider (armLengths L n)) : ℚ) = spiderCount (otherArms L) n := by
  rw [spider_Z_arm, spiderCount, state_otherArms L hL]

theorem avoiding_center_model {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (n : ℕ) :
    number (fun f ↦ selectedSupport (spider (armLengths L n)) f ∧ f none = false) =
      centerAbsent (otherArms L) n := by
  rw [spider_avoiding_center, centerAbsent, state_otherArms L hL]
  simp [Fintype.prod_option, (path_counts n).2.1, pathCount, mul_comm]

theorem avoiding_gap_model {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (k n : ℕ) :
    number (fun f ↦ selectedSupport (spider (armLengths L (k+1+n))) f ∧
      f (some ⟨none, gap k n⟩) = false) = pointAbsent (otherArms L) (k+1+n) (n+1) := by
  rw [spider_avoiding_arm, spider_graph_Z L hL, (path_counts k).2.1]
  have hk : k+1+n-(n+1) = k := by omega
  simp [pointAbsent, hk, spiderCount, pathCount]

theorem centerFrequency_graph {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (n : ℕ) :
    (vertexFrequency (spider (armLengths L n)) none : ℚ) = centerFrequency (otherArms L) n := by
  have h := number_avoiding_add_frequency (spider (armLengths L n)) none
  rw [avoiding_center_model L hL, spider_graph_Z L hL] at h
  unfold centerFrequency
  linarith

theorem pointFrequency_graph {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i)
    (n : ℕ) (j : Fin n) :
    (vertexFrequency (spider (armLengths L n)) (some ⟨none,j⟩) : ℚ) =
      pointFrequency (otherArms L) n (j.val+1) := by
  obtain ⟨j,hj⟩ := j
  have hn : n = (n-1-j)+1+j := by omega
  generalize n-1-j = k at hn
  subst n
  have h := number_avoiding_add_frequency (spider (armLengths L (k+1+j)))
    (some ⟨none, gap k j⟩)
  rw [avoiding_gap_model L hL, spider_graph_Z L hL] at h
  unfold pointFrequency
  have he : (⟨j,hj⟩ : Fin (k+1+j)) = gap k j := by apply Fin.ext; rfl
  rw [he]
  change (vertexFrequency (spider (armLengths L (k+1+j))) (some ⟨none,gap k j⟩) : ℚ) =
    spiderCount (otherArms L) (k+1+j) - pointAbsent (otherArms L) (k+1+j) (j+1)
  linarith

noncomputable def distinguish {ι : Type*} (L : ι → ℕ) (i : ι) :
    Vertex (armLengths (remaining L i) (L i)) ≃ Vertex L :=
  Equiv.optionCongr <| Equiv.sigmaCongr (Equiv.optionSubtypeNe i) fun j ↦ finCongr (by
    cases j <;> simp [armLengths])

theorem distinguish_adj {ι : Type*} (L : ι → ℕ) (i : ι)
    (x y : Vertex (armLengths (remaining L i) (L i))) :
    (spider (armLengths (remaining L i) (L i))).Adj x y ↔
      (spider L).Adj (distinguish L i x) (distinguish L i y) := by
  cases x <;> cases y <;>
    simp [distinguish, spider, spiderAdj, Equiv.sigmaCongr, Equiv.sigmaCongrLeft,
      Equiv.sigmaCongrRight, Equiv.optionCongr]
  intro _
  exact ((Equiv.optionSubtypeNe i).injective.eq_iff).symm

@[simp] theorem distinguish_center {ι : Type*} (L : ι → ℕ) (i : ι) : distinguish L i none = none := by
  rfl

@[simp] theorem distinguish_point {ι : Type*} (L : ι → ℕ) (i : ι) (j : Fin (L i)) :
    distinguish L i (some ⟨none,j⟩) = some ⟨i,j⟩ := by
  simp [distinguish, Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, Equiv.optionCongr]

set_option maxHeartbeats 1800000 in
theorem actual_center {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (i : ι) :
    (vertexFrequency (spider L) none : ℚ) = centerFrequency (otherArms (remaining L i)) (L i) := by
  have h := frequency_equiv (distinguish L i) _ _ (distinguish_adj L i) none
  rw [distinguish_center] at h
  rw [← h]
  exact centerFrequency_graph (remaining L i) (fun j ↦ hL j.1) (L i)

set_option maxHeartbeats 1800000 in
theorem actual_point {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i) (i : ι) (j : Fin (L i)) :
    (vertexFrequency (spider L) (some ⟨i,j⟩) : ℚ) = pointFrequency (otherArms (remaining L i)) (L i) (j.val+1) := by
  have h := frequency_equiv (distinguish L i) _ _ (distinguish_adj L i) (some ⟨none,j⟩)
  rw [distinguish_point] at h
  rw [← h]
  exact pointFrequency_graph (remaining L i) (fun k ↦ hL k.1) (L i) j

set_option maxHeartbeats 1800000 in
theorem avoiding_actual_point {ι : Type*} [Fintype ι] (L : ι → ℕ) (i : ι) (j : Fin (L i)) :
    number (fun f ↦ selectedSupport (spider L) f ∧ f (some ⟨i,j⟩) = false) =
      (Z (spider (armLengths (remaining L i) j.val)) : ℚ) * closedCount (L i - 1 - j.val) := by
  have h := avoiding_equiv (distinguish L i) _ _ (distinguish_adj L i) (some ⟨none,j⟩)
  rw [distinguish_point] at h
  rw [← h]
  clear h
  generalize L i = n at j ⊢
  obtain ⟨j,hj⟩ := j
  have hn : n = (n-1-j)+1+j := by omega
  generalize n-1-j = k at hn
  subst n
  have he : (⟨j,hj⟩ : Fin (k+1+j)) = gap k j := by apply Fin.ext; rfl
  rw [he]
  exact spider_avoiding_arm _ _ _

theorem replacing_Z {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → ℕ) (i : ι) (n : ℕ) :
    (Z (spider (armLengths (remaining L i) n)) : ℚ) = Z (spider (Function.update L i n)) := by
  let L' := Function.update L i n
  have h := Z_equiv (distinguish L' i) _ _ (distinguish_adj L' i)
  have he : L' i = n := by simp [L']
  have hf : remaining L' i = remaining L i := by
    funext j
    simp [L', remaining, j.property]
  rw [he, hf] at h
  exact h

theorem remaining_card {ι : Type*} [Fintype ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
  simpa using Fintype.card_congr (Equiv.optionSubtypeNe i)

def isHighest {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w, vertexFrequency G w ≤ vertexFrequency G v

/-- Direct count of distinct vertex sets that are unions of edges and contain `v`. -/
noncomputable def edgeUnionFrequency {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.powerset.filter (fun U ↦ IsEdgeUnion G U ∧ v ∈ U)).card

@[simp] theorem edgeUnionFrequency_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    edgeUnionFrequency G v = vertexFrequency G v := by
  unfold edgeUnionFrequency vertexFrequency admissible
  rw [Finset.filter_filter]
  congr 1
  ext U
  simp [edgeUnion_iff_support]

/-- Every noncentral maximizer in a spider with at least three arms is adjacent to a leaf. -/
theorem highest_is_leafNeighbor {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hcount : 3 ≤ Fintype.card ι) (i : ι) (j : Fin (L i))
    (h : isHighest (spider L) (some ⟨i,j⟩)) : j.val + 2 = L i := by
  have hal : 2 ≤ (otherArms (remaining L i)).length := by
    rw [otherArms_length]
    have h := remaining_card i
    omega
  have hc : centerFrequency (otherArms (remaining L i)) (L i) ≤
      pointFrequency (otherArms (remaining L i)) (L i) (j.val+1) := by
    rw [← actual_center L hL i, ← actual_point L hL i j]
    exact_mod_cast h none
  have hm (s : ℕ) (hs : 1 ≤ s) (ht : s ≤ L i) :
      pointFrequency (otherArms (remaining L i)) (L i) s ≤
        pointFrequency (otherArms (remaining L i)) (L i) (j.val+1) := by
    let k : Fin (L i) := ⟨s-1, by omega⟩
    have he : k.val+1 = s := by dsimp [k]; omega
    rw [← he, ← actual_point L hL i k, ← actual_point L hL i j]
    exact_mod_cast h (some ⟨i,k⟩)
  exact maximal_arm_is_penultimate _ hal _ _ (by omega) (by have := j.isLt; omega) hc hm

/-- Four or more arms force strict central dominance in the actual edge-union family. -/
theorem center_unique_graph {ι : Type*} [Fintype ι] (L : ι → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hcount : 4 ≤ Fintype.card ι) (v : Vertex L) (hv : v ≠ none) :
    vertexFrequency (spider L) v < vertexFrequency (spider L) none := by
  cases v with
  | none => contradiction
  | some s =>
    obtain ⟨i,j⟩ := s
    have hal : 3 ≤ (otherArms (remaining L i)).length := by
      rw [otherArms_length]
      have h := remaining_card i
      omega
    have h := center_unique _ hal (L i) (j.val+1) (by omega) (by have := j.isLt; omega)
    rw [← actual_center L hL i, ← actual_point L hL i j] at h
    exact_mod_cast h

end SpiderFrequency.Semantics
