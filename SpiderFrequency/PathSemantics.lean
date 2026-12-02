module

public import SpiderFrequency
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

public section

namespace SpiderFrequency.Semantics

open Classical

@[expose] noncomputable def number {α : Type*} (P : α → Prop) : ℚ := Nat.card (Subtype P)

theorem number_congr {α β : Type*} [Fintype α] [Fintype β] {P : α → Prop} {Q : β → Prop}
    (e : α ≃ β) (h : ∀ x, P x ↔ Q (e x)) : number P = number Q := by
  unfold number
  exact_mod_cast Nat.card_congr (e.subtypeEquiv h)

theorem number_iff {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    number P = number Q := number_congr (Equiv.refl α) h

theorem number_partition {α : Type*} [Fintype α] (P Q : α → Prop) :
    number P = number (fun x ↦ P x ∧ Q x) + number (fun x ↦ P x ∧ ¬ Q x) := by
  have e := (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x ↦ ¬ Q x))).symm.trans
      (Equiv.sumCompl (fun x : Subtype P ↦ Q x.1))
  have h := Nat.card_congr e
  rw [Nat.card_sum] at h
  unfold number
  exact_mod_cast h.symm

theorem number_pi {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, Fintype (α i)]
    (P : ∀ i, α i → Prop) :
    number (fun f : (∀ i, α i) ↦ ∀ i, P i (f i)) = ∏ i, number (P i) := by
  let e : { f : ∀ i, α i // ∀ i, P i (f i) } ≃ ∀ i, Subtype (P i) :=
    ⟨fun f i ↦ ⟨f.1 i, f.2 i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
      fun f ↦ rfl, fun f ↦ rfl⟩
  unfold number
  norm_cast
  rw [Nat.card_congr e, Nat.card_pi]

theorem number_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) (Q : β → Prop) :
    number (fun f : α × β ↦ P f.1 ∧ Q f.2) = number P * number Q := by
  let e : { f : α × β // P f.1 ∧ Q f.2 } ≃ Subtype P × Subtype Q :=
    ⟨fun f ↦ (⟨f.1.1, f.2.1⟩, ⟨f.1.2, f.2.2⟩), fun f ↦ ⟨(f.1.1, f.2.1), f.1.2, f.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold number
  exact_mod_cast (Nat.card_congr e).trans (Nat.card_prod _ _)

@[expose] def rootSelected {n : ℕ} (f : Fin n → Bool) : Prop := ∃ i, i.val = 0 ∧ f i = true

@[expose] def pathAdj {n : ℕ} (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Each selected point has a selected neighbor. The head may use its external parent. -/
@[expose] def pathOK {n : ℕ} (parent : Bool) (f : Fin n → Bool) : Prop :=
  ∀ i, f i = true → (parent = true ∧ i.val = 0) ∨ ∃ j, f j = true ∧ pathAdj i j

@[simp] theorem rootSelected_cons {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    rootSelected (Fin.cons b f) ↔ b = true := by
  constructor
  · rintro ⟨i, hi, hs⟩
    have h : i = 0 := Fin.ext hi
    simpa [h] using hs
  · exact fun h ↦ ⟨0, rfl, by simpa using h⟩

theorem pathOK_cons {n : ℕ} (parent b : Bool) (f : Fin n → Bool) :
    pathOK parent (Fin.cons b f) ↔ pathOK b f ∧ (b = true → parent = true ∨ rootSelected f) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hs := h i.succ (by simpa using hi)
      rcases hs with ⟨_, hs⟩ | ⟨j, hj, ha⟩
      · simp at hs
      · refine Fin.cases ?_ (fun k ↦ ?_) j hj ha
        · intro hb ha
          simp [pathAdj] at ha
          exact Or.inl ⟨by simpa using hb, by omega⟩
        · intro hb ha
          exact Or.inr ⟨k, by simpa using hb, by simpa [pathAdj] using ha⟩
    · intro hb
      rcases h 0 (by simpa using hb) with ⟨hp, _⟩ | ⟨j, hj, ha⟩
      · exact Or.inl hp
      · right
        refine Fin.cases ?_ (fun k ↦ ?_) j hj ha
        · simp [pathAdj]
        · intro hs ha
          exact ⟨k, by simpa [pathAdj] using ha, by simpa using hs⟩
  · rintro ⟨hf, hb⟩ i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · intro hs
      rcases hb (by simpa using hs) with hp | ⟨j, hj, hjs⟩
      · exact Or.inl ⟨hp, rfl⟩
      · exact Or.inr ⟨j.succ, by simpa using hjs, by simp [pathAdj, hj]⟩
    · intro hs
      rcases hf k (by simpa using hs) with ⟨hp, hk⟩ | ⟨j, hj, ha⟩
      · exact Or.inr ⟨0, by simpa using hp, by simp [pathAdj, hk]⟩
      · exact Or.inr ⟨j.succ, by simpa using hj, by simpa [pathAdj] using ha⟩

theorem pathOK_mono {n : ℕ} (f : Fin n → Bool) : pathOK false f → pathOK true f := by
  intro h i hi
  exact (h i hi).imp_left (fun hf ↦ ⟨rfl, hf.2⟩)

theorem pathOK_no_root {n : ℕ} (f : Fin n → Bool) (h : ¬ rootSelected f) :
    pathOK true f ↔ pathOK false f := by
  refine ⟨?_, pathOK_mono f⟩
  intro hvalid i hi
  rcases hvalid i hi with ⟨_, hzero⟩ | hneighbor
  · exact False.elim (h ⟨i, hzero, hi⟩)
  · exact Or.inr hneighbor

private theorem number_cons {n : ℕ} (b : Bool) (P : (Fin (n + 1) → Bool) → Prop)
    (Q : (Fin n → Bool) → Prop) (h : ∀ f, P (Fin.cons b f) ↔ Q f) :
    number (fun f ↦ P f ∧ f 0 = b) = number Q := by
  have rebuild (f : { f : Fin (n + 1) → Bool // P f ∧ f 0 = b }) :
      Fin.cons b (Fin.tail f.1) = f.1 :=
    (congrArg (fun v ↦ Fin.cons v (Fin.tail f.1)) f.2.2.symm).trans (Fin.cons_self_tail _)
  let e : { f : Fin (n + 1) → Bool // P f ∧ f 0 = b } ≃ Subtype Q :=
    { toFun := fun f ↦ ⟨Fin.tail f.1, (h _).1 (rebuild f ▸ f.2.1)⟩
      invFun := fun f ↦ ⟨Fin.cons b f.1, (h _).2 f.2, Fin.cons_zero _ _⟩
      left_inv := fun f ↦ Subtype.ext (rebuild f)
      right_inv := by
        intro f
        apply Subtype.ext
        funext i
        change (Fin.cons b f.1 : Fin (n + 1) → Bool) i.succ = f.1 i
        simp }
  unfold number
  exact_mod_cast Nat.card_congr e

@[expose] noncomputable def offCount (n : ℕ) : ℚ :=
  number (fun f : Fin n → Bool ↦ pathOK false f ∧ ¬ rootSelected f)

@[expose] noncomputable def closedCount (n : ℕ) : ℚ := number (pathOK (n := n) false)

@[expose] noncomputable def openCount (n : ℕ) : ℚ := number (pathOK (n := n) true)

theorem offCount_succ (n : ℕ) : offCount (n + 1) = closedCount n := by
  unfold offCount closedCount
  rw [number_iff (Q := fun f ↦ pathOK false f ∧ f 0 = false)]
  · apply number_cons false
    intro f
    simp [pathOK_cons]
  · intro f
    have hroot : rootSelected f ↔ f 0 = true := by
      rw [← rootSelected_cons (f 0) (Fin.tail f), Fin.cons_self_tail]
    simp [hroot]

private theorem count_head_off (n : ℕ) (parent : Bool) :
    number (fun f : Fin (n + 1) → Bool ↦ pathOK parent f ∧ ¬ f 0 = true) = closedCount n := by
  rw [number_iff (Q := fun f ↦ pathOK parent f ∧ f 0 = false)]
  · apply number_cons false
    intro f
    simp [pathOK_cons]
  · intro f
    simp [Bool.not_eq_true]

theorem closedCount_succ (n : ℕ) : closedCount (n + 1) = closedCount n + openCount n - offCount n := by
  unfold closedCount at *
  rw [number_partition (pathOK false) (fun f : Fin (n + 1) → Bool ↦ f 0 = true)]
  rw [count_head_off n false]
  rw [number_cons true _ (fun f ↦ pathOK true f ∧ rootSelected f) (by intro f; simp [pathOK_cons])]
  have h := number_partition (pathOK (n := n) true) rootSelected
  have heq : number (fun f : Fin n → Bool ↦ pathOK true f ∧ ¬ rootSelected f) = offCount n := by
    apply number_iff
    intro f
    by_cases hf : rootSelected f
    · simp [hf]
    · simp [hf, pathOK_no_root f hf]
  rw [heq] at h
  change openCount n = _ + offCount n at h
  change _ = closedCount n + openCount n - offCount n
  linarith only [h]

theorem openCount_succ (n : ℕ) : openCount (n + 1) = closedCount n + openCount n := by
  unfold openCount
  rw [number_partition (pathOK true) (fun f : Fin (n + 1) → Bool ↦ f 0 = true), count_head_off n true]
  rw [number_cons true _ (pathOK true) (by intro f; simp [pathOK_cons])]
  ring

private theorem number_empty_path (P : (Fin 0 → Bool) → Prop) (h : ∀ f, P f) : number P = 1 := by
  unfold number
  let : Unique (Subtype P) :=
    { default := ⟨default, h default⟩, uniq := fun f ↦ Subtype.ext (Subsingleton.elim _ _) }
  norm_num [Nat.card_unique]

theorem path_counts (n : ℕ) : offCount n = (path n).a ∧ closedCount n = total (path n) ∧
    openCount n = total (path n) + (path n).c := by
  induction n with
  | zero =>
    have ha : offCount 0 = 1 := number_empty_path _ (by
      intro f; exact ⟨fun i ↦ Fin.elim0 i, fun ⟨i, _, _⟩ ↦ Fin.elim0 i⟩)
    have hb : closedCount 0 = 1 := number_empty_path _ (fun _ i ↦ Fin.elim0 i)
    have hc : openCount 0 = 1 := number_empty_path _ (fun _ i ↦ Fin.elim0 i)
    norm_num [ha, hb, hc, path, appendPath, total]
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    rw [offCount_succ, closedCount_succ, openCount_succ, ha, hb, hc]
    change total (path n) = (extend (path n)).a ∧
      total (path n) + (total (path n) + (path n).c) - (path n).a = total (extend (path n)) ∧
      total (path n) + (total (path n) + (path n).c) = total (extend (path n)) + (extend (path n)).c
    simp only [extend, total]
    exact ⟨trivial, by ring, by ring⟩

/-- Join two paths with an unselected point between them. -/
def withGap (k : ℕ) : (n : ℕ) → (Fin n → Bool) → (Fin k → Bool) → Fin (k + 1 + n) → Bool
  | 0, _, g => Fin.cons false g
  | n+1, f, g => Fin.cons (f 0) (withGap k n (Fin.tail f) g)

@[expose] def gap (k n : ℕ) : Fin (k + 1 + n) := ⟨n, by omega⟩

@[simp] theorem gap_succ (k n : ℕ) : gap k (n + 1) = (gap k n).succ := by
  apply Fin.ext
  rfl

@[simp] theorem withGap_at_gap (k n : ℕ) (f : Fin n → Bool) (g : Fin k → Bool) :
    withGap k n f g (gap k n) = false := by
  induction n with
  | zero => exact Fin.cons_zero _ _
  | succ n ih => simp [withGap, ih]

@[simp] theorem rootSelected_gap (k n : ℕ) (f : Fin n → Bool) (g : Fin k → Bool) :
    rootSelected (withGap k n f g) ↔ rootSelected f := by
  cases n with
  | zero => simp [withGap, rootSelected]
  | succ n =>
    rw [withGap, rootSelected_cons, ← rootSelected_cons (f 0) (Fin.tail f), Fin.cons_self_tail]

theorem pathOK_gap (k n : ℕ) (parent : Bool) (f : Fin n → Bool) (g : Fin k → Bool) :
    pathOK parent (withGap k n f g) ↔ pathOK parent f ∧ pathOK false g := by
  induction n generalizing parent with
  | zero => simp [withGap, pathOK_cons, show pathOK parent f from fun i ↦ Fin.elim0 i]
  | succ n ih =>
    rw [withGap, pathOK_cons, ih, rootSelected_gap]
    have h := pathOK_cons parent (f 0) (Fin.tail f)
    rw [Fin.cons_self_tail] at h
    tauto

private def gapEquivData (k : ℕ) : (n : ℕ) →
    { e : ((Fin n → Bool) × (Fin k → Bool)) ≃ { f : Fin (k + 1 + n) → Bool // f (gap k n) = false } //
      ∀ f g, (e (f,g)).1 = withGap k n f g }
  | 0 =>
    ⟨{
      toFun := fun f ↦ ⟨withGap k 0 f.1 f.2, withGap_at_gap k 0 f.1 f.2⟩
      invFun := fun f ↦ (Fin.elim0, Fin.tail f.1)
      left_inv := by
        rintro ⟨f,g⟩
        refine Prod.ext (Subsingleton.elim _ _) ?_
        funext i
        change (Fin.cons false g : Fin (k + 1) → Bool) i.succ = g i
        simp
      right_inv := by
        intro f
        apply Subtype.ext
        have h : f.1 0 = false := f.2
        change Fin.cons false (Fin.tail f.1) = f.1
        exact (congrArg (fun b ↦ Fin.cons b (Fin.tail f.1)) h.symm).trans (Fin.cons_self_tail _) },
      fun _ _ ↦ rfl⟩
  | n+1 =>
    let recData := gapEquivData k n
    ⟨{
      toFun := fun f ↦ ⟨withGap k (n+1) f.1 f.2, withGap_at_gap k (n+1) f.1 f.2⟩
      invFun := fun f ↦
        let tail : { g : Fin (k + 1 + n) → Bool // g (gap k n) = false } := ⟨Fin.tail f.1, f.2⟩
        let w := recData.1.symm tail
        (Fin.cons (f.1 0) w.1, w.2)
      left_inv := by
        rintro ⟨f,g⟩
        have h : recData.1.symm ⟨withGap k n (Fin.tail f) g, withGap_at_gap _ _ _ _⟩ = (Fin.tail f, g) := by
          apply (recData.1.symm_apply_eq).2
          exact (Subtype.ext (recData.2 (Fin.tail f) g)).symm
        dsimp [withGap]
        simp [h]
      right_inv := by
        intro f
        let t : { g : Fin (k + 1 + n) → Bool // g (gap k n) = false } := ⟨Fin.tail f.1, f.2⟩
        let w := recData.1.symm t
        have h : withGap k n w.1 w.2 = Fin.tail f.1 := by
          have he := congrArg Subtype.val (recData.1.apply_symm_apply t)
          change (recData.1 w).1 = _ at he
          exact (recData.2 w.1 w.2).symm.trans he
        apply Subtype.ext
        change withGap k (n+1) (Fin.cons (f.1 0) w.1) w.2 = f.1
        simp [withGap, h] }, fun _ _ ↦ rfl⟩

/-- Removing the prescribed off site splits an assignment into two independent words. -/
def gapEquiv (k n : ℕ) :
    ((Fin n → Bool) × (Fin k → Bool)) ≃ { f : Fin (k + 1 + n) → Bool // f (gap k n) = false } :=
  (gapEquivData k n).1

@[simp] theorem gapEquiv_apply (k n : ℕ) (f : Fin n → Bool) (g : Fin k → Bool) :
    (gapEquiv k n (f,g)).1 = withGap k n f g := (gapEquivData k n).2 f g

end SpiderFrequency.Semantics
