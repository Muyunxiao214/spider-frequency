module

public import SpiderFrequency.EdgeUnions
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency

structure State where
  a : ℚ
  b : ℚ
  c : ℚ

def total (s : State) : ℚ := s.a + s.b

def extend (s : State) : State := ⟨s.a + s.b, s.b + s.c, s.a⟩

def appendPath (s : State) : ℕ → State
  | 0 => s
  | n+1 => extend (appendPath s n)

def path (n : ℕ) : State := appendPath ⟨1, 0, 0⟩ n

def pathCount (n : ℕ) : ℚ := total (path n)

def glue (s t : State) : ℚ :=
  s.a * total t + s.b * (total t + t.c) + s.c * (t.b + t.c)

def product (f : ℕ → ℚ) (arms : List ℕ) : ℚ := (arms.map f).prod

/-- Each list entry is the arm length minus one. -/
def otherState (arms : List ℕ) : State :=
  let a := product (fun n ↦ pathCount (n+1)) arms
  let c := product (fun n ↦ (path (n+1)).a) arms
  let q := product (fun n ↦ pathCount (n+1) + (path (n+1)).c) arms
  ⟨a, q-c, c⟩

private lemma append_extend (s : State) (n : ℕ) :
    appendPath (extend s) n = extend (appendPath s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [appendPath] using congrArg extend ih

private lemma glue_extend (s t : State) :
    glue s (extend t) = glue (extend s) t := by
  simp only [glue, extend, total]
  ring

theorem glue_path (s : State) (n : ℕ) : glue s (path n) = total (appendPath s n) := by
  induction n generalizing s with
  | zero => simp [glue, path, appendPath, total]
  | succ n ih =>
    change glue s (extend (path n)) = _
    rw [glue_extend, ih, append_extend]
    rfl

private lemma path_extend (n : ℕ) : path (n+1) = extend (path n) := rfl

private lemma path_bounds (n : ℕ) :
    0 < (path (n+1)).a ∧ 0 ≤ (path (n+1)).b ∧ 0 < (path (n+1)).c ∧
    (path (n+1)).b ≤ (path (n+1)).a ∧ (path (n+1)).c ≤ (path (n+1)).a ∧
    (path (n+1)).a ≤ 2 * (path (n+1)).c := by
  induction n with
  | zero => norm_num [path, appendPath, extend]
  | succ n ih =>
    obtain ⟨ha,hb,hc,hy,hz,ht⟩ := ih
    simp only [path_extend, extend] at *
    -- These inequalities are preserved by the one-child transition.
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma path_b_half (n : ℕ) : (path (n+2)).a ≤ 2 * (path (n+2)).b := by
  obtain ⟨_,hb,_,_,_,ht⟩ := path_bounds n
  change (path (n+1)).a + (path (n+1)).b ≤ 2 * ((path (n+1)).b + (path (n+1)).c)
  linarith

private lemma path_u_bound (n : ℕ) : 0 < (path n).a ∧
    0 ≤ (path n).b + (path n).c ∧ (path n).b + (path n).c ≤ 2 * (path n).a := by
  cases n with
  | zero => norm_num [path, appendPath, extend]
  | succ n =>
    obtain ⟨ha,hb,hc,hy,hz,_⟩ := path_bounds n
    exact ⟨ha, by linarith, by linarith⟩

private lemma pathCount_pos (n : ℕ) : 0 < pathCount (n+1) := by
  obtain ⟨ha,hb,_⟩ := path_bounds n
  unfold pathCount total
  linarith

private lemma path_b_pos (n : ℕ) : 0 < (path (n+2)).b := by
  have ha := (path_bounds (n+1)).1
  linarith [path_b_half n]

private lemma aProduct_pos (arms : List ℕ) : 0 < (otherState arms).a := by
  apply List.prod_pos
  intro y hy
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hy
  exact pathCount_pos n

private lemma cProduct_pos (arms : List ℕ) : 0 < (otherState arms).c := by
  apply List.prod_pos
  intro y hy
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hy
  exact (path_bounds n).1

private lemma c_le_a (arms : List ℕ) : (otherState arms).c ≤ (otherState arms).a := by
  apply List.prod_map_le_prod_map₀
  · exact fun n _ ↦ (path_bounds n).1.le
  · intro n _
    change (path (n+1)).a ≤ (path (n+1)).a + (path (n+1)).b
    linarith [(path_bounds n).2.1]

private lemma other_b_pos (arms : List ℕ) (hn : arms ≠ []) : 0 < (otherState arms).b := by
  have hp : product (fun n ↦ pathCount (n+1)) arms <
      product (fun n ↦ pathCount (n+1) + (path (n+1)).c) arms := by
    apply List.prod_map_lt_prod_map hn
    · exact fun n _ ↦ pathCount_pos n
    · intro n _
      linarith [(path_bounds n).2.2.1]
  have hc := c_le_a arms
  change product (fun n ↦ (path (n+1)).a) arms ≤ product (fun n ↦ pathCount (n+1)) arms at hc
  change 0 < product (fun n ↦ pathCount (n+1) + (path (n+1)).c) arms -
    product (fun n ↦ (path (n+1)).a) arms
  linarith

private lemma split_member {x : ℕ} {ls : List ℕ} (h : x ∈ ls) :
    ∃ pr po, ls = pr ++ x :: po := by
  induction ls with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨[],l,by simp [h]⟩
    · obtain ⟨pr,po,he⟩ := ih h
      exact ⟨a::pr,po,by rw [he]; rfl⟩

private lemma c_lt_a_of_nonzero {arms : List ℕ} {n : ℕ} (hn : n ∈ arms) (hn0 : n ≠ 0) :
    (otherState arms).c < (otherState arms).a := by
  obtain ⟨pre,post,rfl⟩ := split_member hn
  have hp := c_le_a pre
  have hq := c_le_a post
  have hcp := cProduct_pos pre
  have hcq := cProduct_pos post
  have hpa := aProduct_pos pre
  have hpq := aProduct_pos post
  have hv : (path (n+1)).a < pathCount (n+1) := by
    cases n with
    | zero => contradiction
    | succ n =>
      unfold pathCount total
      linarith [path_b_pos n]
  have hupos := (path_bounds n).1
  change product (fun n ↦ (path (n+1)).a) (pre ++ n :: post) <
    product (fun n ↦ pathCount (n+1)) (pre ++ n :: post)
  simp only [product, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  exact (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right hv hcq) hcp).trans_le
      (mul_le_mul hp (mul_le_mul_of_nonneg_left hq (pathCount_pos n).le)
        (mul_nonneg (pathCount_pos n).le hcq.le) hpa.le)

private lemma all_zero_states (arms : List ℕ) (hzero : ∀ n ∈ arms, n = 0) :
    (otherState arms).a = 1 ∧ total (otherState arms) = 2 ^ arms.length := by
  have aux : product (fun n ↦ pathCount (n+1)) arms = 1 ∧
      product (fun n ↦ (path (n+1)).a) arms = 1 ∧
      product (fun n ↦ pathCount (n+1) + (path (n+1)).c) arms = 2^arms.length := by
    induction arms with
    | nil => simp [product]
    | cons n ns ih =>
      have hn := hzero n (by simp)
      obtain ⟨ha,hc,hq⟩ := ih (fun m hm ↦ hzero m (by simp [hm]))
      subst n
      simp [product, pathCount, total, path, appendPath, extend] at ha hc hq ⊢
      rw [pow_succ]
      refine ⟨ha, hc, ?_⟩
      rw [hq]
      ring
  obtain ⟨ha,hc,hq⟩ := aux
  exact ⟨ha, by simp only [otherState, total, ha, hc, hq]; ring⟩

private lemma append_bounds (s : State) (ha : 0 < s.a) (hb : 0 < s.b)
    (hc : 0 < s.c) (hca : s.c ≤ s.a) (k : ℕ) :
    0 < (appendPath s k).a ∧ 0 < (appendPath s k).b ∧ 0 < (appendPath s k).c ∧
      (appendPath s k).c ≤ (appendPath s k).a := by
  induction k with
  | zero => exact ⟨ha,hb,hc,hca⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc,hle⟩ := ih
    simp only [appendPath, extend]
    exact ⟨by linarith, by linarith, ha, by linarith⟩

private lemma other_append_bounds {arms : List ℕ} (h : arms ≠ []) (k : ℕ) :
    0 < (appendPath (otherState arms) k).a ∧ 0 < (appendPath (otherState arms) k).b ∧
    0 < (appendPath (otherState arms) k).c ∧
    (appendPath (otherState arms) k).c ≤ (appendPath (otherState arms) k).a :=
  append_bounds _ (aProduct_pos arms) (other_b_pos arms h) (cProduct_pos arms) (c_le_a arms) k

private lemma append_add (s : State) (k n : ℕ) :
    appendPath (appendPath s k) n = appendPath s (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change extend (appendPath (appendPath s k) n) = extend (appendPath s (k+n))
    rw [ih]

private lemma split_identity (s : State) (n : ℕ) :
    total s * pathCount (n+1) - total (appendPath s n) =
      (s.a-s.c)*((path n).b+(path n).c) + s.b*(path n).b := by
  rw [← glue_path]
  simp only [glue, total, pathCount, path_extend, extend]
  ring

/-- The internal-vertex comparison, with k sites before and n+1 sites after
the deleted arm site. The positive arm length is k+n+2. -/
theorem interior (arms : List ℕ) (hlen : 2 ≤ arms.length) (k n : ℕ) (hn : 1 ≤ n) :
    min ((otherState arms).a * pathCount (k+n+2)) (total (appendPath (otherState arms) (k+n))) <
      total (appendPath (otherState arms) k) * pathCount (n+1) := by
  let s := otherState arms
  have hne : arms ≠ [] := by intro he; simp [he] at hlen
  let t := appendPath s k
  have hd := split_identity t n
  rw [append_add] at hd
  obtain ⟨ha,hb,hc,hca⟩ := other_append_bounds hne k
  have hu := (path_u_bound n).2.1
  have hnp : 0 < n := by omega
  have hy : 0 ≤ (path n).b := by
    cases n with
    | zero => omega
    | succ n => exact (path_bounds n).2.1
  have hpos : 0 < (t.a-t.c)*((path n).b+(path n).c) + t.b*(path n).b ∨
      (k=0 ∧ n=1 ∧ s.a=s.c) := by
    by_cases hn2 : 2 ≤ n
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = j+2 := ⟨n-2, by omega⟩
      exact Or.inl (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hca) hu)
        (mul_pos hb (path_b_pos j)))
    have hn1 : n = 1 := by omega
    subst n
    by_cases hgt : t.c < t.a
    · left
      have hh : 0 < (path 1).b + (path 1).c := by norm_num [path, appendPath, extend]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hgt) hh) (mul_nonneg hb.le hy)
    have heq : t.a=t.c := le_antisymm (le_of_not_gt hgt) hca
    cases k with
    | zero => exact Or.inr ⟨rfl,rfl,heq⟩
    | succ k =>
      obtain ⟨_,hb0,_,_⟩ := other_append_bounds hne k
      change (appendPath s k).a + (appendPath s k).b = (appendPath s k).a at heq
      exact False.elim (by linarith)
  rcases hpos with hp | ⟨rfl,rfl,heq⟩
  · apply lt_of_le_of_lt (min_le_right _ _)
    exact sub_pos.mp (hd.symm ▸ hp)
  · have hzero : ∀ i ∈ arms, i = 0 := by
      intro i hi
      by_contra h
      exact (c_lt_a_of_nonzero hi h).ne heq.symm
    obtain ⟨ha,hz⟩ := all_zero_states arms hzero
    have hpow : (4 : ℚ) ≤ 2 ^ arms.length := by
      calc
        (4 : ℚ) = 2^2 := by norm_num
        _ ≤ 2 ^ arms.length := pow_le_pow_right₀ (by norm_num) hlen
    refine (min_le_left _ _).trans_lt ?_
    change (otherState arms).a * pathCount 3 < total (otherState arms) * pathCount 2
    rw [ha,hz,show pathCount 3=4 by norm_num [pathCount, total, path, appendPath, extend],show pathCount 2=2 by norm_num [pathCount, total, path, appendPath, extend]]
    linarith

private theorem product_lower {arms : List ℕ} (f : ℕ → ℚ) (r : ℚ)
    (hr : 0 ≤ r) (h : ∀ n ∈ arms, r ≤ f n / pathCount (n+1)) :
    r^arms.length * product (fun n ↦ pathCount (n+1)) arms ≤ product f arms := by
  have hmul := List.prod_map_le_prod_map₀ (s := arms) (fun n ↦ r * pathCount (n+1)) f
    (fun n _ ↦ mul_nonneg hr (pathCount_pos n).le)
    (fun n hn ↦ (le_div_iff₀ (pathCount_pos n)).1 (h n hn))
  simpa [product, List.prod_map_mul, List.prod_replicate] using hmul

private theorem product_upper {arms : List ℕ} (f : ℕ → ℚ) (r : ℚ)
    (h0 : ∀ n ∈ arms, 0 ≤ f n) (h : ∀ n ∈ arms, f n / pathCount (n+1) ≤ r) :
    product f arms ≤ r^arms.length * product (fun n ↦ pathCount (n+1)) arms := by
  have hmul := List.prod_map_le_prod_map₀ (s := arms) f (fun n ↦ r * pathCount (n+1)) h0
    (fun n hn ↦ (div_le_iff₀ (pathCount_pos n)).1 (h n hn))
  simpa [product, List.prod_map_mul, List.prod_replicate] using hmul

private def shiftedCount (n : ℕ) : ℚ := pathCount (n+1) + (path (n+1)).c

private lemma shifted_ratio (n : ℕ) : 5/4 ≤ shiftedCount n / pathCount (n+1) := by
  obtain ⟨_,_,_,hy,_,ht⟩ := path_bounds n
  apply (le_div_iff₀ (pathCount_pos n)).2
  unfold shiftedCount pathCount total
  linarith

private lemma path_a_ratio {n : ℕ} (hn : n ≠ 0) :
    (path (n+1)).a / pathCount (n+1) ≤ 2/3 := by
  cases n with
  | zero => contradiction
  | succ n =>
    apply (div_le_iff₀ (pathCount_pos (n+1))).2
    unfold pathCount total
    linarith [path_b_half n]

private lemma three_arm_bound {arms : List ℕ} (hl : 3 ≤ arms.length) :
    let s := otherState arms
    s.a < s.b ∧ 5*s.a < 3*s.b + 2*s.c := by
  let A := product (fun n ↦ pathCount (n+1)) arms
  let C := product (fun n ↦ (path (n+1)).a) arms
  let Q := product shiftedCount arms
  have hA : 0 < A := aProduct_pos arms
  have hCA : C ≤ A := c_le_a arms
  change A < Q-C ∧ 5*A < 3*(Q-C)+2*C
  by_cases hz : 0 ∈ arms
  · obtain ⟨pre,post,heq⟩ := split_member hz
    have hl2 : 2 ≤ (pre ++ post).length := by rw [heq] at hl; simp at hl ⊢; omega
    have hb := product_lower (arms := pre ++ post) shiftedCount (5/4)
      (by norm_num) (fun n _ ↦ shifted_ratio n)
    have hpow : (25/16 : ℚ) ≤ (5/4)^((pre ++ post).length) := by
      calc
        (25/16 : ℚ) = (5/4)^2 := by norm_num
        _ ≤ (5/4)^((pre ++ post).length) := pow_le_pow_right₀ (by norm_num) hl2
    have hAp : 0 < product (fun n ↦ pathCount (n+1)) (pre ++ post) := aProduct_pos _
    have hb' := (mul_le_mul_of_nonneg_right hpow hAp.le).trans hb
    have hAx : A = product (fun n ↦ pathCount (n+1)) (pre ++ post) := by
      dsimp [A]; rw [heq]; simp [product, show pathCount 1=1 by norm_num [pathCount, total, path, appendPath, extend]]
    have hQx : Q = 2 * product shiftedCount (pre ++ post) := by
      dsimp [Q]; rw [heq]
      simp only [product,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
        show shiftedCount 0=2 by norm_num [shiftedCount, pathCount, total, path, appendPath, extend]]
      ring
    have ht : (25/8:ℚ)*A ≤ Q := by rw [hAx,hQx]; linarith only [hb']
    constructor <;> linarith
  · have hb := product_lower (arms := arms) shiftedCount (5/4) (by norm_num)
      (fun n _ ↦ shifted_ratio n)
    have hpow : (15/8 : ℚ) ≤ (5/4)^arms.length :=
      (by norm_num : (15/8 : ℚ) ≤ (5/4)^3).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5/4) hl)
    have hQ : (15/8)*A ≤ Q := (mul_le_mul_of_nonneg_right hpow hA.le).trans hb
    have hc := product_upper (arms := arms) (fun n ↦ (path (n+1)).a) (2/3)
      (fun n _ ↦ (path_bounds n).1.le)
      (fun n hn ↦ path_a_ratio (fun hx ↦ hz (hx ▸ hn)))
    have hpow' : (2/3 : ℚ)^arms.length ≤ 1/2 :=
      (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 2/3)
        (by norm_num : (2/3:ℚ) ≤ 1) hl).trans (by norm_num)
    have hC : C ≤ 1/2*A := hc.trans (mul_le_mul_of_nonneg_right hpow' hA.le)
    constructor <;> linarith

/-- With three or more other arms, deleting the centre leaves fewer unions than
deleting a penultimate site of the chosen arm, whose length is k+2. -/
theorem center_vs_penultimate (arms : List ℕ) (hl : 3 ≤ arms.length) (k : ℕ) :
    (otherState arms).a * pathCount (k+2) < total (appendPath (otherState arms) k) := by
  let s := otherState arms
  let p := path k
  obtain ⟨hB,hQ⟩ := three_arm_bound hl
  obtain ⟨hx,hu,hu'⟩ := path_u_bound k
  have hid : total (appendPath s k) - s.a * pathCount (k+2) =
      (s.b-s.a)*p.a + (s.b+s.c-2*s.a)*(p.b+p.c) := by
    rw [← glue_path]
    simp only [glue,total,pathCount,path_extend,extend,p]
    ring
  have hp : 0 < (s.b-s.a)*p.a + (s.b+s.c-2*s.a)*(p.b+p.c) := by
    by_cases hnon : 0 ≤ s.b+s.c-2*s.a
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hB) hx) (mul_nonneg hnon hu)
    have hq : s.b+s.c-2*s.a < 0 := lt_of_not_ge hnon
    have hmul := mul_le_mul_of_nonpos_left hu' hq.le
    have hstrict : 0 < (3*s.b+2*s.c-5*s.a)*p.a := mul_pos (sub_pos.mpr hQ) hx
    nlinarith
  exact sub_pos.mp (hid.symm ▸ hp)


/-- Total number of unions in the recursive model, with an arm of length l
and the other arm lengths encoded as positive lengths minus one. -/
def spiderCount (arms : List ℕ) (l : ℕ) : ℚ :=
  total (appendPath (otherState arms) l)

def centerAbsent (arms : List ℕ) (l : ℕ) : ℚ :=
  (otherState arms).a * pathCount l

def pointAbsent (arms : List ℕ) (l j : ℕ) : ℚ :=
  total (appendPath (otherState arms) (j-1)) * pathCount (l-j)

def centerFrequency (arms : List ℕ) (l : ℕ) : ℚ :=
  spiderCount arms l - centerAbsent arms l

def pointFrequency (arms : List ℕ) (l j : ℕ) : ℚ :=
  spiderCount arms l - pointAbsent arms l j

private lemma absent_of_penultimate (arms : List ℕ) (l : ℕ) (hl : 2 ≤ l) :
    pointAbsent arms l (l-1) = total (appendPath (otherState arms) (l-2)) := by
  have h1 : l-(l-1) = 1 := by omega
  have h2 : l-1-1 = l-2 := by omega
  simp [pointAbsent,h1,h2,show pathCount 1=1 by norm_num [pathCount,total,path,appendPath,extend]]

private lemma absent_of_leaf (arms : List ℕ) (l : ℕ) :
    pointAbsent arms l l = total (appendPath (otherState arms) (l-1)) := by
  simp [pointAbsent,pathCount,total,path,appendPath]

private lemma leaf_short (arms : List ℕ) (hlen : 2 ≤ arms.length) :
    pointFrequency arms 1 1 < centerFrequency arms 1 := by
  have hne : arms ≠ [] := by intro he; simp [he] at hlen
  have hb := other_b_pos arms hne
  unfold pointFrequency centerFrequency centerAbsent
  rw [absent_of_leaf]
  simp only [Nat.sub_self,appendPath,total,show pathCount 1=1 by norm_num [pathCount,total,path,appendPath,extend]]
  linarith

private lemma leaf_long (arms : List ℕ) (hlen : 2 ≤ arms.length) (l : ℕ) (hl : 2 ≤ l) :
    pointFrequency arms l l < pointFrequency arms l (l-1) := by
  have hne : arms ≠ [] := by intro he; simp [he] at hlen
  obtain ⟨_,hb,hc,_⟩ := other_append_bounds hne (l-2)
  have hi : l-1 = (l-2)+1 := by omega
  unfold pointFrequency
  rw [absent_of_leaf, absent_of_penultimate arms l hl, hi]
  simp only [appendPath,extend,total] at *
  linarith

private lemma internal_frequency (arms : List ℕ) (hlen : 2 ≤ arms.length) (l j : ℕ)
    (hj : 1 ≤ j) (hi : j+2 ≤ l) :
    pointFrequency arms l j < max (centerFrequency arms l) (pointFrequency arms l (l-1)) := by
  have he₁ : j-1+(l-j-1)+2 = l := by omega
  have he₂ : j-1+(l-j-1) = l-2 := by omega
  have he₃ : l-j-1+1 = l-j := by omega
  have h := interior arms hlen (j-1) (l-j-1) (by omega)
  rw [he₁,he₂,he₃,← absent_of_penultimate arms l (by omega)] at h
  change min (centerAbsent arms l) (pointAbsent arms l (l-1)) < pointAbsent arms l j at h
  rcases le_total (centerAbsent arms l) (pointAbsent arms l (l-1)) with h₁ | h₂
  · rw [min_eq_left h₁] at h
    apply lt_of_lt_of_le _ (le_max_left _ _)
    unfold centerFrequency pointFrequency
    linarith
  · rw [min_eq_right h₂] at h
    apply lt_of_lt_of_le _ (le_max_right _ _)
    unfold pointFrequency
    linarith

/-- On each arm, a vertex beats or ties both the centre and every site on its
own arm only if it is the neighbour of that arm's leaf. -/
theorem maximal_arm_is_penultimate (arms : List ℕ) (hlen : 2 ≤ arms.length)
    (l j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l)
    (hc : centerFrequency arms l ≤ pointFrequency arms l j)
    (hm : ∀ i, 1 ≤ i → i ≤ l → pointFrequency arms l i ≤ pointFrequency arms l j) :
    j+1 = l := by
  by_cases h : l=1
  · have hj1 : j=1 := by omega
    subst l
    subst j
    exact False.elim ((leaf_short arms hlen).not_ge hc)
  have hl : 2 ≤ l := by omega
  have hle := hm (l-1) (by omega) (by omega)
  by_cases hleaf : j=l
  · subst j
    exact False.elim ((leaf_long arms hlen l hl).not_ge hle)
  by_contra hnot
  exact (internal_frequency arms hlen l j hj (by omega)).not_ge (max_le hc hle)

/-- When the spider has four or more arms, each noncentral vertex is strictly
less frequent than the centre, in the recursive model. -/
theorem center_unique (arms : List ℕ) (hlen : 3 ≤ arms.length)
    (l j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l) :
    pointFrequency arms l j < centerFrequency arms l := by
  have hlen2 : 2 ≤ arms.length := by omega
  by_cases hshort : l=1
  · have hj1 : j=1 := by omega
    subst l
    subst j
    exact leaf_short arms hlen2
  have hl : 2 ≤ l := by omega
  have hp : pointFrequency arms l (l-1) < centerFrequency arms l := by
    have hh := center_vs_penultimate arms hlen (l-2)
    rw [show l-2+2 = l by omega, ← absent_of_penultimate arms l hl] at hh
    change centerAbsent arms l < pointAbsent arms l (l-1) at hh
    unfold pointFrequency centerFrequency
    linarith
  by_cases hleaf : j=l
  · rw [hleaf]
    exact (leaf_long arms hlen2 l hl).trans hp
  by_cases hpen : j=l-1
  · simpa [hpen] using hp
  have h := internal_frequency arms hlen2 l j hj (by omega)
  rwa [max_eq_left hp.le] at h

end SpiderFrequency


