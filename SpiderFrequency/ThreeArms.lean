module

public import SpiderFrequency
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.ThreeArms

inductive Candidate where
  | center | first | second | third
  deriving DecidableEq

open Candidate

private def addState (s t : State) : State := ⟨s.a + t.a, s.b + t.b, s.c + t.c⟩

private lemma path_four (n : ℕ) :
    path (n + 4) = addState (addState (path (n + 3)) (path (n + 2))) (path n) := by
  change extend (extend (extend (extend (path n)))) =
    addState (addState (extend (extend (extend (path n)))) (extend (extend (path n)))) (path n)
  cases path n
  simp only [addState, extend]
  congr 1 <;> ring

/-- Inverse of two path extensions. It is used for leaf-neighbours on arms of length at least two. -/
def shorten (s : State) : State := ⟨s.b - s.a + s.c, s.a - s.b, s.b - s.c⟩

private lemma shorten_extend (s : State) : shorten (extend (extend s)) = s := by
  cases s
  simp only [shorten, extend]
  congr 1 <;> ring

private lemma shorten_path (n : ℕ) (h : 2 ≤ n) : shorten (path n) = path (n - 2) := by
  have he : n - 2 + 2 = n := by omega
  have hpath : path n = extend (extend (path (n - 2))) := congrArg path he.symm
  rw [hpath, shorten_extend]

/-- Number of edge unions in the three-arm model, allowing arms of length zero. -/
def count (s t u : State) : ℚ :=
  total s * total t * total u +
    (total s + s.c) * (total t + t.c) * (total u + u.c) - s.a * t.a * u.a

def cost (v : Candidate) (s t u : State) : ℚ :=
  match v with
  | center => total s * total t * total u
  | first => count (shorten s) t u
  | second => count s (shorten t) u
  | third => count s t (shorten u)

/-- For valid candidates, the number of unions avoiding the candidate. -/
def absent (v : Candidate) (i j k : ℕ) : ℚ := cost v (path i) (path j) (path k)

theorem first_absent (i j k : ℕ) (hi : 2 ≤ i) :
    absent first i j k = count (path (i - 2)) (path j) (path k) := by
  simp [absent, cost, shorten_path i hi]

theorem second_absent (i j k : ℕ) (hj : 2 ≤ j) :
    absent second i j k = count (path i) (path (j - 2)) (path k) := by
  simp [absent, cost, shorten_path j hj]

theorem third_absent (i j k : ℕ) (hk : 2 ≤ k) :
    absent third i j k = count (path i) (path j) (path (k - 2)) := by
  simp [absent, cost, shorten_path k hk]

theorem count_eq_spiderCount (i j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    count (path i) (path j) (path k) = spiderCount [j - 1, k - 1] i := by
  have hj' : j - 1 + 1 = j := by omega
  have hk' : k - 1 + 1 = k := by omega
  unfold spiderCount
  rw [← glue_path]
  simp [otherState, product, hj', hk', pathCount, count, glue, total]
  ring

theorem center_absent_eq_model (i j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    absent center i j k = centerAbsent [j - 1, k - 1] i := by
  have hj' : j - 1 + 1 = j := by omega
  have hk' : k - 1 + 1 = k := by omega
  simp [absent, cost, centerAbsent, otherState, product, hj', hk', pathCount]
  ring

theorem first_absent_eq_model (i j k : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    absent first i j k = pointAbsent [j - 1, k - 1] i (i - 1) := by
  have h1 : i - (i - 1) = 1 := by omega
  have h2 : i - 1 - 1 = i - 2 := by omega
  rw [first_absent i j k hi, count_eq_spiderCount _ j k hj hk]
  norm_num [pointAbsent, spiderCount, h1, h2, pathCount, total, path, appendPath, extend]

private lemma add_left (v : Candidate) (s s' t u : State) :
    cost v (addState s s') t u = cost v s t u + cost v s' t u := by
  cases v <;> simp only [cost, count, total, shorten, addState] <;> ring

private lemma add_mid (v : Candidate) (s t t' u : State) :
    cost v s (addState t t') u = cost v s t u + cost v s t' u := by
  cases v <;> simp only [cost, count, total, shorten, addState] <;> ring

private lemma add_right (v : Candidate) (s t u u' : State) :
    cost v s t (addState u u') = cost v s t u + cost v s t u' := by
  cases v <;> simp only [cost, count, total, shorten, addState] <;> ring

private def difference (w v : Candidate) (i j k : ℕ) : ℚ := absent v i j k - absent w i j k

private lemma positive_from_four (f : ℕ → ℚ) (L : ℕ)
    (step : ∀ n, f (n + 4) = f (n + 3) + f (n + 2) + f n)
    (base : ∀ n, L ≤ n → n < L + 4 → 0 < f n) (n : ℕ) (hn : L ≤ n) : 0 < f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < L + 4
    · exact base n hn h
    have he : n = (n - 4) + 4 := by omega
    rw [he, step]
    exact add_pos (add_pos (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)))
      (ih _ (by omega) (by omega))

private lemma diff_left (w v : Candidate) (j k n : ℕ) :
    difference w v (n+4) j k =
      difference w v (n+3) j k + difference w v (n+2) j k + difference w v n j k := by
  simp only [difference, absent]
  rw [path_four]
  simp only [add_left]
  ring

private lemma diff_mid (w v : Candidate) (i k n : ℕ) :
    difference w v i (n+4) k =
      difference w v i (n+3) k + difference w v i (n+2) k + difference w v i n k := by
  simp only [difference, absent]
  rw [path_four]
  simp only [add_mid]
  ring

private lemma diff_right (w v : Candidate) (i j n : ℕ) :
    difference w v i j (n+4) =
      difference w v i j (n+3) + difference w v i j (n+2) + difference w v i j n := by
  simp only [difference, absent]
  rw [path_four]
  simp only [add_right]
  ring

private lemma right_box (w v : Candidate) (i j L : ℕ)
    (base : ∀ k, L ≤ k → k < L + 4 → 0 < difference w v i j k)
    (k : ℕ) (hk : L ≤ k) : absent w i j k < absent v i j k :=
  sub_pos.mp (positive_from_four _ L (diff_right w v i j) base k hk)

private lemma mid_right_box (w v : Candidate) (i J K : ℕ)
    (base : ∀ j k, J ≤ j → j < J + 4 → K ≤ k → k < K + 4 → 0 < difference w v i j k)
    (j k : ℕ) (hj : J ≤ j) (hk : K ≤ k) : absent w i j k < absent v i j k := by
  apply right_box w v i j K _ k hk
  intro k hk hk'
  exact positive_from_four _ J (diff_mid w v i k) (fun j hj hj' ↦ base j k hj hj' hk hk') j hj

private lemma full_box (w v : Candidate) (I J K : ℕ)
    (base : ∀ i j k, I ≤ i → i < I + 4 → J ≤ j → j < J + 4 →
      K ≤ k → k < K + 4 → 0 < difference w v i j k)
    (i j k : ℕ) (hi : I ≤ i) (hj : J ≤ j) (hk : K ≤ k) : absent w i j k < absent v i j k := by
  apply sub_pos.mp (positive_from_four (fun i ↦ difference w v i j k) I (diff_left w v j k) _ i hi)
  intro i hi hi'
  exact sub_pos.mpr (mid_right_box w v i J K (fun j k hj hj' hk hk' ↦
    base i j k hi hi' hj hj' hk hk') j k hj hk)

local macro "check_counts" : tactic =>
  `(tactic| norm_num [difference, absent, cost, count, shorten, total, path, appendPath, extend])

private lemma center_one (j k : ℕ) (hj : 1 ≤ j) (hk : 2 ≤ k) :
    absent center 1 j k < absent third 1 j k := by
  apply mid_right_box center third 1 1 2 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma center_two_other (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    absent center 2 j k < absent third 2 j k := by
  apply mid_right_box center third 2 2 2 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma center_two_self (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    absent center 2 j k < absent first 2 j k := by
  apply mid_right_box center first 2 2 2 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma center_five (i j k : ℕ) (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k) :
    absent center i j k < absent third i j k := by
  apply full_box center third 5 5 5 _ i j k hi hj hk
  intro i j k hi hi' hj hj' hk hk'
  interval_cases i <;> interval_cases j <;> interval_cases k <;> check_counts

private lemma third_over_three (j k : ℕ) (hj : 3 ≤ j) (hk : 4 ≤ k) :
    absent third 3 j k < absent first 3 j k := by
  apply mid_right_box third first 3 3 4 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma third_over_center_three (j k : ℕ) (hj : 3 ≤ j) (hk : 4 ≤ k) :
    absent third 3 j k < absent center 3 j k := by
  apply mid_right_box third center 3 3 4 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma four_over_six (j k : ℕ) (hj : 4 ≤ j) (hk : 6 ≤ k) :
    absent first 4 j k < absent third 4 j k := by
  apply mid_right_box first third 4 4 6 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma four_over_center_six (j k : ℕ) (hj : 6 ≤ j) (hk : 7 ≤ k) :
    absent first 4 j k < absent center 4 j k := by
  apply mid_right_box first center 4 6 7 _ j k hj hk
  intro j k hj hj' hk hk'
  interval_cases j <;> interval_cases k <;> check_counts

private lemma four_over_center_four (k : ℕ) (hk : 6 ≤ k) :
    absent first 4 4 k < absent center 4 4 k := by
  apply right_box first center 4 4 6 _ k hk
  intro k hk hk'
  interval_cases k <;> check_counts

private lemma five_over_center (k : ℕ) (hk : 5 ≤ k) :
    absent second 4 5 k < absent center 4 5 k := by
  apply right_box second center 4 5 5 _ k hk
  intro k hk hk'
  interval_cases k <;> check_counts

private lemma five_over_four (k : ℕ) (hk : 5 ≤ k) :
    absent second 4 5 k < absent first 4 5 k := by
  apply right_box second first 4 5 5 _ k hk
  intro k hk hk'
  interval_cases k <;> check_counts

private lemma five_over_six (k : ℕ) (hk : 6 ≤ k) :
    absent second 4 5 k < absent third 4 5 k := by
  apply right_box second third 4 5 6 _ k hk
  intro k hk hk'
  interval_cases k <;> check_counts

private lemma swap_last (i j k : ℕ) :
    absent third i j k = absent second i k j := by
  simp only [absent, cost, count]
  ring

private lemma swap_last_first (i j k : ℕ) :
    absent first i j k = absent first i k j := by
  simp only [absent, cost, count]
  ring

private lemma swap_last_center (i j k : ℕ) :
    absent center i j k = absent center i k j := by
  simp only [absent, cost]
  ring

private lemma rotate_first (i j k : ℕ) :
    absent first i j k = absent third j k i := by
  simp only [absent, cost, count]
  ring

private lemma rotate_center (i j k : ℕ) :
    absent center i j k = absent center j k i := by
  simp only [absent, cost]
  ring

private lemma same_first_second (i k : ℕ) : absent first i i k = absent second i i k := by
  simp only [absent, cost, count]
  ring

private lemma path_components (n : ℕ) : 0 < (path n).a ∧ 0 ≤ (path n).b ∧ 0 ≤ (path n).c := by
  induction n with
  | zero => norm_num [path, appendPath]
  | succ n ih =>
    change 0 < (path n).a + (path n).b ∧
      0 ≤ (path n).b + (path n).c ∧ 0 ≤ (path n).a
    exact ⟨add_pos_of_pos_of_nonneg ih.1 ih.2.1, add_nonneg ih.2.1 ih.2.2, ih.1.le⟩

def denominator (s : State) : ℚ := 5 * s.a + 2 * s.c

def numerator (s : State) : ℚ := 2 * s.b - s.a

/-- The score of an arm of length n in the comparison with another arm opposite a length-three arm. -/
def score (n : ℕ) : ℚ := numerator (path (n - 2)) / denominator (path (n - 2))

private lemma denominator_pos (n : ℕ) : 0 < denominator (path n) := by
  unfold denominator
  linarith [(path_components n).1, (path_components n).2.2]

private lemma score_identity (s t : State) :
    2 * (count (path 3) s (extend (extend t)) - count (path 3) (extend (extend s)) t) =
      denominator s * numerator t - numerator s * denominator t := by
  norm_num [path, appendPath, count, total, denominator, numerator, extend]
  ring

theorem absent_difference_three (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    2 * (absent second 3 j k - absent third 3 j k) =
      denominator (path (j - 2)) * numerator (path (k - 2)) -
      numerator (path (j - 2)) * denominator (path (k - 2)) := by
  rw [second_absent _ _ _ hj, third_absent _ _ _ hk]
  have hje : j - 2 + 2 = j := by omega
  have hke : k - 2 + 2 = k := by omega
  have h := score_identity (path (j - 2)) (path (k - 2))
  change 2 * (count (path 3) (path (j - 2)) (path (k - 2 + 2)) -
    count (path 3) (path (j - 2 + 2)) (path (k - 2))) = _ at h
  simpa only [hje, hke] using h

theorem score_order (j k : ℕ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    absent second 3 j k ≤ absent third 3 j k ↔ score k ≤ score j := by
  have h := absent_difference_three j k hj hk
  have hp := denominator_pos (j - 2)
  have hq := denominator_pos (k - 2)
  unfold score
  rw [div_le_div_iff₀ hq hp]
  constructor <;> intro horder <;> linarith

def valid (i j k : ℕ) : Candidate → Prop
  | center => True
  | first => 2 ≤ i
  | second => 2 ≤ j
  | third => 2 ≤ k

/-- A vertex is represented by the centre, or by a leaf-neighbour distinct from it. -/
def optimal (i j k : ℕ) (v : Candidate) : Prop :=
  valid i j k v ∧ ∀ w, valid i j k w → absent v i j k ≤ absent w i j k

private lemma optimal_iff (i j k : ℕ) (v : Candidate) :
    optimal i j k v ↔ valid i j k v ∧
      absent v i j k ≤ absent center i j k ∧
      (2 ≤ i → absent v i j k ≤ absent first i j k) ∧
      (2 ≤ j → absent v i j k ≤ absent second i j k) ∧
      (2 ≤ k → absent v i j k ≤ absent third i j k) := by
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, h center trivial, h first, h second, h third⟩
  · rintro ⟨hv, h0, h1, h2, h3⟩
    refine ⟨hv, fun w ↦ ?_⟩
    cases w
    · exact fun _ ↦ h0
    · exact h1
    · exact h2
    · exact h3

private lemma unique_optimum {i j k : ℕ} {w v : Candidate} (hw : valid i j k w)
    (h : ∀ u, valid i j k u → u ≠ w → absent w i j k < absent u i j k) :
    optimal i j k v ↔ v = w := by
  constructor
  · rintro ⟨hv, hv'⟩
    by_contra hne
    exact (h v hv hne).not_ge (hv' w hw)
  · intro he
    subst v
    refine ⟨hw, fun u hu ↦ ?_⟩
    by_cases heq : u = w
    · rw [heq]
    · exact (h u hu heq).le

theorem center_if_shortest_le_two (i j k : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hjk : j ≤ k) (h : i ≤ 2) (v : Candidate) : optimal i j k v ↔ v = center := by
  apply unique_optimum (w := center) trivial
  intro u hu hne
  have ht : i = 1 ∨ i = 2 := by omega
  rcases ht with rfl | rfl
  · cases u with
    | center => contradiction
    | first => simp [valid] at hu
    | second =>
      rw [← swap_last 1 k j, swap_last_center 1 j k]
      exact center_one k j (by omega) hu
    | third => exact center_one j k hij hu
  · cases u with
    | center => contradiction
    | first => exact center_two_self j k (by omega) (by omega)
    | second =>
      rw [← swap_last 2 k j, swap_last_center 2 j k]
      exact center_two_other k j (by omega) hu
    | third => exact center_two_other j k (by omega) hu

theorem center_if_shortest_ge_five (i j k : ℕ) (hi : 5 ≤ i) (hij : i ≤ j)
    (hjk : j ≤ k) (v : Candidate) : optimal i j k v ↔ v = center := by
  apply unique_optimum (w := center) trivial
  intro u _ hne
  cases u with
  | center => contradiction
  | first =>
    rw [rotate_first, rotate_center]
    exact center_five j k i (by omega) (by omega) hi
  | second =>
    rw [← swap_last i k j, swap_last_center i j k]
    exact center_five i k j hi (by omega) (by omega)
  | third => exact center_five i j k hi (by omega) (by omega)

theorem three_three_long (k : ℕ) (hk : 4 ≤ k) (v : Candidate) :
    optimal 3 3 k v ↔ v = third := by
  apply unique_optimum (by simpa only [valid] using (show 2 ≤ k by omega))
  intro u _ hne
  cases u with
  | center => exact third_over_center_three 3 k le_rfl hk
  | first => exact third_over_three 3 k le_rfl hk
  | second => rw [← same_first_second]; exact third_over_three 3 k le_rfl hk
  | third => contradiction

theorem three_two_long (j k : ℕ) (hj : 4 ≤ j) (hk : 4 ≤ k) (v : Candidate) :
    optimal 3 j k v ↔ (v = second ∧ score k ≤ score j) ∨ (v = third ∧ score j ≤ score k) := by
  have h20 := third_over_center_three k j (by omega) hj
  have h21 := third_over_three k j (by omega) hj
  rw [swap_last, ← swap_last_center 3 j k] at h20
  rw [swap_last, ← swap_last_first 3 j k] at h21
  have h30 := third_over_center_three j k (by omega) hk
  have h31 := third_over_three j k (by omega) hk
  have hsecond := score_order j k (by omega) (by omega)
  have hthird := score_order k j (by omega) (by omega)
  rw [← swap_last 3 j k, swap_last 3 k j] at hthird
  rw [optimal_iff]
  cases v with
  | center => simp [valid, h30.not_ge, show 2 ≤ k by omega]
  | first => simp [valid, h31.not_ge, show 2 ≤ k by omega]
  | second => simpa [valid, h20.le, h21.le, show 2 ≤ j by omega, show 2 ≤ k by omega] using hsecond
  | third => simpa [valid, h30.le, h31.le, show 2 ≤ j by omega, show 2 ≤ k by omega] using hthird

theorem four_four_long (k : ℕ) (hk : 6 ≤ k) (v : Candidate) :
    optimal 4 4 k v ↔ v = first ∨ v = second := by
  have h10 := four_over_center_four k hk
  have h13 := four_over_six 4 k le_rfl hk
  have heq := same_first_second 4 k
  rw [optimal_iff]
  cases v <;> simp [valid, ← heq, h10.le, h10.not_ge, h13.le, h13.not_ge, show 2 ≤ k by omega]

theorem four_five_long (k : ℕ) (hk : 6 ≤ k) (v : Candidate) :
    optimal 4 5 k v ↔ v = second := by
  apply unique_optimum (by simp [valid])
  intro u _ hne
  cases u with
  | center => exact five_over_center k (by omega)
  | first => exact five_over_four k (by omega)
  | second => contradiction
  | third => exact five_over_six k hk

theorem four_two_long (j k : ℕ) (hj : 6 ≤ j) (hk : 7 ≤ k) (v : Candidate) :
    optimal 4 j k v ↔ v = first := by
  apply unique_optimum (by simp [valid])
  intro u _ hne
  cases u with
  | center => exact four_over_center_six j k hj hk
  | first => contradiction
  | second =>
    rw [← swap_last 4 k j, swap_last_first 4 j k]
    exact four_over_six k j (by omega) hj
  | third => exact four_over_six j k (by omega) (by omega)

theorem three_three_three (v : Candidate) : optimal 3 3 3 v ↔ v ≠ center := by
  rw [optimal_iff]
  cases v <;> norm_num [valid, absent, cost, count, shorten, total, path, appendPath, extend]

theorem four_four_four (v : Candidate) : optimal 4 4 4 v ↔ v ≠ center := by
  rw [optimal_iff]
  cases v <;> norm_num [valid, absent, cost, count, shorten, total, path, appendPath, extend]

theorem four_four_five (v : Candidate) : optimal 4 4 5 v ↔ v = third := by
  rw [optimal_iff]
  cases v <;> norm_num [valid, absent, cost, count, shorten, total, path, appendPath, extend]

theorem four_five_five (v : Candidate) : optimal 4 5 5 v ↔ v = second ∨ v = third := by
  rw [optimal_iff]
  cases v <;> norm_num [valid, absent, cost, count, shorten, total, path, appendPath, extend]

theorem four_six_six (v : Candidate) : optimal 4 6 6 v ↔ v = center := by
  rw [optimal_iff]
  cases v <;> norm_num [valid, absent, cost, count, shorten, total, path, appendPath, extend]

/-- The classification table, with arm lengths in nondecreasing order. -/
def classified (i j k : ℕ) (v : Candidate) : Prop :=
  if i ≤ 2 ∨ 5 ≤ i then v = center
  else if i = 3 then
    if j = 3 then
      if k = 3 then v ≠ center else v = third
    else (v = second ∧ score k ≤ score j) ∨ (v = third ∧ score j ≤ score k)
  else if j = 4 then
    if k = 4 then v ≠ center else if k = 5 then v = third else v = first ∨ v = second
  else if j = 5 then
    if k = 5 then v = second ∨ v = third else v = second
  else if k = 6 then v = center else v = first

theorem classification (i j k : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (v : Candidate) :
    optimal i j k v ↔ classified i j k v := by
  unfold classified
  split
  · rename_i h
    rcases h with h | h
    · exact center_if_shortest_le_two i j k hi hij hjk h v
    · exact center_if_shortest_ge_five i j k h hij hjk v
  rename_i hm
  split
  · rename_i h
    subst i
    split
    · rename_i h
      subst j
      split
      · rename_i h
        subst k
        exact three_three_three v
      · exact three_three_long k (by omega) v
    · exact three_two_long j k (by omega) (by omega) v
  have h : i = 4 := by omega
  subst i
  split
  · rename_i h
    subst j
    split
    · rename_i h
      subst k
      exact four_four_four v
    split
    · rename_i h
      subst k
      exact four_four_five v
    · exact four_four_long k (by omega) v
  split
  · rename_i h
    subst j
    split
    · rename_i h
      subst k
      exact four_five_five v
    · exact four_five_long k (by omega) v
  split
  · rename_i h
    subst k
    have h : j = 6 := by omega
    subst j
    exact four_six_six v
  · exact four_two_long j k (by omega) (by omega) v

theorem two_long_tie (j k : ℕ) (hj : 4 ≤ j) (hk : 4 ≤ k) :
    (optimal 3 j k second ∧ optimal 3 j k third) ↔
      denominator (path (j - 2)) * numerator (path (k - 2)) =
      numerator (path (j - 2)) * denominator (path (k - 2)) := by
  rw [three_two_long j k hj hk second, three_two_long j k hj hk third]
  simp only [true_and, reduceCtorEq, false_and, or_false, false_or]
  rw [← score_order j k (by omega) (by omega), ← score_order k j (by omega) (by omega)]
  rw [← swap_last 3 j k, swap_last 3 k j]
  have h := absent_difference_three j k (by omega) (by omega)
  constructor <;> intro hp
  · rcases hp with ⟨h1, h2⟩
    linarith
  · constructor <;> linarith

end SpiderFrequency.ThreeArms
