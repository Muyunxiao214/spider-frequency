module

public import SpiderFrequency.TieAnalyticReduction
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieIntervalCertificate

open TieAnalyticReduction

private def scale : ℤ := 10^128
local notation "S" => (scale : ℝ)

private theorem scale_pos : 0 < scale := by decide
private theorem real_scale_pos : 0 < S := by exact_mod_cast scale_pos

private structure Interval where
  lo : ℤ
  hi : ℤ

private def Interval.contains (a : Interval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ)

private def Interval.int (n : ℤ) : Interval := ⟨n * scale, n * scale⟩
private def Interval.add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
private def Interval.neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
private def Interval.sub (a b : Interval) : Interval := a.add b.neg

private def down (x : ℤ) : ℤ := x / scale
private def up (x : ℤ) : ℤ := -(down (-x))

private def Interval.mul (a b : Interval) : Interval :=
  let ll := a.lo * b.lo
  let lh := a.lo * b.hi
  let hl := a.hi * b.lo
  let hh := a.hi * b.hi
  ⟨down (min (min ll lh) (min hl hh)), up (max (max ll lh) (max hl hh))⟩

private def Interval.inv (a : Interval) : Interval :=
  ⟨scale^2 / a.hi, -((-scale^2) / a.lo)⟩

private def Interval.sqrt (a : Interval) : Interval :=
  ⟨(a.lo * scale).toNat.sqrt, (a.hi * scale).toNat.sqrt + 1⟩

private theorem Interval.contains_int (n : ℤ) : (Interval.int n).contains (n : ℝ) := by
  simp [Interval.int, Interval.contains]

private theorem Interval.contains_add {a b : Interval} {x y : ℝ}
    (hx : a.contains x) (hy : b.contains y) : (a.add b).contains (x+y) := by
  simpa only [Interval.contains, Interval.add, Int.cast_add, add_mul] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

private theorem Interval.contains_neg {a : Interval} {x : ℝ}
    (hx : a.contains x) : a.neg.contains (-x) := by
  simpa only [Interval.contains, Interval.neg, Int.cast_neg, neg_mul] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private theorem Interval.contains_sub {a b : Interval} {x y : ℝ}
    (hx : a.contains x) (hy : b.contains y) : (a.sub b).contains (x-y) := by
  simpa only [Interval.sub, sub_eq_add_neg] using Interval.contains_add hx (Interval.contains_neg hy)

private theorem round_down {s : ℤ} (hs : 0 < s) (x : ℤ) :
    ((x / s : ℤ) : ℝ) * (s : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast (Int.ediv_mul_le x hs.ne')

private theorem round_up {s : ℤ} (hs : 0 < s) (x : ℤ) :
    (x : ℝ) ≤ ((-((-x) / s) : ℤ) : ℝ) * (s : ℝ) := by
  simpa only [Int.cast_neg, neg_mul, neg_neg] using neg_le_neg (round_down hs (-x))

private theorem mul_between {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (t : ℝ) :
    min (l*t) (h*t) ≤ x*t ∧ x*t ≤ max (l*t) (h*t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl ht),
      (mul_le_mul_of_nonneg_right hh ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh ht),
      (mul_le_mul_of_nonpos_right hl ht).trans (le_max_left _ _)⟩

private theorem Interval.contains_mul {a b : Interval} {x y : ℝ}
    (hx : a.contains x) (hy : b.contains y) : (a.mul b).contains (x*y) := by
  obtain ⟨hL, hU⟩ := mul_between hx.1 hx.2 (y*S)
  obtain ⟨hlL, hlU⟩ := mul_between hy.1 hy.2 (a.lo : ℝ)
  obtain ⟨hhL, hhU⟩ := mul_between hy.1 hy.2 (a.hi : ℝ)
  unfold Interval.contains Interval.mul
  dsimp only
  constructor
  · apply (le_of_mul_le_mul_right ?_ real_scale_pos)
    have h := (min_le_min hlL hhL).trans (by simpa only [mul_comm (y*S)] using hL)
    apply (round_down scale_pos _).trans
    push_cast
    rw [show x*y*S*S = x*S*(y*S) by ring]
    simpa only [mul_comm (b.lo : ℝ), mul_comm (b.hi : ℝ)] using h
  · apply (le_of_mul_le_mul_right ?_ real_scale_pos)
    have h := (by simpa only [mul_comm (y*S)] using hU : x*S*(y*S) ≤
        max (y*S*(a.lo : ℝ)) (y*S*(a.hi : ℝ))).trans (max_le_max hlU hhU)
    apply le_trans _ (round_up scale_pos _)
    push_cast
    rw [show x*y*S*S = x*S*(y*S) by ring]
    simpa only [mul_comm (b.lo : ℝ), mul_comm (b.hi : ℝ)] using h

private theorem Interval.contains_inv {a : Interval} {x : ℝ} (hx : a.contains x)
    (ha : 0 < a.lo) : a.inv.contains x⁻¹ := by
  have hL : (0 : ℝ) < a.lo := by exact_mod_cast ha
  have hxs : 0 < x*S := hL.trans_le hx.1
  have hU : (0 : ℝ) < a.hi := hxs.trans_le hx.2
  have hxpos : 0 < x := pos_of_mul_pos_left hxs real_scale_pos.le
  have he : x⁻¹*S = S^2 / (x*S) := by
    field_simp [hxpos.ne', real_scale_pos.ne']
  unfold Interval.contains Interval.inv
  dsimp only
  rw [he]
  constructor
  · have hr := round_down (by exact_mod_cast hU : 0 < a.hi) (scale^2)
    push_cast at hr
    exact ((le_div_iff₀ hU).2 hr).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hxs hx.2)
  · have hr := round_up ha (scale^2)
    push_cast at hr
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hL hx.1).trans
      ((div_le_iff₀ hL).2 (by simpa only [Int.cast_neg] using hr))

private theorem Interval.contains_sqrt {a : Interval} {x : ℝ} (hx : a.contains x)
    (ha : 0 ≤ a.lo) : a.sqrt.contains (Real.sqrt x) := by
  have hL : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
  have hxs : 0 ≤ x*S := hL.trans hx.1
  have hU : (0 : ℝ) ≤ a.hi := hxs.trans hx.2
  have hxpos : 0 ≤ x := nonneg_of_mul_nonneg_left hxs real_scale_pos
  have hH : 0 ≤ a.hi := by exact_mod_cast hU
  have hlo : ((a.lo * scale).toNat.sqrt : ℝ)^2 ≤ (a.lo : ℝ) * S := by
    have h : ((a.lo * scale).toNat.sqrt : ℝ)^2 ≤ ((a.lo * scale).toNat : ℝ) := by
      exact_mod_cast Nat.sqrt_le' (a.lo * scale).toNat
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (mul_nonneg ha scale_pos.le))
    rw [Int.cast_natCast, Int.cast_mul] at hc
    exact h.trans_eq hc
  have hhi : (a.hi : ℝ)*S < (((a.hi * scale).toNat.sqrt : ℝ)+1)^2 := by
    have h : ((a.hi * scale).toNat : ℝ) <
        (((a.hi * scale).toNat.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' (a.hi * scale).toNat
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (mul_nonneg hH scale_pos.le))
    rw [Int.cast_natCast, Int.cast_mul] at hc
    exact hc.symm.trans_lt h
  have he : (Real.sqrt x*S)^2 = x*S*S := by
    rw [mul_pow, Real.sq_sqrt hxpos]
    ring
  unfold Interval.contains Interval.sqrt
  push_cast
  constructor
  · apply le_of_sq_le_sq
    · rw [he]
      exact hlo.trans (mul_le_mul_of_nonneg_right hx.1 real_scale_pos.le)
    · exact mul_nonneg (Real.sqrt_nonneg _) real_scale_pos.le
  · apply le_of_sq_le_sq
    · rw [he]
      exact (mul_le_mul_of_nonneg_right hx.2 real_scale_pos.le).trans hhi.le
    · positivity

private structure Box where
  re : Interval
  im : Interval

private def Box.contains (a : Box) (z : ℂ) : Prop :=
  a.re.contains z.re ∧ a.im.contains z.im

private def Box.int (n : ℤ) : Box := ⟨Interval.int n, Interval.int 0⟩
private def Box.add (a b : Box) : Box := ⟨a.re.add b.re, a.im.add b.im⟩
private def Box.sub (a b : Box) : Box := ⟨a.re.sub b.re, a.im.sub b.im⟩
private def Box.mul (a b : Box) : Box :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
private def Box.conj (a : Box) : Box := ⟨a.re, a.im.neg⟩
private def Box.normSq (a : Box) : Interval := (a.re.mul a.re).add (a.im.mul a.im)
private def Box.inv (a : Box) : Box :=
  let reciprocal := a.normSq.inv
  ⟨a.re.mul reciprocal, (a.im.mul reciprocal).neg⟩
private def Box.div (a b : Box) : Box := a.mul b.inv

private theorem Box.contains_int (n : ℤ) : (Box.int n).contains (n : ℂ) := by
  simpa only [Box.contains, Box.int, Complex.intCast_re, Complex.intCast_im, Int.cast_zero]
    using And.intro (Interval.contains_int n) (Interval.contains_int 0)

private theorem Box.contains_one : (Box.int 1).contains (1 : ℂ) := by
  simpa using Box.contains_int 1

private theorem Box.contains_add {a b : Box} {z w : ℂ}
    (hz : a.contains z) (hw : b.contains w) : (a.add b).contains (z+w) :=
  ⟨Interval.contains_add hz.1 hw.1, Interval.contains_add hz.2 hw.2⟩

private theorem Box.contains_sub {a b : Box} {z w : ℂ}
    (hz : a.contains z) (hw : b.contains w) : (a.sub b).contains (z-w) :=
  ⟨Interval.contains_sub hz.1 hw.1, Interval.contains_sub hz.2 hw.2⟩

private theorem Box.contains_mul {a b : Box} {z w : ℂ}
    (hz : a.contains z) (hw : b.contains w) : (a.mul b).contains (z*w) := by
  unfold Box.contains
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨Interval.contains_sub (Interval.contains_mul hz.1 hw.1) (Interval.contains_mul hz.2 hw.2),
    Interval.contains_add (Interval.contains_mul hz.1 hw.2) (Interval.contains_mul hz.2 hw.1)⟩

private theorem Box.contains_conj {a : Box} {z : ℂ} (hz : a.contains z) :
    a.conj.contains (star z) :=
  ⟨hz.1, Interval.contains_neg hz.2⟩

private theorem Box.contains_normSq {a : Box} {z : ℂ} (hz : a.contains z) :
    a.normSq.contains (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact Interval.contains_add (Interval.contains_mul hz.1 hz.1) (Interval.contains_mul hz.2 hz.2)

private theorem Box.contains_inv {a : Box} {z : ℂ} (hz : a.contains z)
    (h : 0 < a.normSq.lo) : a.inv.contains z⁻¹ := by
  have hinv := Interval.contains_inv (Box.contains_normSq hz) h
  constructor
  · simpa only [Box.inv, Complex.inv_re, div_eq_mul_inv] using Interval.contains_mul hz.1 hinv
  · simpa only [Box.inv, Complex.inv_im, div_eq_mul_inv, neg_mul] using
      Interval.contains_neg (Interval.contains_mul hz.2 hinv)

private theorem Box.contains_div {a b : Box} {z w : ℂ} (hz : a.contains z) (hw : b.contains w)
    (h : 0 < b.normSq.lo) : (a.div b).contains (z/w) := by
  simpa only [Box.div, div_eq_mul_inv] using Box.contains_mul hz (Box.contains_inv hw h)

/-- Binary exponentiation with a proved bit-length budget. -/
private def Box.powBits (a : Box) : ℕ → ℕ → Box
  | 0, _ => Box.int 1
  | bits+1, k =>
    let half := (a.mul a).powBits bits (k/2)
    if k%2 = 0 then half else half.mul a

private theorem Box.contains_powBits {a : Box} {z : ℂ} (hz : a.contains z)
    (bits k : ℕ) (hk : k < 2^bits) : (a.powBits bits k).contains (z^k) := by
  induction bits generalizing k a z with
  | zero =>
    have he : k = 0 := by simpa using hk
    simpa [he, Box.powBits] using Box.contains_one
  | succ bits ih =>
    have hhalf : k/2 < 2^bits := by rw [pow_succ] at hk; omega
    have h := ih (Box.contains_mul hz hz) (k/2) hhalf
    rw [← pow_two, ← pow_mul] at h
    rw [Box.powBits]
    split
    · rename_i hEven
      simpa only [show 2*(k/2) = k by omega] using h
    · rename_i hOdd
      rw [show z^k = z^(2*(k/2))*z by rw [← pow_succ]; congr 1; omega]
      exact Box.contains_mul h hz

private def Box.certificatePow (a : Box) : Box := a.powBits 160 certificateExponent

private theorem Box.contains_certificatePow {a : Box} {z : ℂ} (hz : a.contains z) :
    a.certificatePow.contains (z^certificateExponent) :=
  Box.contains_powBits hz 160 certificateExponent (by decide +kernel)

/-- The real root lies between two consecutive grid points. The signs displayed
by these grid points are rechecked in the kernel. -/
private def alphaInterval : Interval :=
  ⟨175487766624669276004950889635852869189460661777279314398928397064608065512808109073822709284225030364837736791281342293829759711,
   175487766624669276004950889635852869189460661777279314398928397064608065512808109073822709284225030364837736791281342293829759712⟩

def rootPoly (x : ℝ) : ℝ := x*(x-1)^2-1

private theorem rootPoly_mono : StrictMonoOn rootPoly (Set.Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  unfold rootPoly
  have hsq : (x-1)^2 ≤ (y-1)^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  exact sub_lt_sub_right (calc
    x*(x-1)^2 ≤ x*(y-1)^2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    _ < y*(y-1)^2 := mul_lt_mul_of_pos_right hxy (pow_pos (by linarith : 0 < y-1) 2)) _

theorem exists_root : ∃ a : ℝ, 7/4 < a ∧ a < 9/5 ∧ rootPoly a = 0 := by
  have hcont : Continuous rootPoly := by unfold rootPoly; fun_prop
  have hL : rootPoly (7/4) < 0 := by norm_num [rootPoly]
  have hU : 0 < rootPoly (9/5) := by norm_num [rootPoly]
  obtain ⟨a, ha, hr⟩ := intermediate_value_Icc (show (7/4 : ℝ) ≤ 9/5 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (rootPoly (7/4)) (rootPoly (9/5)) from ⟨hL.le,hU.le⟩)
  exact ⟨a, lt_of_le_of_ne ha.1 (fun h => hL.ne (h.symm ▸ hr)),
    lt_of_le_of_ne ha.2 (fun h => hU.ne' (h ▸ hr)), hr⟩

private theorem alphaInterval_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    alphaInterval.contains a := by
  let l : ℝ := (alphaInterval.lo : ℝ)/S
  let h : ℝ := (alphaInterval.hi : ℝ)/S
  have hl : 1 ≤ l := by norm_num [l, alphaInterval, scale]
  have hh : 1 ≤ h := by norm_num [h, alphaInterval, scale]
  have hPL : rootPoly l < 0 := by norm_num [rootPoly, l, alphaInterval, scale]
  have hPH : 0 < rootPoly h := by norm_num [rootPoly, h, alphaInterval, scale]
  have ha' : a ∈ Set.Ici (1 : ℝ) := by change 1 ≤ a; linarith
  exact ⟨(div_le_iff₀ real_scale_pos).1 (le_of_not_gt fun hlt =>
    hPL.not_ge (hr ▸ (rootPoly_mono ha' hl hlt).le)),
    (le_div_iff₀ real_scale_pos).1 (le_of_not_gt fun hlt =>
      hPH.not_ge (hr ▸ (rootPoly_mono hh ha' hlt).le))⟩

noncomputable def betaRe (a : ℝ) : ℝ := (2-a)/2
noncomputable def beta (a : ℝ) : ℂ := ⟨betaRe a, Real.sqrt (a⁻¹-(betaRe a)^2)⟩
def kappa (z : ℂ) : ℂ := -7+6*z-z*z
noncomputable def rotation (a : ℝ) : ℂ := beta a / star (beta a)
noncomputable def offset (a : ℝ) : ℂ := kappa (star (beta a)) / kappa (beta a)
noncomputable def ratio (a : ℝ) : ℂ := beta a / (a : ℂ)
noncomputable def gapOffset (a : ℝ) (d : ℕ) : ℂ :=
  let h := 1-(ratio a)^d
  offset a * (h / star h)

private def alphaBox : Box := ⟨alphaInterval, Interval.int 0⟩
private def betaReInterval : Interval := ((Interval.int 2).sub alphaInterval).mul (Interval.int 2).inv
private def betaImSqInterval : Interval := alphaInterval.inv.sub (betaReInterval.mul betaReInterval)
private def betaBox : Box := ⟨betaReInterval, betaImSqInterval.sqrt⟩

private theorem alphaBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    alphaBox.contains (a : ℂ) := by
  exact ⟨alphaInterval_contains ha hr, by simpa only [alphaBox, Complex.ofReal_im, Int.cast_zero] using Interval.contains_int 0⟩

private theorem betaBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    betaBox.contains (beta a) := by
  have h := alphaInterval_contains ha hr
  have hc : (Interval.int 2).contains (2 : ℝ) := by simpa using Interval.contains_int 2
  have hex : betaReInterval.contains (betaRe a) := by
    simpa only [betaReInterval, betaRe, div_eq_mul_inv] using Interval.contains_mul (Interval.contains_sub hc h)
      (Interval.contains_inv hc (by decide +kernel))
  refine ⟨hex, Interval.contains_sqrt ?_ (by decide +kernel)⟩
  simpa only [betaImSqInterval, pow_two] using Interval.contains_sub
    (Interval.contains_inv h (by decide +kernel)) (Interval.contains_mul hex hex)

private def kappaBox (z : Box) : Box := ((Box.int (-7)).add ((Box.int 6).mul z)).sub (z.mul z)
private def rotationBox : Box := betaBox.div betaBox.conj
private def offsetBox : Box := (kappaBox betaBox.conj).div (kappaBox betaBox)
private def ratioBox : Box := betaBox.div alphaBox

private theorem kappaBox_contains {b : Box} {z : ℂ} (hz : b.contains z) :
    (kappaBox b).contains (kappa z) := by
  simpa only [kappaBox, kappa, Int.cast_neg, Int.cast_ofNat] using Box.contains_sub
    (Box.contains_add (Box.contains_int (-7)) (Box.contains_mul (Box.contains_int 6) hz))
    (Box.contains_mul hz hz)

private theorem rotationBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    rotationBox.contains (rotation a) := by
  have hb := betaBox_contains ha hr
  exact Box.contains_div hb (Box.contains_conj hb) (by decide +kernel)

private theorem offsetBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    offsetBox.contains (offset a) := by
  have hb := betaBox_contains ha hr
  exact Box.contains_div (kappaBox_contains (Box.contains_conj hb)) (kappaBox_contains hb)
    (by decide +kernel)

private theorem ratioBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    ratioBox.contains (ratio a) :=
  Box.contains_div (betaBox_contains ha hr) (alphaBox_contains ha hr) (by decide +kernel)

private def Box.powerDifference (a : Box) : Interval := (a.certificatePow.sub (Box.int 1)).normSq

private theorem Box.powerDifference_contains {b : Box} {z : ℂ} (hz : b.contains z) :
    b.powerDifference.contains (‖z^certificateExponent-1‖^2) := by
  rw [Complex.sq_norm]
  exact Box.contains_normSq (Box.contains_sub (Box.contains_certificatePow hz) Box.contains_one)

private theorem Interval.norm_lt {loHi : Interval} {z : ℂ} {k : ℤ}
    (hz : loHi.contains (‖z‖^2)) (hk : 0 < k) (h : loHi.hi * k^2 < scale) :
    ‖z‖ < (1 : ℝ)/k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (loHi.hi : ℝ) * (k : ℝ)^2 < S := by exact_mod_cast h
  have hh := (mul_le_mul_of_nonneg_right hz.2 (sq_nonneg (k : ℝ))).trans_lt he
  have hsquare : (‖z‖*(k : ℝ))^2 < 1 := by
    apply lt_of_mul_lt_mul_right ?_ real_scale_pos.le
    rw [mul_pow]
    convert hh using 1 <;> ring
  exact (lt_div_iff₀ hkR).2 (by nlinarith [sq_nonneg (‖z‖*(k : ℝ)-1)])

private theorem Interval.lt_norm {loHi : Interval} {z : ℂ} {k : ℤ}
    (hz : loHi.contains (‖z‖^2)) (hk : 0 < k) (h : scale < loHi.lo * k^2) :
    (1 : ℝ)/k < ‖z‖ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he : S < (loHi.lo : ℝ) * (k : ℝ)^2 := by exact_mod_cast h
  have hh := he.trans_le (mul_le_mul_of_nonneg_right hz.1 (sq_nonneg (k : ℝ)))
  have hsquare : (1 : ℝ) < (‖z‖*(k : ℝ))^2 := by
    apply lt_of_mul_lt_mul_right ?_ real_scale_pos.le
    rw [mul_pow]
    convert hh using 1 <;> ring
  refine (div_lt_iff₀ hkR).2 ?_
  have hnonneg : 0 ≤ ‖z‖*(k : ℝ) := mul_nonneg (norm_nonneg _) hkR.le
  by_contra! hle
  have hsq := mul_le_mul hle hle hnonneg zero_le_one
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rotationCheck : rotationBox.powerDifference.hi * (10^48)^2 < scale := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem offsetCheck : scale < offsetBox.powerDifference.lo * 1^2 := by
  decide +kernel

theorem rotation_power_close {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    ‖(rotation a)^certificateExponent-1‖ < (1 : ℝ)/10^48 := by
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    Interval.norm_lt (Box.powerDifference_contains (rotationBox_contains ha hr))
      (by decide +kernel) rotationCheck

theorem offset_power_separated {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0) :
    1 < ‖(offset a)^certificateExponent-1‖ := by
  simpa only [Int.cast_one, div_one] using
    Interval.lt_norm (Box.powerDifference_contains (offsetBox_contains ha hr))
      (by decide +kernel) offsetCheck

theorem beta_im_sq {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    (beta a).im^2 = a⁻¹-(betaRe a)^2 := by
  have hp : 0 < a := by linarith
  have hr : 0 < betaRe a ∧ betaRe a < 1/4 := by unfold betaRe; constructor <;> linarith
  have hi : (1 : ℝ)/2 < a⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hp).2 (by linarith)
  have hs := pow_le_pow_left₀ hr.1.le hr.2.le 2
  exact Real.sq_sqrt (by linarith)

theorem beta_norm_sq {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    ‖beta a‖^2 = a⁻¹ := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two, beta_im_sq ha hu]
  change (betaRe a)^2 + (a⁻¹-(betaRe a)^2) = a⁻¹
  ring

theorem beta_ne_zero {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) : beta a ≠ 0 := by
  intro h
  have hnorm := beta_norm_sq ha hu
  rw [h, norm_zero, zero_pow (by decide)] at hnorm
  have hp : 0 < a := by linarith
  exact (inv_pos.mpr hp).ne' hnorm.symm

theorem kappa_beta_norm_gt_one {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    1 < ‖kappa (beta a)‖ := by
  have hp : 0 < a := by linarith
  have hi : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr : betaRe a ≤ 1/4 := by unfold betaRe; linarith
  have hreal : (kappa (beta a)).re < -1 := by
    unfold kappa
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
      Complex.mul_re, Complex.im_ofNat, zero_mul, sub_zero]
    change -7 + 6*betaRe a-(betaRe a*betaRe a-(beta a).im*(beta a).im) < -1
    nlinarith only [beta_im_sq ha hu, hi, hr, sq_nonneg (betaRe a)]
  exact (show (1 : ℝ) < |(kappa (beta a)).re| by
    rw [abs_of_neg (by linarith : (kappa (beta a)).re < 0)]
    linarith).trans_le (Complex.abs_re_le_norm _)

theorem kappa_star (z : ℂ) : kappa (star z) = star (kappa z) := by
  simp [kappa, star_sub, star_add, star_mul, mul_comm]

private theorem unit_of_star {z : ℂ} (hz : z ≠ 0) :
    ‖z / star z‖ = 1 ∧ ‖star z / z‖ = 1 := by
  have hnorm : ‖star z‖ = ‖z‖ := Complex.norm_conj _
  simp only [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hz), and_self]

theorem rotation_norm {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    ‖rotation a‖ = 1 :=
  (unit_of_star (beta_ne_zero ha hu)).1

theorem offset_norm {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    ‖offset a‖ = 1 := by
  unfold offset
  rw [kappa_star]
  apply (unit_of_star ?_).2
  exact norm_ne_zero_iff.mp (by linarith [kappa_beta_norm_gt_one ha hu])

theorem ratio_norm_lt {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) : ‖ratio a‖ < 4/7 := by
  have hp : 0 < a := by linarith
  have hi : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hb : ‖beta a‖ < 1 := by nlinarith [beta_norm_sq ha hu, norm_nonneg (beta a)]
  unfold ratio
  rw [norm_div, Complex.norm_of_nonneg hp.le]
  apply (div_lt_iff₀ hp).2
  linarith

theorem gap_base_ne_zero {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    {d : ℕ} (hd : 0 < d) : 1-(ratio a)^d ≠ 0 := by
  have hc : ‖(ratio a)^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by linarith [ratio_norm_lt ha hu]) hd.ne'
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hc
  exact (lt_irrefl 1) hc

theorem gap_offset_norm {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (d : ℕ) (hd : 0 < d) : ‖gapOffset a d‖ = 1 := by
  unfold gapOffset
  dsimp only
  rw [norm_mul, offset_norm ha hu, (unit_of_star (gap_base_ne_zero ha hu hd)).1, one_mul]


theorem ratio_norm_lt_strong {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) : ‖ratio a‖ < 7/16 := by
  have hp : 0 < a := by linarith
  have hi : a⁻¹ < 4/7 := by
    rw [← one_div]
    exact (div_lt_iff₀ hp).2 (by linarith)
  have hb : ‖beta a‖ < 49/64 := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 49/64) h 2
    linarith only [beta_norm_sq ha hu, hi, hsq]
  unfold ratio
  rw [norm_div, Complex.norm_of_nonneg hp.le]
  apply (div_lt_iff₀ hp).2
  linarith

private theorem gap_distance {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) {d : ℕ} (hd : 0 < d) :
    ‖gapOffset a d-offset a‖ ≤ 4*(7/16 : ℝ)^d := by
  let v := (ratio a)^d
  let w : ℂ := star (1-v)
  have hV : ‖v‖ ≤ (7/16 : ℝ)^d := by
    rw [show ‖v‖ = ‖ratio a‖^d by simp [v, norm_pow]]
    exact pow_le_pow_left₀ (norm_nonneg _) (ratio_norm_lt_strong ha hu).le _
  have hHalf : ‖v‖ ≤ 1/2 := hV.trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ d by omega)).trans (by norm_num))
  have hW : (1 : ℝ)/2 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at h
    unfold w
    rw [show ‖star (1-v)‖ = ‖1-v‖ from Complex.norm_conj _]
    linarith
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he : gapOffset a d - offset a = offset a * ((star v-v)/w) := by
    change offset a * ((1-v)/w)-offset a = _
    field_simp [hw]
    have hw' : w = 1-star v := by simp [w, star_sub]
    rw [hw']
    ring
  have hnum : ‖star v-v‖ ≤ 2*‖v‖ := by
    have h := norm_sub_le (star v) v
    rw [show ‖star v‖ = ‖v‖ from Complex.norm_conj _] at h
    linarith
  rw [he, norm_mul, offset_norm ha hu, one_mul, norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖w‖)).2
  exact hnum.trans ((mul_le_mul_of_nonneg_left hV (by norm_num)).trans (by
    have h := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*(7/16 : ℝ)^d by positivity)
    linarith))

private theorem gap_power_separated_large {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (hr : rootPoly a = 0) (d : ℕ) (hd : 137 ≤ d) :
    (1 : ℝ)/100 < ‖(gapOffset a d)^certificateExponent-1‖ := by
  have hne : 0 < d := by omega
  have h1 := norm_pow_sub_pow (gapOffset a d) (offset a) (gap_offset_norm ha hu d hne)
    (offset_norm ha hu) certificateExponent
  have h2 := mul_le_mul_of_nonneg_left (gap_distance ha hu hne)
    (show 0 ≤ (certificateExponent : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7/16) (by norm_num) hd)
    (show 0 ≤ (certificateExponent : ℝ)*4 by positivity)
  have h4 : (certificateExponent : ℝ)*4*(7/16 : ℝ)^137 < 1/2 := by
    norm_num [certificateExponent]
  have he : ‖(offset a)^certificateExponent-1‖ - ‖(gapOffset a d)^certificateExponent-1‖ ≤
      ‖(gapOffset a d)^certificateExponent-(offset a)^certificateExponent‖ := by
    have h := norm_sub_norm_le ((offset a)^certificateExponent-1) ((gapOffset a d)^certificateExponent-1)
    rwa [show (offset a)^certificateExponent-1-((gapOffset a d)^certificateExponent-1) =
      -((gapOffset a d)^certificateExponent-(offset a)^certificateExponent) by ring, norm_neg] at h
  linarith [offset_power_separated ha hr]

private def ratioPowerBox (d : ℕ) : Box := ratioBox.powBits 8 d

private theorem ratioPowerBox_contains {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0)
    (d : ℕ) (hd : d < 137) : (ratioPowerBox d).contains ((ratio a)^d) :=
  Box.contains_powBits (ratioBox_contains ha hr) 8 d (by omega)

private def gapBaseBox (d : ℕ) : Box := (Box.int 1).sub (ratioPowerBox d)
private def gapOffsetBox (d : ℕ) : Box :=
  let h := gapBaseBox d
  offsetBox.mul (h.div h.conj)

private def checksGap (d : ℕ) : Bool :=
  decide (0 < (gapBaseBox d).conj.normSq.lo) &&
  decide (scale < (gapOffsetBox d).powerDifference.lo * 100^2)

private def gapBlock (j : ℕ) : Bool := (List.range' (1+8*j) 8).all checksGap

section GapChecks
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem gapBlock0 : gapBlock 0 = true := by decide +kernel
private theorem gapBlock1 : gapBlock 1 = true := by decide +kernel
private theorem gapBlock2 : gapBlock 2 = true := by decide +kernel
private theorem gapBlock3 : gapBlock 3 = true := by decide +kernel
private theorem gapBlock4 : gapBlock 4 = true := by decide +kernel
private theorem gapBlock5 : gapBlock 5 = true := by decide +kernel
private theorem gapBlock6 : gapBlock 6 = true := by decide +kernel
private theorem gapBlock7 : gapBlock 7 = true := by decide +kernel
private theorem gapBlock8 : gapBlock 8 = true := by decide +kernel
private theorem gapBlock9 : gapBlock 9 = true := by decide +kernel
private theorem gapBlock10 : gapBlock 10 = true := by decide +kernel
private theorem gapBlock11 : gapBlock 11 = true := by decide +kernel
private theorem gapBlock12 : gapBlock 12 = true := by decide +kernel
private theorem gapBlock13 : gapBlock 13 = true := by decide +kernel
private theorem gapBlock14 : gapBlock 14 = true := by decide +kernel
private theorem gapBlock15 : gapBlock 15 = true := by decide +kernel
private theorem gapBlock16 : gapBlock 16 = true := by decide +kernel

end GapChecks

private theorem smallGapBlocks (j : ℕ) (hj : j < 17) : gapBlock j = true := by
  interval_cases j
  · exact gapBlock0
  · exact gapBlock1
  · exact gapBlock2
  · exact gapBlock3
  · exact gapBlock4
  · exact gapBlock5
  · exact gapBlock6
  · exact gapBlock7
  · exact gapBlock8
  · exact gapBlock9
  · exact gapBlock10
  · exact gapBlock11
  · exact gapBlock12
  · exact gapBlock13
  · exact gapBlock14
  · exact gapBlock15
  · exact gapBlock16

private theorem gap_power_separated_small {a : ℝ} (ha : 7/4 < a) (hr : rootPoly a = 0)
    (d : ℕ) (hd : 0 < d) (hd' : d < 137) :
    (1 : ℝ)/100 < ‖(gapOffset a d)^certificateExponent-1‖ := by
  let j := (d-1)/8
  have hj : j < 17 := by dsimp [j]; omega
  have hm : d ∈ List.range' (1+8*j) 8 := by
    apply List.mem_range'_1.mpr
    dsimp [j]
    omega
  have hcheck := List.all_eq_true.mp (smallGapBlocks j hj) d hm
  obtain ⟨hden, hsep⟩ := Bool.and_eq_true_iff.mp hcheck
  have hbase := Box.contains_sub Box.contains_one (ratioPowerBox_contains ha hr d hd')
  have hbox : (gapOffsetBox d).contains (gapOffset a d) :=
    Box.contains_mul (offsetBox_contains ha hr)
      (Box.contains_div hbase (Box.contains_conj hbase) (of_decide_eq_true hden))
  simpa only [Int.cast_ofNat] using
    Interval.lt_norm (Box.powerDifference_contains hbox)
      (by decide +kernel) (of_decide_eq_true hsep)

theorem gap_power_separated {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    (d : ℕ) (hd : 0 < d) :
    (1 : ℝ)/100 < ‖(gapOffset a d)^certificateExponent-1‖ := by
  by_cases h : d < 137
  · exact gap_power_separated_small ha hr d hd h
  · exact gap_power_separated_large ha hu hr d (by omega)

open TieResidues in
theorem no_distinct_tie_of_concrete_estimates
    (hestimates : ∀ (a : ℝ), 7/4 < a → a < 9/5 → rootPoly a = 0 →
      ∀ n m : ℕ, 2 ≤ n → n < m → delta n m = 0 →
        n < 10^45 ∧ ‖offset a * (rotation a)^n-1‖ ≤ 48*(4/7 : ℝ)^(m-n) ∧
          ‖gapOffset a (m-n) * (rotation a)^n-1‖ ≤ 120*(4/7 : ℝ)^m)
    (n m : ℕ) (hn : 2 ≤ n) (hm : n < m) : delta n m ≠ 0 := by
  obtain ⟨a, ha, hu, hr⟩ := exists_root
  exact no_distinct_tie_of_bounds (rotation a) (offset a) (gapOffset a)
    (rotation_norm ha hu) (offset_norm ha hu) (gap_offset_norm ha hu)
    (rotation_power_close ha hr) (lt_trans (by norm_num) (offset_power_separated ha hr))
    (fun d hd _ => gap_power_separated ha hu hr d hd) (hestimates a ha hu hr) n m hn hm

end SpiderFrequency.TieIntervalCertificate
