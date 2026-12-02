module

public import SpiderFrequency.ThreeArms
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieResidues

open Matrix

def integralPath : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n+1 => let (x,y,z) := integralPath n; (x+y,y+z,x)

def projection (s : ℤ × ℤ × ℤ) : ℤ × ℤ := (5*s.1+2*s.2.2, 2*s.2.1-s.1)

def det (v w : ℤ × ℤ) : ℤ := v.1*w.2-v.2*w.1

def delta (n m : ℕ) : ℤ := det (projection (integralPath n)) (projection (integralPath m))

theorem path_cast (n : ℕ) :
    path n = ⟨(integralPath n).1, (integralPath n).2.1, (integralPath n).2.2⟩ := by
  induction n with
  | zero => norm_num [path, appendPath, integralPath]
  | succ n ih =>
    change extend (path n) = _
    rw [ih]
    simp [extend, integralPath, Int.cast_add]

theorem delta_eq_zero_iff (n m : ℕ) : delta n m = 0 ↔
    ThreeArms.denominator (path n) * ThreeArms.numerator (path m) =
      ThreeArms.numerator (path n) * ThreeArms.denominator (path m) := by
  have h : (delta n m : ℚ) =
      ThreeArms.denominator (path n) * ThreeArms.numerator (path m) -
        ThreeArms.numerator (path n) * ThreeArms.denominator (path m) := by
    rw [path_cast n, path_cast m]
    push_cast [delta, det, projection, ThreeArms.denominator, ThreeArms.numerator]
    rfl
  constructor
  · intro hzero
    apply sub_eq_zero.mp
    rw [← h, hzero]
    rfl
  · intro he
    have hh := h.trans (sub_eq_zero.mpr he)
    exact_mod_cast hh

def transition (R : Type*) [Semiring R] : Matrix (Fin 3) (Fin 3) R := !![1,1,0; 0,1,1; 1,0,0]

def pathVector (n : ℕ) : Fin 3 → ℤ := ![(integralPath n).1, (integralPath n).2.1, (integralPath n).2.2]

theorem transition_vector (n : ℕ) : transition ℤ *ᵥ pathVector n = pathVector (n+1) := by
  funext i
  fin_cases i <;> simp [transition, pathVector, integralPath, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem transition_power_vector (n k : ℕ) : (transition ℤ)^k *ᵥ pathVector n = pathVector (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, transition_vector]
    rfl

private theorem transition_cube : (transition ℤ)^3 = 2*(transition ℤ)^2-transition ℤ+1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transition, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.of_apply, Matrix.ofNat_apply, Matrix.natCast_apply]

theorem transition_power (n : ℕ) :
    (transition ℤ)^n = ((integralPath n).1-(integralPath n).2.2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) +
      ((integralPath n).2.2-(integralPath n).2.1 : ℤ) • transition ℤ +
        (integralPath n).2.1 • (transition ℤ)^2 := by
  induction n with
  | zero => simp [integralPath]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, smul_mul_assoc, one_mul, ← pow_succ, integralPath]
    rw [show transition ℤ * transition ℤ = (transition ℤ)^2 from (pow_two _).symm, transition_cube, two_mul]
    module

private theorem mul_choose_lower (p k r e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 2 ≤ r) (hrk : r ≤ k) (he : p^e ∣ k) : p^(e+2) ∣ k.choose r * p^r := by
  have hr0 : r ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hc0 : k.choose r ≠ 0 := (Nat.choose_pos hrk).ne'
  have hchoose : r * k.choose r = k * (k-1).choose (r-1) := by
    cases k with
    | zero => omega
    | succ k =>
      cases r with
      | zero => omega
      | succ r => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq k r).symm
  have h1 : e ≤ r.factorization p + (k.choose r).factorization p := by
    have hD : p^e ∣ r * k.choose r := by rw [hchoose]; exact dvd_mul_of_dvd_left he _
    have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hr0 hc0)).1 hD
    simpa [Nat.factorization_mul hr0 hc0] using h
  have hl : ∀ s : ℕ, 2 ≤ s → s < p^(s-1) := by
    intro s hs
    obtain ⟨t,rfl⟩ : ∃ t, s = t+2 := ⟨s-2, by omega⟩
    induction t with
    | zero => norm_num; omega
    | succ t ih =>
      have hi : t+2 < p^(t+1) := by simpa using ih (by omega)
      have hpow : p^(t+1) * p = p^(t+1+1) := (pow_succ p _).symm
      have hpos : 0 < p^(t+1) := by positivity
      have hm : p^(t+1) * p ≥ p^(t+1) * 2 := Nat.mul_le_mul_left _ (by omega)
      rw [hpow] at hm
      have heq : t+1+2-1 = t+1+1 := by omega
      rw [heq]
      omega
  have h2 : r.factorization p + 2 ≤ r := by
    by_contra hn
    have hd := (hp.pow_dvd_iff_le_factorization hr0).2 (show r-1 ≤ r.factorization p by omega)
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) (hl r hr)
  apply (hp.pow_dvd_iff_le_factorization (mul_ne_zero hc0 (pow_ne_zero _ hp.ne_zero))).2
  rw [Nat.factorization_mul hc0 (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  simp
  omega

private theorem power_linear_term {R : Type*} [Ring R] (p k e : ℕ) (a : ℤ) (N : R)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) (he : p^e ∣ k) :
    ∃ E : R, ((a : R) + p*N)^k = (a : R)^k + (p : R)*N*(a : R)^(k-1)*k + (p^(e+2) : ℕ)*E := by
  let F : ℕ → R := fun r ↦ ((p : R)*N)^r*(a : R)^(k-r)*k.choose r
  have hcomm : Commute ((p : R)*N) (a : R) := (Int.cast_commute a _).symm
  have hpow : ((a : R) + p*N)^k = ∑ r ∈ Finset.range (k+1), F r := by
    rw [add_comm]; exact hcomm.add_pow _
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hs : (∑ r ∈ Finset.range (k+1), F r) = (∑ r ∈ Finset.range j, F (r+2)) + F 1 + F 0 := by
    conv_lhs => rw [hj, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail (r : ℕ) (hr : r ∈ Finset.range j) : ∃ E : R, F (r+2) = (p^(e+2) : ℕ)*E := by
    have hrk : r+2 ≤ k := by have := Finset.mem_range.1 hr; omega
    obtain ⟨q,hq⟩ := mul_choose_lower p k (r+2) e hp hp3 (by omega) hrk he
    refine ⟨(q : R)*N^(r+2)*(a : R)^(k-(r+2)), ?_⟩
    unfold F
    rw [(Nat.cast_commute p N).mul_pow, ← Nat.cast_pow]
    have hq' : (k.choose (r+2) : R) * ((p^(r+2) : ℕ) : R) =
        ((p^(e+2) : ℕ) : R) * (q : R) := by
      simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : R)) hq
    calc
      _ = ((p^(r+2) : ℕ) : R) * ((N^(r+2)*(a : R)^(k-(r+2))) * (k.choose (r+2) : R)) := by
        simp only [mul_assoc]
      _ = ((p^(r+2) : ℕ) : R) * ((k.choose (r+2) : R) * (N^(r+2)*(a : R)^(k-(r+2)))) := by
        rw [(Nat.cast_commute (k.choose (r+2)) (N^(r+2)*(a : R)^(k-(r+2)))).symm.eq]
      _ = ((k.choose (r+2) : R) * ((p^(r+2) : ℕ) : R)) * (N^(r+2)*(a : R)^(k-(r+2))) := by
        rw [← mul_assoc, (Nat.cast_commute (p^(r+2)) ((k.choose (r+2) : ℕ) : R)).eq]
      _ = _ := by simp only [hq', mul_assoc]
  choose E hE using htail
  let g : ℕ → R := fun r ↦ if hr : r ∈ Finset.range j then E r hr else 0
  refine ⟨∑ r ∈ Finset.range j, g r, ?_⟩
  rw [hpow, hs, Finset.mul_sum]
  have hsum : (∑ r ∈ Finset.range j, F (r+2)) = ∑ r ∈ Finset.range j, (p^(e+2) : ℕ)*g r := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [g, dite_eq_left hr]
    exact hE r hr
  rw [hsum]
  simp [F]
  abel

abbrev IMat := Matrix (Fin 3) (Fin 3) ℤ
abbrev IVec := Fin 3 → ℤ

def detVector (v w : IVec) : ℤ :=
  det (projection (v 0, v 1, v 2)) (projection (w 0, w 1, w 2))

theorem detVector_path (i j : ℕ) : detVector (pathVector i) (pathVector j) = delta i j := by
  simp [detVector, pathVector, delta]

@[simp] theorem detVector_same (v : IVec) : detVector v v = 0 := by simp [detVector, det, mul_comm]

@[simp] theorem detVector_add_left (u v w : IVec) : detVector (u+v) w = detVector u w + detVector v w := by
  simp [detVector, det, projection, Pi.add_apply]
  ring

@[simp] theorem detVector_add_right (u v w : IVec) : detVector u (v+w) = detVector u v + detVector u w := by
  simp [detVector, det, projection, Pi.add_apply]
  ring

@[simp] theorem detVector_smul_left (a : ℤ) (u v : IVec) : detVector (a • u) v = a * detVector u v := by
  simp [detVector, det, projection, Pi.smul_apply]
  ring

@[simp] theorem detVector_smul_right (a : ℤ) (u v : IVec) : detVector u (a • v) = a * detVector u v := by
  simp [detVector, det, projection, Pi.smul_apply]
  ring

def periodData (p t : ℕ) : Prop := (p : ℤ) ∣ (integralPath t).2.1 ∧
  (p : ℤ) ∣ (integralPath t).2.2 ∧ ¬ (p : ℤ) ∣ (integralPath t).1

private instance (p t : ℕ) : Decidable (periodData p t) := by unfold periodData; infer_instance

private theorem period_of_data (p t : ℕ) (h : periodData p t) :
    ∃ a : ℤ, ∃ N : IMat, (transition ℤ)^t = (a : IMat)+(p : IMat)*N ∧ ¬ (p : ℤ) ∣ a := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,ha⟩ := h
  refine ⟨(integralPath t).1, -c • (1 : IMat)+(c-b) • transition ℤ + b • (transition ℤ)^2, ?_, ha⟩
  rw [transition_power t, hb, hc]
  simp only [zsmul_eq_mul]
  push_cast
  noncomm_ring

private theorem vec_linear (p t n k e : ℕ) (a : ℤ) (N : IMat)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k) (he : p^e ∣ k)
    (hM : (transition ℤ)^t = (a : IMat)+(p : IMat)*N) :
    ∃ r : IVec, pathVector (n+t*k) = a^k • pathVector n +
      ((p : ℤ)*(a^(k-1))*k) • (N *ᵥ pathVector n) + ((p^(e+2) : ℕ) : ℤ) • r := by
  obtain ⟨E,hE⟩ := power_linear_term p k e a N hp hp3 hk he
  refine ⟨E *ᵥ pathVector n, ?_⟩
  rw [← transition_power_vector, pow_mul, hM, hE]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Int.cast_pow,
    Matrix.intCast_mulVec, Matrix.natCast_mulVec, Matrix.mulVec_smul, smul_smul]
  simp only [Int.cast_id, mul_left_comm, mul_comm]

private theorem vec_periodic (p t n : ℕ) (a : ℤ) (N : IMat)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : (transition ℤ)^t = (a : IMat)+(p : IMat)*N) :
    ∃ r : IVec, pathVector n = a^(n/t) • pathVector (n%t) + (p : ℤ) • r := by
  by_cases h : n/t = 0
  · refine ⟨0, ?_⟩
    have he : n%t = n := by have := Nat.mod_add_div n t; rw [h, mul_zero, add_zero] at this; exact this
    simp [h, he]
  · obtain ⟨r,hr⟩ := vec_linear p t (n%t) (n/t) 0 a N hp hp3 (Nat.pos_of_ne_zero h) (by simp) hM
    rw [Nat.mod_add_div] at hr
    refine ⟨(a^(n/t-1)*((n/t : ℕ) : ℤ)) • (N *ᵥ pathVector (n%t)) + (p : ℤ) • r, ?_⟩
    rw [hr]
    simp only [zero_add, pow_two, Nat.cast_mul, smul_add, smul_smul, add_assoc, mul_assoc]

private theorem delta_at_step (p t n : ℕ) (a : ℤ) (N : IMat)
    (hM : (transition ℤ)^t = (a : IMat)+(p : IMat)*N) :
    delta n (n+t) = p * detVector (pathVector n) (N *ᵥ pathVector n) := by
  rw [← detVector_path, ← transition_power_vector, hM]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.intCast_mulVec, Matrix.natCast_mulVec,
    detVector_add_right, detVector_smul_right, detVector_same, mul_zero, zero_add]

private theorem nat_extract (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∃ e u : ℕ, k = p^e*u ∧ ¬ p ∣ u := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : p ∣ k
    · let q := k/p
      have hq : p*q = k := Nat.mul_div_cancel' h
      have hq' : q < k := Nat.div_lt_self hk hp.one_lt
      have hpos : 0 < q := Nat.pos_of_ne_zero (fun hn ↦ hk.ne' (by simpa [hn] using hq.symm))
      obtain ⟨e,u,hu,hnu⟩ := ih q hq' hpos
      refine ⟨e+1,u, ?_, hnu⟩
      rw [← hq, hu, pow_succ']
      ring
    · exact ⟨0,k,by simp,h⟩

theorem diff_residues_sound (p t n m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ht : periodData p t)
    (h : ¬ (p : ℤ) ∣ delta (n%t) (m%t)) : delta n m ≠ 0 := by
  obtain ⟨a,N,hM,ha⟩ := period_of_data p t ht
  obtain ⟨r,hr⟩ := vec_periodic p t n a N hp hp3 hM
  obtain ⟨s,hs⟩ := vec_periodic p t m a N hp hp3 hM
  rw [← detVector_path, hr, hs]
  simp only [detVector_add_left, detVector_add_right, detVector_smul_left, detVector_smul_right,
    detVector_path]
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hzero
  have hd : (p : ℤ) ∣ a^(n/t)*(a^(m/t)*delta (n%t) (m%t)) := by
    refine ⟨-(a^(n/t) * detVector (pathVector (n%t)) s +
      a^(m/t) * detVector r (pathVector (m%t)) + p * detVector r s), ?_⟩
    linarith only [hzero, show (p : ℤ) * (-(a^(n/t) * detVector (pathVector (n%t)) s +
      a^(m/t) * detVector r (pathVector (m%t)) + p * detVector r s)) =
      -(a^(n/t)*(p*detVector (pathVector (n%t)) s) +
        p*(a^(m/t)*detVector r (pathVector (m%t)) + p*detVector r s)) by ring]
  exact h ((hp'.dvd_mul.mp ((hp'.dvd_mul.mp hd).resolve_left (fun h ↦ ha (hp'.dvd_of_dvd_pow h)))).resolve_left
    (fun h ↦ ha (hp'.dvd_of_dvd_pow h)))

theorem same_residue_sound (p t n m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ht : periodData p t)
    (hnm : n < m) (hm : n%t = m%t)
    (h : ¬ (p : ℤ)^2 ∣ delta (n%t) ((n%t)+t)) : delta n m ≠ 0 := by
  obtain ⟨a,N,hM,ha⟩ := period_of_data p t ht
  rw [delta_at_step p t (n%t) a N hM] at h
  have hr : ¬ (p : ℤ) ∣ detVector (pathVector (n%t)) (N *ᵥ pathVector (n%t)) := by
    intro hh
    obtain ⟨s,hs⟩ := hh
    apply h
    exact ⟨s, by rw [hs]; ring⟩
  let D : IVec → ℤ := fun v ↦ detVector v (N *ᵥ v)
  obtain ⟨r,hr'⟩ := vec_periodic p t n a N hp hp3 hM
  have hD : ¬ (p : ℤ) ∣ D (pathVector n) := by
    intro hdiv
    rw [hr'] at hdiv
    simp only [D, Matrix.mulVec_add, Matrix.mulVec_smul, detVector_add_left, detVector_add_right,
      detVector_smul_left, detVector_smul_right] at hdiv
    obtain ⟨q,hq⟩ := hdiv
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd : (p : ℤ) ∣ a^(n/t)*(a^(n/t)*D (pathVector (n%t))) := by
      refine ⟨q - (a^(n/t)*detVector (pathVector (n%t)) (N *ᵥ r) +
        a^(n/t)*detVector r (N *ᵥ pathVector (n%t)) + p*detVector r (N *ᵥ r)), ?_⟩
      dsimp [D]
      linear_combination hq
    exact hr ((hp'.dvd_mul.mp ((hp'.dvd_mul.mp hd).resolve_left (fun h ↦ ha (hp'.dvd_of_dvd_pow h)))).resolve_left
      (fun h ↦ ha (hp'.dvd_of_dvd_pow h)))
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hnm.le).1 hm
  have hk' : n+t*k = m := by omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hz ↦ hnm.ne (by simpa [hz] using hk'))
  obtain ⟨e,u,hu,hnu⟩ := nat_extract p k hp hkpos
  have hdvd : p^e ∣ k := ⟨u,hu⟩
  obtain ⟨s,hs⟩ := vec_linear p t n k e a N hp hp3 hkpos hdvd hM
  rw [hk'] at hs
  rw [← detVector_path, hs]
  simp only [detVector_add_right, detVector_smul_right, detVector_same, mul_zero, zero_add]
  intro hzero
  have huc : (k : ℤ) = (p : ℤ)^e * u := by exact_mod_cast hu
  rw [huc] at hzero
  push_cast at hzero
  have hcancel : (p : ℤ)^(e+1) *
      (a^(k-1)*u*D (pathVector n) + p * detVector (pathVector n) s) = 0 := by
    dsimp [D]
    simp only [pow_succ]
    linear_combination hzero
  have hprod := (mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have hd : (p : ℤ) ∣ a^(k-1)*u*D (pathVector n) := ⟨-detVector (pathVector n) s, by linarith only [hprod]⟩
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hau : ¬ (p : ℤ) ∣ a^(k-1)*u := by
    intro hdiv
    rcases hp'.dvd_mul.mp hdiv with hh | hh
    · exact ha (hp'.dvd_of_dvd_pow hh)
    · exact hnu (by exact_mod_cast hh)
  exact hD ((hp'.dvd_mul.mp hd).resolve_left hau)

def allowedIndices (i j : ℕ) : Prop :=
  (i = 15109 ∧ j = 15116) ∨ (i = 15109 ∧ j = 15117) ∨
    (i = 15115 ∧ j = 15119) ∨ (i = 15116 ∧ j = 15117)

private instance (i j : ℕ) : Decidable (allowedIndices i j) := by unfold allowedIndices; infer_instance

private def modPair (p : ℕ) (w : ℤ × ℤ) : ℤ × ℤ := (w.1 % p, w.2 % p)

private def projectionTable (p t : ℕ) : Array (ℤ × ℤ) :=
  Array.ofFn fun i : Fin t ↦ modPair p (projection (integralPath i.val))

private def slopeTable (p t : ℕ) : Array Bool :=
  Array.ofFn fun i : Fin t ↦ delta i.val (i.val+t) % ((p : ℤ)^2) != 0

private theorem lookup_slope (p t i : ℕ) (h : i < t) : (slopeTable p t)[i]! =
    (delta i (i+t) % ((p : ℤ)^2) != 0) := by
  unfold slopeTable
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_ofFn]

private theorem lookup_projection (p t i : ℕ) (h : i < t) : (projectionTable p t)[i]! =
    modPair p (projection (integralPath i)) := by
  unfold projectionTable
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_ofFn]

private def testAt (p t : ℕ) (proj : Array (ℤ × ℤ)) (slopes : Array Bool) (i j : ℕ) : Bool :=
  let r := i%t
  let s := j%t
  if r == s then slopes[r]! else det proj[r]! proj[s]! % p != 0

private theorem testAt_sound (p t i j n m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0<t)
    (hperiod : periodData p t) (hnm : n<m) (hi : n%t = i%t) (hj : m%t = j%t)
    (h : testAt p t (projectionTable p t) (slopeTable p t) i j = true) : delta n m ≠ 0 := by
  have hir : i%t < t := Nat.mod_lt _ ht
  have hjr : j%t < t := Nat.mod_lt _ ht
  unfold testAt at h
  dsimp only at h
  by_cases he : i%t = j%t
  · simp [he, lookup_slope p t (j%t) hjr] at h
    apply same_residue_sound p t n m hp hp3 hperiod hnm (hi.trans (he.trans hj.symm))
    rw [hi, he]
    exact h
  · simp [he, lookup_projection p t (i%t) hir, lookup_projection p t (j%t) hjr] at h
    apply diff_residues_sound p t n m hp hp3 hperiod
    rw [hi, hj, Int.dvd_iff_emod_eq_zero]
    have hc (x y : ℤ × ℤ) : det (modPair p x) (modPair p y) ≡ det x y [ZMOD (p : ℤ)] :=
      ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _)).sub ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))
    rw [Int.dvd_iff_emod_eq_zero] at h
    rw [(hc (projection (integralPath (i%t))) (projection (integralPath (j%t)))).eq] at h
    exact h

private theorem testAt_comm (p t : ℕ) (ps : Array (ℤ × ℤ)) (ds : Array Bool) (i j : ℕ) :
    testAt p t ps ds i j = testAt p t ps ds j i := by
  unfold testAt
  dsimp only
  by_cases h : i%t = j%t
  · simp [h]
  · have he : det ps[i%t]! ps[j%t]! = -det ps[j%t]! ps[i%t]! := by unfold det; ring
    simp only [beq_iff_eq, h, Ne.symm h, ite_false]
    rw [he]
    apply Bool.eq_iff_iff.mpr
    simp

private def stage (rows : List (ℕ × ℕ)) (modulus : ℕ) (admit : ℕ → ℕ → Bool) : Bool :=
  let tables := rows.map (fun (p,t) ↦ (p,t,projectionTable p t,slopeTable p t))
  (List.range modulus).all fun i ↦ (List.range (modulus-i)).all fun d ↦
    let j := i+d
    admit i j || tables.any (fun (p,t,ps,ds) ↦ testAt p t ps ds i j)

private theorem stage_lookup (rows : List (ℕ × ℕ)) (modulus : ℕ) (admit : ℕ → ℕ → Bool)
    (checked : stage rows modulus admit = true) (i j : ℕ) (hij : i ≤ j) (hj : j < modulus)
    (h : admit i j = false) : ∃ w ∈ rows,
      testAt w.1 w.2 (projectionTable w.1 w.2) (slopeTable w.1 w.2) i j = true := by
  unfold stage at checked
  have hc := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hc (j-i) (List.mem_range.mpr (by omega))
  have he : i+(j-i) = j := by omega
  simp only [he,h,Bool.false_or,List.any_eq_true,List.mem_map] at hd
  rcases hd with ⟨_,⟨w,hw,rfl⟩,ht⟩
  exact ⟨w,hw,ht⟩

private def pairs12 : List (ℕ × ℕ) :=
  [(0,0),(0,10),(1,8),(1,9),(2,4),(3,5),(4,4),(5,5),(6,7),(6,11),(7,11),(8,9)]

private def pairs60 : List (ℕ × ℕ) := [(49,56),(49,57),(55,59),(56,57)]
private def pairs420 : List (ℕ × ℕ) := [(409,416),(409,417),(415,419),(416,417)]
private def pairs1680 : List (ℕ × ℕ) := [(1669,1676),(1669,1677),(1675,1679),(1676,1677)]
private def pairs5040 : List (ℕ × ℕ) :=
  [(1669,3356),(1675,5039),(1676,3349),(1676,5029),(1677,5029),(3356,5029),
    (3357,5029),(5029,5036),(5029,5037),(5035,5039),(5036,5037)]
private def pairs15120 : List (ℕ × ℕ) := [(15109,15116),(15109,15117),(15115,15119),(15116,15117)]

private def liftedStage (rows : List (ℕ × ℕ)) (old factor : ℕ)
    (before after : List (ℕ × ℕ)) : Bool :=
  let tables := rows.map (fun (p,t) ↦ (p,t,projectionTable p t,slopeTable p t))
  before.all fun (a,b) ↦ (List.range factor).all fun q ↦ (List.range factor).all fun r ↦
    let i := min (a+old*q) (b+old*r)
    let j := max (a+old*q) (b+old*r)
    decide ((i,j) ∈ after) || tables.any (fun (p,t,ps,ds) ↦ testAt p t ps ds i j)

private theorem lift_lookup (rows : List (ℕ × ℕ)) (old factor : ℕ) (hold : 0 < old)
    (before after : List (ℕ × ℕ)) (hs : liftedStage rows old factor before after = true)
    (i j : ℕ) (hij : i ≤ j) (hj : j < old*factor)
    (hsmall : (min (i%old) (j%old), max (i%old) (j%old)) ∈ before)
    (h : (i,j) ∉ after) : ∃ w ∈ rows,
      testAt w.1 w.2 (projectionTable w.1 w.2) (slopeTable w.1 w.2) i j = true := by
  have validate (a b q r : ℕ) (ha : (a,b) ∈ before) (hq : q < factor) (hr : r < factor)
      (he : min (a+old*q) (b+old*r) = i) (he' : max (a+old*q) (b+old*r) = j) :
      ∃ w ∈ rows, testAt w.1 w.2 (projectionTable w.1 w.2) (slopeTable w.1 w.2) i j = true := by
    have hc := List.all_eq_true.mp hs (a,b) ha
    have hd := List.all_eq_true.mp hc q (List.mem_range.mpr hq)
    have ht := List.all_eq_true.mp hd r (List.mem_range.mpr hr)
    simp only [he,he',decide_eq_false_iff_not.mpr h,Bool.false_or,List.any_eq_true,List.mem_map] at ht
    rcases ht with ⟨_,⟨w,hw,rfl⟩,hw'⟩
    exact ⟨w,hw,hw'⟩
  have hq : i/old < factor := (Nat.div_lt_iff_lt_mul hold).2 (by rw [Nat.mul_comm]; omega)
  have hr : j/old < factor := (Nat.div_lt_iff_lt_mul hold).2 (by simpa [Nat.mul_comm] using hj)
  by_cases hs : i%old ≤ j%old
  · rw [min_eq_left hs,max_eq_right hs] at hsmall
    apply validate _ _ (i/old) (j/old) hsmall hq hr
    · rw [Nat.mod_add_div, Nat.mod_add_div, min_eq_left hij]
    · rw [Nat.mod_add_div, Nat.mod_add_div, max_eq_right hij]
  · have hs' := le_of_not_ge hs
    rw [min_eq_right hs',max_eq_left hs'] at hsmall
    apply validate _ _ (j/old) (i/old) hsmall hr hq
    · rw [Nat.mod_add_div, Nat.mod_add_div, min_eq_right hij]
    · rw [Nat.mod_add_div, Nat.mod_add_div, max_eq_left hij]

private def validRows (modulus : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all (fun (p,t) ↦ decide (p.Prime ∧ 3 ≤ p ∧ 0 < t ∧ t ∣ modulus ∧ periodData p t))

private theorem test_sorted (M n m : ℕ) (hnm : n < m) (hzero : delta n m = 0)
    (rows : List (ℕ × ℕ)) (hr : validRows M rows = true) (w : ℕ × ℕ) (hw : w ∈ rows) :
    testAt w.1 w.2 (projectionTable w.1 w.2) (slopeTable w.1 w.2)
      (min (n%M) (m%M)) (max (n%M) (m%M)) ≠ true := by
  intro h
  have hdata : w.1.Prime ∧ 3 ≤ w.1 ∧ 0 < w.2 ∧ w.2 ∣ M ∧ periodData w.1 w.2 :=
    of_decide_eq_true (List.all_eq_true.mp hr w hw)
  obtain ⟨hp,hp3,ht,hd,htData⟩ := hdata
  have hi := (Nat.mod_mod_of_dvd n hd).symm
  have hj := (Nat.mod_mod_of_dvd m hd).symm
  by_cases hs : n%M ≤ m%M
  · rw [min_eq_left hs,max_eq_right hs] at h
    exact testAt_sound _ _ _ _ n m hp hp3 ht htData hnm hi hj h hzero
  · have hs' := le_of_not_ge hs
    rw [min_eq_right hs',max_eq_left hs',testAt_comm] at h
    exact testAt_sound _ _ _ _ n m hp hp3 ht htData hnm hi hj h hzero

private theorem later_stage (n m : ℕ) (hnm : n < m) (hzero : delta n m = 0)
    (old factor : ℕ) (hold : 0 < old) (hfactor : 0 < factor)
    (before after rows : List (ℕ × ℕ)) (hr : validRows (old*factor) rows = true)
    (hs : liftedStage rows old factor before after = true)
    (hbefore : (min (n%old) (m%old), max (n%old) (m%old)) ∈ before) :
    (min (n%(old*factor)) (m%(old*factor)), max (n%(old*factor)) (m%(old*factor))) ∈ after := by
  by_contra hn
  let i := min (n%(old*factor)) (m%(old*factor))
  let j := max (n%(old*factor)) (m%(old*factor))
  have hm : 0 < old*factor := Nat.mul_pos hold hfactor
  have hlt : j < old*factor := max_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  have hdiv : old ∣ old*factor := dvd_mul_right _ _
  have hprev : (min (i%old) (j%old), max (i%old) (j%old)) ∈ before := by
    dsimp [i,j]
    by_cases hs : n%(old*factor) ≤ m%(old*factor)
    · simpa [min_eq_left hs,max_eq_right hs,Nat.mod_mod_of_dvd _ hdiv] using hbefore
    · have hs' := le_of_not_ge hs
      simpa [min_eq_right hs',max_eq_left hs',Nat.mod_mod_of_dvd _ hdiv,min_comm,max_comm] using hbefore
  obtain ⟨w,hw,h⟩ := lift_lookup rows old factor hold before after hs i j min_le_max hlt hprev hn
  exact test_sorted _ n m hnm hzero rows hr w hw h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified12 :
    stage [(5,12)] 12 (fun i j ↦ decide ((i,j) ∈ pairs12)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified60 : liftedStage [(19,30),(11,60)] 12 5 pairs12 pairs60 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified420 : liftedStage [(211,105)] 60 7 pairs60 pairs420 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified1680 : liftedStage [(449,112)] 420 4 pairs420 pairs1680 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified5040 : liftedStage [(17,144)] 1680 3 pairs1680 pairs5040 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem verified15120 : liftedStage [(271,135)] 5040 3 pairs5040 pairs15120 = true := by
  decide +kernel

theorem delta_residue_restriction (n m : ℕ) (hnm : n < m) (hzero : delta n m = 0) :
    allowedIndices (min (n%15120) (m%15120)) (max (n%15120) (m%15120)) := by
  have h12 : (min (n%12) (m%12), max (n%12) (m%12)) ∈ pairs12 := by
    by_contra h
    have hlt : max (n%12) (m%12) < 12 := max_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    obtain ⟨w,hw,h⟩ := stage_lookup _ _ _ verified12 _ _ min_le_max hlt (decide_eq_false_iff_not.mpr h)
    exact test_sorted 12 n m hnm hzero _ (by decide +kernel) w hw h
  have h60 := later_stage n m hnm hzero 12 5 (by decide) (by decide) _ _ _ (by decide +kernel) verified60 h12
  have h420 := later_stage n m hnm hzero 60 7 (by decide) (by decide) _ _ _ (by decide +kernel) verified420 h60
  have h1680 := later_stage n m hnm hzero 420 4 (by decide) (by decide) _ _ _ (by decide +kernel) verified1680 h420
  have h5040 := later_stage n m hnm hzero 1680 3 (by decide) (by decide) _ _ _ (by decide +kernel) verified5040 h1680
  have h15120 := later_stage n m hnm hzero 5040 3 (by decide) (by decide) _ _ _ (by decide +kernel) verified15120 h5040
  simpa [pairs15120,allowedIndices] using h15120

def allowedLengths (b c : ℕ) : Prop :=
  (b % 15120 = 15111 ∧ c % 15120 = 15118) ∨ (b % 15120 = 15118 ∧ c % 15120 = 15111) ∨
  (b % 15120 = 15111 ∧ c % 15120 = 15119) ∨ (b % 15120 = 15119 ∧ c % 15120 = 15111) ∨
  (b % 15120 = 1 ∧ c % 15120 = 15117) ∨ (b % 15120 = 15117 ∧ c % 15120 = 1) ∨
  (b % 15120 = 15118 ∧ c % 15120 = 15119) ∨ (b % 15120 = 15119 ∧ c % 15120 = 15118)

theorem length_residue_restriction (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c)
    (h : ThreeArms.denominator (path (b-2)) * ThreeArms.numerator (path (c-2)) =
      ThreeArms.numerator (path (b-2)) * ThreeArms.denominator (path (c-2))) : allowedLengths b c := by
  have hδ := (delta_eq_zero_iff (b-2) (c-2)).2 h
  have hr := delta_residue_restriction (b-2) (c-2) (by omega) hδ
  have shift (n : ℕ) (hn : 2 ≤ n) : n % 15120 = (((n-2)%15120)+2)%15120 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hn]
  have hb' : 2 ≤ b := by omega
  have hc' : 2 ≤ c := by omega
  unfold allowedLengths
  rw [shift b hb',shift c hc']
  unfold allowedIndices at hr
  by_cases hs : (b-2)%15120 ≤ (c-2)%15120
  · rw [min_eq_left hs,max_eq_right hs] at hr
    rcases hr with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> norm_num [hi,hj]
  · have hs' := le_of_not_ge hs
    rw [min_eq_right hs',max_eq_left hs'] at hr
    rcases hr with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> norm_num [hi,hj]

theorem bound_of_allowedLengths (b c : ℕ) (hb : 4 ≤ b) (h : allowedLengths b c) : 15111 ≤ b := by
  by_contra hn
  have hlt : b < 15120 := by omega
  unfold allowedLengths at h
  rw [Nat.mod_eq_of_lt hlt] at h
  rcases h with h | h | h | h | h | h | h | h <;> omega

end SpiderFrequency.TieResidues
