import Concatenate
noncomputable section
namespace MC.Digit
open Real

lemma growth (b : ℕ) (hb : 16 ≤ b) : 128 * ((b:ℝ)+16) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show (0:ℝ) ≤ b by positivity]

lemma chooseBits (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/11000000000) :
    ∃ b : ℕ, 16 ≤ b ∧ 10000 * 2^b * (b:ℝ) * ε ≤ 1 ∧
      1 ≤ 40000 * 2^b * (b:ℝ) * ε := by
  let bad := fun n : ℕ => 16 ≤ n ∧ 1 < 10000 * 2^n * (n:ℝ) * ε
  have hex : ∃ n, bad n := by
    obtain ⟨n,h⟩ := exists_nat_gt (1/ε)
    have h1 := (div_lt_iff₀ hp).mp h
    refine ⟨n+16,by omega,?_⟩
    push_cast
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+16)
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((n:ℝ)+16)*ε by positivity)]
  let n := Nat.find hex
  have h : bad n := Nat.find_spec hex
  obtain ⟨hn,hh⟩ := h
  have hne : n ≠ 16 := by intro e; rw [e] at hh; norm_num at hh; linarith
  let b := n-1
  have hb : 16 ≤ b := by unfold b; omega
  have he : n = b+1 := by unfold b; omega
  refine ⟨b,hb,le_of_not_gt (fun h => Nat.find_min hex (show b < n by omega) ⟨hb,h⟩),?_⟩
  rw [he,pow_succ,Nat.cast_succ] at hh
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  linarith [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2^b*ε by positivity)]

lemma arithmetic (b T : ℕ) (hb : 16 ≤ b) (ht : 0 < T)
    (q : ℝ) (hp : 0 < q) (hq : 1 ≤ 40000 * 2^b * q)
    (h : 2^b * log (8/7) ≤ log 9 + log T + 65536*T*(17*q)^2) :
    1 ≤ 10^14 * T * q^3 := by
  have ht' : 0 < (T:ℝ) := by positivity
  by_contra! hsmall
  have hq' : 1/q ≤ (2:ℝ)^(b+16) := by
    rw [div_le_iff₀ hp,pow_add]
    linarith [show 0 < (2:ℝ)^b * q by positivity]
  have hl : (T:ℝ) ≤ ((2:ℝ)^(b+16))^3 := by
    refine le_trans (b := (1/q)^3) ?_ (pow_le_pow_left₀ (by positivity) hq' _)
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
    linarith [show 0 < (T:ℝ)*q^3 by positivity]
  have hx := log_le_log ht' hl
  rw [log_pow,log_pow,Nat.cast_add] at hx
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h9 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
  have h8 : 1/8 ≤ log (8/7) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
    rw [show (7:ℝ)/8 = (8/7)⁻¹ by norm_num,log_inv] at hh
    linarith
  have hg : (2:ℝ)^b ≤ 16 * 65536*T*(17*q)^2 := by
    norm_num at hx
    linarith [growth b hb, mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (2:ℝ)^b),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (b:ℝ)+16),show 0 ≤ (b:ℝ) by positivity]
  linarith [mul_le_mul_of_nonneg_right hg hp.le,show 0 < (T:ℝ)*q^3 by positivity]

def bits (ε : ℝ) := log (1/ε)/log 2

/-- A single digit suffices for the explicit polylogarithmic bound. -/
theorem cubic (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/11000000000) :
    ∃ (b : ℕ) (_ : NeZero b),
      (Fintype.card (Family b 1):ℝ) ≤ 4096 * (bits ε)^3 + 1 ∧
      ∀ T : ℕ, 0 < T → ∀ L : Learner (Context b 1),
      universal (family (b := b) (r := 1)) ε T L →
      1 ≤ 10^14 * T * (bits ε * ε)^3 := by
  obtain ⟨b,hb,hl,hu⟩ := chooseBits ε hp hs
  have hn : NeZero b := ⟨by omega⟩
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hm : (b:ℝ) ≤ bits ε := by
    have hh : (2:ℝ)^b ≤ 1/ε := by
      rw [le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2^b*ε by positivity)]
    have hx := log_le_log (by positivity) hh
    rw [log_pow] at hx
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hx
  refine ⟨b,hn,?_,?_⟩
  · rw [groupSize]
    push_cast
    gcongr
  intro T ht L h
  have he : envelope b 1 ≤ 17*b := by unfold envelope; norm_num; linarith
  have hsize : 512 * 2^(b*1) * envelope b 1 * ε ≤ 1 := by
    rw [mul_one]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^b*ε),
      show (0:ℝ) ≤ 2^b*b*ε by positivity]
  have hh := lower ε hp hsize T ht L h
  rw [mul_one] at hh
  refine le_trans (arithmetic b T hb ht (b*ε) (by positivity) (by linarith) ?_) ?_
  · refine hh.trans ?_
    have he' : 0 ≤ envelope b 1 := by unfold envelope; positivity
    rw [← mul_assoc 17]
    gcongr
  gcongr

lemma chooseLength (b : ℕ) (hb : 16 ≤ b) (ε : ℝ) (hp : 0 < ε)
    (hs : 10000 * 2^(b+2) * b * ε ≤ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ 10000 * 2^((b+2)*r) * b * ε ≤ 1 ∧
      1 ≤ 10000 * 2^((b+2)*(r+1)) * b * ε := by
  let bad := fun n : ℕ => 1 ≤ n ∧ 1 < 10000 * 2^((b+2)*n) * b * ε
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have he : ∃ n, bad n := by
    obtain ⟨n,h⟩ := exists_nat_gt (1/ε)
    have h1 := (div_lt_iff₀ hp).mp h
    have hn : 0 < n := by exact_mod_cast (lt_trans (by positivity : 0 < 1/ε) h)
    refine ⟨n,hn,?_⟩
    have ht : (n:ℝ) ≤ 2^((b+2)*n) := by
      exact_mod_cast (show n ≤ (b+2)*n by nlinarith).trans (Nat.lt_two_pow_self).le
    linarith [mul_le_mul_of_nonneg_right ht hp.le,
      mul_le_mul_of_nonneg_right hb' (show (0:ℝ) ≤ 2^((b+2)*n)*ε by positivity)]
  let n := Nat.find he
  obtain ⟨hn,hh⟩ : bad n := Nat.find_spec he
  have hne : n ≠ 1 := by intro e; rw [e,mul_one] at hh; linarith
  refine ⟨n-1,by omega,le_of_not_gt (fun h => Nat.find_min he
    (show n-1 < n by omega) ⟨by omega,h⟩),?_⟩
  rw [Nat.sub_add_cancel hn]
  exact hh.le

theorem growing (b : ℕ) [NeZero b] (hb : 16 ≤ b) (ε : ℝ) (hp : 0 < ε)
    (hs : 10000 * 2^(b+2) * b * ε ≤ 1) :
    ∃ r : ℕ, (Fintype.card (Family b r):ℝ) ≤ 4096 * b^2 * bits ε + 1 ∧
      ∀ T : ℕ, 0 < T → ∀ L : Learner (Context b r),
      universal family ε T L →
      1 ≤ (10^14 * T * (2^(b+2) * (b:ℝ))^3)^(b+2) * ε^(3*b) := by
  obtain ⟨r,hr,h1,h2⟩ := chooseLength b hb ε hp hs
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0:ℝ) < b := by linarith
  have eq : (2:ℝ)^((b+2)*r) = 2^(b*r) * 4^r := by
    rw [add_mul,pow_add,pow_mul 2 2,show (2:ℝ)^2 = 4 by norm_num]
  rw [mul_add,mul_one,pow_add,eq] at h2
  have h0 : 2^((b+2)*r)*ε ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hb' (show (0:ℝ) ≤ 2^((b+2)*r)*ε by positivity)]
  rw [eq] at h1
  have hm : (b:ℝ)*r ≤ bits ε := by
    have hx : (2:ℝ)^(b*r) ≤ 1/ε := by
      refine le_trans ?_ ((le_div_iff₀ hp).mpr h0)
      rw [eq]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hh := log_le_log (by positivity) hx
    rw [log_pow,Nat.cast_mul] at hh
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hh
  refine ⟨r,?_,?_⟩
  · rw [groupSize]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg (b:ℝ))]
  intro T ht L h
  let q := 2^(b+2) * (b:ℝ) * (4^r * ε)
  have hq : 0 < q := by unfold q; positivity
  have h4 : 1 ≤ (b:ℝ)*4^r := one_le_mul_of_one_le_of_one_le hb' (one_le_pow₀ (by norm_num))
  have he : envelope b r ≤ 5*b*4^r := by unfold envelope; linarith
  have hz : 512 * 2^(b*r)*envelope b r*ε ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 2^(b*r)*ε by positivity),
      show (0:ℝ) ≤ 2^(b*r)*4^r*b*ε by positivity]
  have hl := lower ε hp hz T ht L h
  have hq' : envelope b r * ε ≤ 17*q := by
    unfold q
    linarith [mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b+2))
      (show (0:ℝ) ≤ b*4^r*ε by positivity),show (0:ℝ) ≤ b*4^r*ε by positivity]
  have hh : 1 ≤ 10^14*T*q^3 := by
    apply arithmetic (b*r) T (by nlinarith) ht q hq
    · unfold q
      linarith
    refine hl.trans ?_
    have : 0 ≤ envelope b r := by unfold envelope; positivity
    gcongr
  have hsmall : (4^r*ε)^(b+2) ≤ ε^b := by
    have hx := pow_le_pow_left₀ (by positivity) h0 2
    rw [mul_pow,← pow_mul,show (b+2)*r*2 = 2*r*(b+2) by ring,pow_mul,pow_mul,
      show (2:ℝ)^2 = 4 by norm_num,one_pow] at hx
    rw [mul_pow,pow_add ε]
    linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ ε^b by positivity)]
  have hw := one_le_pow₀ hh (n := b+2)
  unfold q at hw
  rw [mul_pow (_ * (b:ℝ)) _ 3, ← mul_assoc, mul_pow,← pow_mul,Nat.mul_comm 3,pow_mul] at hw
  rw [Nat.mul_comm 3 b,pow_mul]
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall 3)
    (by positivity))
end MC.Digit
