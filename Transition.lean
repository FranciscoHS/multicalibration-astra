import Sharp

noncomputable section
namespace MC.Threshold
open Real Digit

/-- b counts nonconstant thresholds, so the alphabet has q=b+1 symbols.
Density is measured in digits per natural log unit of inverse accuracy. -/
def density (b : ℕ) (c : ℝ) :=
  min (c / (b*log 2)) (1 / log (2*(b+1:ℝ)))

def exponent (b : ℕ) (c : ℝ) :=
  2 + density b c * log ((b+1:ℝ)/4)

def penalty (b : ℕ) :=
  13 * log ((b+1:ℝ)/4) + log (8388608*(b+1:ℝ)^2)

lemma densityPos {b : ℕ} (hb : 4 ≤ b) {c : ℝ} (hc : 0 < c) : 0 < density b c := by
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_pos (show 1 < 2*(b+1:ℝ) by linarith)
  unfold density
  exact lt_min (div_pos hc (mul_pos (by linarith) ht)) (one_div_pos.mpr hl)

theorem aboveTwo {b : ℕ} (hb : 4 ≤ b) {c : ℝ} (hc : 0 < c) :
    2 < exponent b c := by
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  exact lt_add_of_pos_right _ (mul_pos (densityPos hb hc) (log_pos (by linarith)))

lemma squareGrowth (r : ℕ) (hr : 16 ≤ r) : (r:ℝ)^2 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    nlinarith [show (16:ℝ) ≤ r by exact_mod_cast hr]

lemma dimensions {p l : ℝ} (hp : 0 < p) (h : max 48 (512/p) ≤ p*l) :
    ∃ r : ℕ, (r:ℝ)+12 ≤ p*l ∧ p*l ≤ r+13 ∧ 128*(1+l) ≤ (2:ℝ)^r := by
  have a := (max_le_iff.mp h).1
  have b := (max_le_iff.mp h).2
  let r := ⌊p*l⌋₊ - 12
  have h48 : 48 ≤ ⌊p*l⌋₊ := Nat.le_floor (by norm_num; exact a)
  have eq : (⌊p*l⌋₊:ℝ) = r+12 := by
    exact_mod_cast (show ⌊p*l⌋₊ = r + 12 by unfold r; omega)
  have h1 := Nat.floor_le (show 0 ≤ p*l by linarith)
  have h2 := Nat.lt_floor_add_one (p*l)
  rw [eq] at h1 h2
  refine ⟨r,h1,by linarith,?_⟩
  have hr : 16 ≤ r := by unfold r; omega
  have hr' : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : 256 ≤ p*r := by
    rw [div_le_iff₀ hp] at b
    linarith [mul_le_mul_of_nonneg_right (show p*l ≤ 2*r by linarith) hp.le]
  have h3 := mul_le_mul_of_nonneg_right (show p*l ≤ 2*r-16 by linarith) (by positivity : 0 ≤ (r:ℝ))
  have hl : 0 ≤ l := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ p*l) hp
  linarith [mul_le_mul_of_nonneg_right hrp hl,squareGrowth r hr]

lemma spacing {b r : ℕ} (hb : 4 ≤ b) {c ε : ℝ} (hp : 0 < ε)
    (hl : 0 ≤ log (1/ε)) (h : (r:ℝ)+12 ≤ density b c * log (1/ε)) :
    512*(b+1:ℝ)^r * budget b r * ε ≤ 1 := by
  let q : ℝ := b+1
  have hq : 5 ≤ q := by unfold q; linarith [show (4:ℝ) ≤ b by exact_mod_cast hb]
  have hd : density b c ≤ 1/log (2*q) := min_le_right _ _
  have hx := h.trans (mul_le_mul_of_nonneg_right hd hl)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (log_pos (by linarith : 1 < 2*q))] at hx
  have hq' : 0 < q := by linarith
  have hh : (2*q)^(r+12) ≤ 1/ε := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_add]
    norm_num at hx ⊢
    exact hx
  have hbig : 1024*q ≤ (2*q)^12 := by
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ q by linarith) 11
    rw [one_pow] at hu
    rw [mul_pow,show q^12 = q^11*q by ring]
    linarith [mul_le_mul_of_nonneg_right hu hq'.le]
  rw [pow_add,mul_pow,le_div_iff₀ hp] at hh
  change 512*q^r*(2*q*2^r)*ε ≤ 1
  linarith [mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ 2^r*q^r*ε)]


lemma priced {b r : ℕ} (hb : 4 ≤ b) {ε : ℝ} (hp : 0 < ε)
    (hl : 0 ≤ log (1/ε)) (hm : 128*(1+log (1/ε)) ≤ (2:ℝ)^r)
    (hs : 512*(b+1:ℝ)^r * budget b r * ε ≤ 1) (T : ℕ) (ht : 0 < T)
    (L : Learner (Words b r)) (h : universal test ε T L) :
    2*log (1/ε) + r*log ((b+1:ℝ)/4) ≤ log (8388608*(b+1:ℝ)^2) + log T := by
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 1 ≤ budget b r := by
    unfold budget
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hm' := hm.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ b+1 by linarith) r)
  have hh := absorb ht hp h1 hm' (by linarith) (lower ε hp hs T ht L h)
  have hprod : (1/ε)^2 * ((b+1:ℝ)/4)^r ≤ 8388608*(b+1:ℝ)^2*T := by
    unfold budget at hh
    rw [div_pow,div_pow,div_mul_div_comm,div_le_iff₀ (by positivity)]
    rw [show (4:ℝ)^r = (2^r:ℝ)^2 by rw [← pow_mul,Nat.mul_comm r,pow_mul]; norm_num]
    linarith
  have ht' : (0:ℝ) < T := by positivity
  have hx := log_le_log (by positivity) hprod
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) ht'.ne',
    log_pow,log_pow] at hx
  push_cast at hx
  exact hx

/-- For M = floor(c log₂(1/ε)), every fixed alphabet q=b+1 ≥ 5
gives an exponent strictly above two, with an explicit additive constant
in the logarithm of sample size. -/
theorem logarithmic (b : ℕ) (hb : 4 ≤ b) (c : ℝ) (hc : 0 < c)
    (ε : ℝ) (hp : 0 < ε)
    (hs : max 48 (512/density b c) ≤ density b c * log (1/ε))
    (T : ℕ) (ht : 0 < T) (h : Reciprocal.sufficient ε ⌊c*bits ε⌋₊ T) :
    2 < exponent b c ∧ exponent b c * log (1/ε) - penalty b ≤ log T := by
  have hd := densityPos hb hc
  have hl : 0 ≤ log (1/ε) := nonneg_of_mul_nonneg_right
    (by linarith [(max_le_iff.mp hs).1] : 0 ≤ density b c * log (1/ε)) hd
  obtain ⟨r,h1,h2,hm⟩ := dimensions hd hs
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have hcost : Fintype.card (Col b r) ≤ ⌊c*bits ε⌋₊ := by
    rw [groupCount]
    apply Nat.le_floor
    push_cast
    have hu := h1.trans (mul_le_mul_of_nonneg_right
      (show density b c ≤ c/(b*log 2) from min_le_left _ _) hl)
    have hlog := log_pos (by norm_num : (1:ℝ) < 2)
    have hbp : 0 < (b:ℝ) := by linarith
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hu
    rw [bits,← mul_div_assoc,le_div_iff₀ hlog]
    linarith [mul_le_mul_of_nonneg_right hb' hlog.le]
  obtain ⟨L,hw⟩ := h _ _ test hcost
  have ht' := priced hb hp hl hm (spacing hb hp hl h1) T ht L hw
  refine ⟨aboveTwo hb hc,?_⟩
  unfold exponent penalty
  linarith [mul_le_mul_of_nonneg_right h2
    (log_pos (show (1:ℝ) < (b+1:ℝ)/4 by linarith)).le]
end MC.Threshold


namespace MC.Threshold
open Real Digit

/-- Power-law form. The constants depend only on b and c. -/
theorem powerLaw (b : ℕ) (hb : 4 ≤ b) (c : ℝ) (hc : 0 < c) :
    2 < exponent b c ∧
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ T : ℕ, 0 < T → Reciprocal.sufficient ε ⌊c*bits ε⌋₊ T →
        C * (1/ε)^(exponent b c) ≤ T := by
  let d := density b c
  let K := max 48 (512/d)
  have hd : 0 < d := densityPos hb hc
  refine ⟨aboveTwo hb hc,exp (-penalty b),exp (-(K/d)),exp_pos _,exp_pos _,?_⟩
  intro ε hp hs T ht h
  have hh := log_le_log hp hs
  rw [log_exp] at hh
  have he : K ≤ d*log (1/ε) := by
    rw [one_div,log_inv,mul_comm]
    exact (div_le_iff₀ hd).mp (by linarith)
  have hl := (logarithmic b hb c hc ε hp he T ht h).2
  rw [← log_le_log_iff (mul_pos (exp_pos _) (rpow_pos_of_pos (by positivity) _))
      (by positivity),log_mul (exp_pos _).ne' (rpow_pos_of_pos (by positivity) _).ne',
      log_exp,log_rpow (by positivity)]
  linarith
end MC.Threshold

namespace MC.Reciprocal
open Real Digit

/-- An explicit budget-dependent bound in the intermediate regime. -/
theorem intermediate (ε : ℝ) (hp : 0 < ε) (hs : 64 ≤ bits ε)
    (M T : ℕ) (hm : 10^6 * bits ε ≤ M) (ht : 0 < T) (h : sufficient ε M T) :
    1 ≤ 10^14 * T * 2^(7*⌈71*√((bits ε)^3/M)⌉₊) * ε^3 := by
  let l := bits ε
  have hl : 64 ≤ l := hs
  change 10^6 * l ≤ M at hm
  have hp' : 0 < l := by linarith
  have hM : 0 < (M:ℝ) := by linarith
  let x := √(l^3/M)
  have hx : 0 < x := by unfold x; positivity
  let r := ⌈71*x⌉₊
  have hr : 71*x ≤ (r:ℝ) := Nat.le_ceil _
  have hn : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hu : x ≤ l/1000 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ hM).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg l)]
  have he : (29:ℝ)+3*r ≤ l := by
    have hh : (r:ℝ) < 71*x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsize : 16384*2^(15+3*r)*ε ≤ 1 := by
    rw [← le_div_iff₀ hp,show (16384:ℝ) = 2^14 by norm_num,← pow_add,
      ← log_le_log_iff (by positivity) (by positivity),log_pow]
    push_cast
    have hh := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp he
    linarith
  obtain ⟨b,g,hg,hard⟩ := tradeoff r hn ε hp hsize
  have hcard : Fintype.card (Columns b r) ≤ M := by
    have hh := pow_le_pow_left₀ (by positivity) hr 2
    rw [mul_pow,show x^2 = l^3/M from sq_sqrt (by positivity),← mul_div_assoc,
      div_le_iff₀ hM] at hh
    have hb : 4896*l^3/(r:ℝ)^2 + 1 ≤ M := by
      rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
      have hm' : (M:ℝ) ≥ 100 := by linarith
      linarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg (r:ℝ)),show 0 ≤ l^3 by positivity]
    exact_mod_cast hg.trans hb
  obtain ⟨L,hw⟩ := h _ _ g hcard
  exact hard T ht L hw
end MC.Reciprocal
