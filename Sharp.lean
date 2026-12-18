import Reciprocal
import Threshold
noncomputable section
namespace MC
open Real Digit

/-- Absorb the instance-dependent prefix count when the number of contexts
dominates the log accuracy. -/
lemma absorb {m ε B : ℝ} {T : ℕ} (ht : 0 < T) (hp : 0 < ε) (hb : 1 ≤ B)
    (hm : 128*(1+log (1/ε)) ≤ m) (hm' : 128 ≤ m)
    (h : m * log (8/7) ≤ log 9 + log T + 65536*T*(B*ε)^2) :
    m ≤ 2097152*T*(B*ε)^2 := by
  have ht' : 0 < (T:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (show 0 < (T:ℝ)*ε^2 by positivity)
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  rw [one_div,log_inv] at hm
  have h9 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
  have h8 : 1/8 ≤ log (8/7) := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
    rw [show (7:ℝ)/8 = (8/7)⁻¹ by norm_num,log_inv] at hl
    linarith
  have hT : (T:ℝ)*ε^2 ≤ T*(B*ε)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le
      (le_mul_of_one_le_left hp.le hb) _) ht'.le
  linarith [mul_le_mul_of_nonneg_left h8 (show 0 ≤ m by linarith),
    show (0:ℝ) ≤ T*(B*ε)^2 by positivity]

namespace Reciprocal
open scoped Classical

lemma width (r : ℕ) (hr : 0 < r) (ε : ℝ) (hp : 0 < ε)
    (hs : 16384*2^(15+3*r)*ε ≤ 1) :
    ∃ b : ℕ, 16 ≤ b*r ∧ 16384*2^((b+2)*r)*ε ≤ 1 ∧ 1 ≤ 16384*2^((b+3)*r)*ε := by
  let bad := fun j : ℕ => 16 ≤ j*r ∧ 1 < 16384 * 2^((j+2)*r) * ε
  have hex : ∃ j, bad j := by
    obtain ⟨n,h⟩ := exists_nat_gt (1/ε)
    have h1 := (div_lt_iff₀ hp).mp h
    refine ⟨n+16,by nlinarith,?_⟩
    have hh : (n:ℝ) ≤ 2^((n+16+2)*r) := by
      exact_mod_cast (show n ≤ (n+16+2)*r by nlinarith).trans Nat.lt_two_pow_self.le
    linarith [mul_le_mul_of_nonneg_right hh hp.le]
  let j := Nat.find hex
  obtain ⟨hj,hbad⟩ : bad j := Nat.find_spec hex
  have hjp : 0 < j := Nat.pos_of_ne_zero (fun e => by simp [e] at hj)
  have hn : 16 ≤ (j-1)*r := by
    apply le_of_not_gt; intro h
    have hu : (j+2)*r ≤ 15+3*r := by
      rw [show j+2 = (j-1)+3 by omega,add_mul]
      omega
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu
    exact (not_lt.mpr hs) (hbad.trans_le (by gcongr))

  refine ⟨j-1,by omega,le_of_not_gt (fun h => Nat.find_min hex
    (show j-1 < j by omega) ⟨by omega,h⟩),?_⟩
  rw [show j-1+3=j+2 by omega]
  exact hbad.le

/-- A tradeoff parametrized by the number of concatenated digits.
The group budget scales as L³/r². The sample loss is 2^(7r). -/
theorem tradeoff (r : ℕ) (hr : 0 < r) (ε : ℝ) (hp : 0 < ε)
    (hs : 16384*2^(15+3*r)*ε ≤ 1) :
    ∃ (b : ℕ) (g : Columns b r → Context b r → Bool),
      (Fintype.card (Columns b r):ℝ) ≤ 4896*(bits ε)^3/(r:ℝ)^2 + 1 ∧
      ∀ T : ℕ, 0 < T → ∀ L : Learner (Context b r), universal g ε T L →
        1 ≤ 10^14 * T * 2^(7*r) * ε^3 := by
  obtain ⟨b,hb,hlo,hhi⟩ := width r hr ε hp hs
  have hn : NeZero b := ⟨by intro h; simp [h] at hb⟩
  have hbr := hb
  have he : (2:ℝ)^((b+2)*r) = 2^(b*r)*4^r := by
    rw [add_mul,pow_add,pow_mul 2 2,show (2:ℝ)^2=4 by norm_num]
  have hbpos := NeZero.pos b
  rw [he] at hlo
  have hz : 512*2^(b*r)*bound r*ε ≤ 1 := by
    unfold bound
    linarith [show 0 ≤ (2:ℝ)^(b*r)*4^r*ε by positivity]
  obtain ⟨g,hg⟩ := lower ε hp hz hr
  have hm : (2:ℝ)^(b*r) ≤ 1/ε := by
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=r))
      (show 0 ≤ (2:ℝ)^(b*r)*ε by positivity)]
  have hw : (b:ℝ)*r ≤ bits ε := by
    have hh := log_le_log (by positivity) hm
    rw [log_pow,Nat.cast_mul] at hh
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hh
  refine ⟨b,g,?_,?_⟩
  · rw [groupCount]
    push_cast
    apply add_le_add_right
    rw [le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by positivity) hw 3]
  intro T ht L h
  have hu : 1/ε ≤ (2:ℝ)^(4*(b*r)+14) := by
    rw [div_le_iff₀ hp,pow_add]
    have hpow : (2:ℝ)^((b+3)*r) ≤ 2^(4*(b*r)) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right hpow hp.le]
  have hlog := log_le_log (by positivity) hu
  rw [log_pow] at hlog
  push_cast at hlog
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have strong : 512 * ((↑(b*r:ℕ):ℝ)+16) ≤ 2^(b*r) := by
    generalize b*r = k at hbr ⊢
    induction k,hbr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [show (0:ℝ) ≤ k by positivity]
  push_cast at strong
  have h1 : 1 ≤ bound r := by
    unfold bound
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=r)]
  have hl := absorb ht hp h1 (m := 2^(b*r))
    (by linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*(b:ℝ)*r+14)])
    (by linarith [show 0 ≤ (b:ℝ)*r by positivity]) (hg T ht L h)
  have more := mul_le_mul_of_nonneg_right hl (show 0 ≤ 16384*(2:ℝ)^(3*r)*ε by positivity)
  unfold bound at more
  rw [add_mul b 3 r,pow_add] at hhi
  rw [show (4:ℝ)^r = 2^(2*r) by rw [pow_mul]; norm_num] at more
  rw [show 7*r = 3*r+2*r*2 by omega,pow_add,pow_mul (2:ℝ) (2*r)]
  linarith [show 0 ≤ (T:ℝ)*2^(3*r)*(2^(2*r))^2*ε^3 by positivity]


theorem cubic (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/2^32) :
    ∃ (b : ℕ) (g : Columns b 1 → Context b 1 → Bool),
      (Fintype.card (Columns b 1):ℝ) ≤ 5000*(bits ε)^3 ∧
      ∀ T : ℕ, 0 < T → ∀ L : Learner (Context b 1), universal g ε T L →
        1 ≤ 128*10^14*T*ε^3 := by
  obtain ⟨b,g,hg,h⟩ := tradeoff 1 (by decide) ε hp (by norm_num at hs ⊢; linarith)
  refine ⟨b,g,hg.trans ?_,?_⟩
  · have hL : 1 ≤ bits ε := by
      apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
      rw [one_mul]
      exact log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by norm_num at hs; linarith))
    norm_num
    linarith [one_le_pow₀ hL (n := 3)]
  intro T ht L hw
  have hh := h T ht L hw
  norm_num at hh ⊢
  linarith

/-- Uniform guarantee for a size budget, restricted to finite hard experiments.
A learner may be chosen separately for each family and context space. -/
def sufficient (ε : ℝ) (M T : ℕ) :=
  ∀ (X G : Type) [Fintype X] [Nonempty X] [Fintype G] (g : G → X → Bool),
    Fintype.card G ≤ M → ∃ L : Learner X, universal g ε T L

lemma largeCase (H : Type) [Fintype H] [Nonempty H] (ε : ℝ) (hp : 0 < ε)
    (hs : ε ≤ 1/32) (M T : ℕ) (ht : 0 < T) (h : sufficient ε M T)
    (heq : Fintype.card H = M) (hl : 1/ε ≤ log M) :
    log M / ε^2 ≤ 4100*T := by
  obtain ⟨L,hw⟩ := h _ _ (bit (H := H)) heq.le
  have he := manyGroups ε hp hs T ht L (fun i => hw _ (validHidden ε hp hs i))
  rw [heq] at he
  exact (div_le_iff₀ (by positivity)).mpr (removeLog hp hs ht hl he)

/-- Matching additive lower bound even with instance-dependent sizes. -/
theorem sharp (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/2^32)
    (M T : ℕ) (hm : 5000*(bits ε)^3 ≤ M) (ht : 0 < T) (h : sufficient ε M T) :
    1/ε^3 + log M / ε^2 ≤ 10^17*T := by
  obtain ⟨b,g,hg,hard⟩ := cubic ε hp hs
  have hcard : Fintype.card (Columns b 1) ≤ M := by exact_mod_cast hg.trans hm
  obtain ⟨L,hw⟩ := h _ _ g hcard
  have lower := hard T ht L hw
  have hc : 1/ε^3 ≤ 128*10^14*T := (div_le_iff₀ (by positivity)).mpr lower
  rcases le_total (log M) (1/ε) with hsmall|hlarge
  · have hh := div_le_div_of_nonneg_right hsmall (sq_nonneg ε)
    rw [show 1/ε/ε^2 = 1/ε^3 by field_simp; ring] at hh
    linarith only [hh,hc,show 0 ≤ (T:ℝ) by positivity]
  have hM : NeZero M := by rw [groupCount] at hcard; exact ⟨by omega⟩
  have hε : ε ≤ 1/32 := by norm_num at hs ⊢; linarith
  have hh := largeCase (Fin M) ε hp hε M T ht h (Fintype.card_fin _) hlarge
  linarith only [hh,hc,show 0 ≤ (T:ℝ) by positivity]
end Reciprocal
end MC
