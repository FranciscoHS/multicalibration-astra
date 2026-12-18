import CriticalRate

noncomputable section
namespace MC.Critical
open MeasureTheory

lemma packPower (N t k : ℕ) (h : 4*(2^k)*t ≤ N) :
    2^(k*t) ≤ (N/2).choose t := by
  have hp : 0 < 2^k := by positivity
  have hm : 2^k*t ≤ N/2+1-t := by
    have := Nat.mul_le_mul_right t hp
    rw [mul_assoc] at h
    omega
  have he := (Nat.pow_le_pow_left hm t).trans (Nat.pow_sub_le_descFactorial (N/2) t)
  rw [mul_pow,← pow_mul,Nat.descFactorial_eq_factorial_mul_choose] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.factorial_le_pow t)).trans he

/-- N = l+d. Take b at least d plus the number of bits in N plus four.
A larger k gives fewer flips and a smaller sample count. -/
theorem dyadicWindow {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G] [Nonempty G]
    (l d N b k t n : ℕ) (ng : Fintype.card G = N) (hn : N = l+d)
    (hb : 16*2^d*N ≤ 2^b) (hl : 4*b ≤ l)
    (ht : 0 < t) (htn : 100*t ≤ N) (hm : 4*2^k*t ≤ N)
    (hk : 3*b ≤ k*t)
    (size : 100000000*t*((2:ℝ)^l)^3 ≤ n*(N:ℝ)) :
    populationRate Ω G (1/(2:ℝ)^l) n := by
  let U := (N:ℝ)/(100*t)
  let Z := (2:ℝ)^d*U
  have nt : (0:ℝ) < t := by positivity
  have nN : 0 < N := by omega
  have hn' : (100:ℝ)*t ≤ N := by exact_mod_cast htn
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 ≤ U := (one_le_div (by positivity : 0 < 100*(t:ℝ))).mpr hn'
  have hu' : U ≤ N := div_le_self (by positivity) (by linarith)
  have hue : 0 < U := by linarith
  have hz : U ≤ Z := le_mul_of_one_le_left hue.le (one_le_pow₀ (by norm_num))
  have hz' : 16*Z ≤ (2:ℝ)^b := by
    have hh : (16:ℝ)*2^d*N ≤ (2:ℝ)^b := by exact_mod_cast hb
    unfold Z
    linarith [mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ 2^d by positivity)]
  have he : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
  have hp : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hb' : (16:ℝ)*2^d*N ≤ (2:ℝ)^b := by exact_mod_cast hb
  have hu2 : (N:ℝ) ≤ 2^b := by nlinarith
  apply windowPopulation N t n ((2:ℝ)^l) U Z ng nN (by omega) hu hz he
  · rw [hn,pow_add]; unfold Z; ring
  · have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show b*2 ≤ l by omega)
    rw [pow_mul] at hh
    exact (mul_le_mul hu2 (hu'.trans hu2) hue.le (by positivity)).trans (by rw [← sq]; exact hh)
  · have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show b*3 ≤ l*2 by omega)
    rw [pow_mul,pow_mul] at hh
    have hu3 := pow_le_pow_left₀ (show 0 ≤ 16*Z by linarith) hz' 3
    linarith [show 0 ≤ Z^3 by unfold Z; positivity]
  · unfold U
    field_simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hh : (2:ℝ)^(b*3) ≤ ((N/2).choose t:ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show b*3 ≤ k*t by omega)).trans (packPower N t k hm)
    rw [pow_mul] at hh
    have hu3 := pow_le_pow_left₀ (show 0 ≤ 16*Z by linarith) hz' 3
    linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg Z),show 0 ≤ Z^3 by unfold Z; positivity]
  unfold U
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem windowChoice {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G] [Nonempty G]
    (l d N b k n : ℕ) (ng : Fintype.card G = N) (hn : N = l+d)
    (hb : 16*2^d*N ≤ 2^b) (hl : 4*b ≤ l)
    (hkp : 0 < k) (hkb : k ≤ b) (hm : 400*2^k*b ≤ N)
    (size : 400000000*b*((2:ℝ)^l)^3 ≤ n*(N:ℝ)*k) :
    populationRate Ω G (1/(2:ℝ)^l) n := by
  let t := 3*b/k+1
  have ht : 0 < t := Nat.succ_pos _
  have ht' : k*t ≤ 4*b := by
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le (3*b) k
    omega
  have htb : t ≤ 4*b := by
    have := Nat.mul_le_mul_right t hkp
    omega
  have hp : 0 < 2^k := by positivity
  have htn : 100*t ≤ N := by
    have := Nat.mul_le_mul_right b hp
    rw [mul_assoc] at hm
    omega
  apply dyadicWindow l d N b k t n ng hn hb hl ht htn
  · have := Nat.mul_le_mul_left (2^k) htb
    nlinarith
  · have he := Nat.mod_add_div (3*b) k
    have hh := Nat.mod_lt (3*b) hkp
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<k by positivity)
  have he : (k:ℝ)*t ≤ 4*b := by exact_mod_cast ht'
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ ((2:ℝ)^l)^3 by positivity)]
