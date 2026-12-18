import CriticalLower
namespace MC.Renewal

def scale : ℕ := 10^18
def radix : ℕ := 10^10
def rate : ℕ := 11383703571
def arity (a b : ℕ) := if 4 * min a b < a+b then 4 else 5
def mass : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => 4*scale / (a+b)^2
  | n+1, a, b =>
    if 100000000 < (a+b)^2*2^(18-n) then 4*scale / (a+b)^2 else
    let d := arity a b
    ((d-1)*scale / (a+b)^2 + mass n (a+b) b + mass n a (a+b)) *
      (scale*radix^d / rate^d) / scale

noncomputable section

def R := (rate : ℝ) / radix

lemma rp : 1 < R := by norm_num [R, rate, radix]

def value : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => 4 / ((a:ℝ)+b)^2
  | n+1, a, b =>
    if 100000000 < (a+b)^2*2^(18-n) then 4 / ((a:ℝ)+b)^2 else
    let d := arity a b
    ((↑(d-1 : ℕ) : ℝ) / ((a:ℝ)+b)^2 + value n (a+b) b + value n a (a+b)) / R^d

lemma trunc (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by positivity : 0 < (b:ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self a b

lemma baseRound (a b : ℕ) (ha : 0 < a) :
    ((4*scale / (a+b)^2 : ℕ):ℝ) ≤ 4 / ((a:ℝ)+b)^2 * scale := by
  apply (trunc _ _ (by positivity)).trans
  push_cast
  exact le_of_eq (by ring)

lemma rounding (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (mass n a b : ℝ) ≤ value n a b * scale := by
  induction n generalizing a b with
  | zero => exact baseRound a b ha
  | succ n ih =>
    have sp : 0 < scale := by norm_num [scale]
    have tp : 0 < rate := by norm_num [rate]
    have bp : 0 < radix := by norm_num [radix]
    let d := arity a b
    rw [mass,value]
    split
    · exact baseRound a b ha
    apply (trunc _ _ sp).trans
    push_cast
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (add_le_add (add_le_add (trunc _ ((a+b)^2) (by positivity))
        (ih (a+b) b (by omega) hb)) (ih a (a+b) ha (by omega)))
      (trunc _ (rate^d) (by positivity)) (by positivity) (by
        have h := ih (a+b) b (by omega) hb
        have g := ih a (a+b) ha (by omega)
        exact add_nonneg (add_nonneg (by positivity) ((Nat.cast_nonneg _).trans h))
          ((Nat.cast_nonneg _).trans g))) (by positivity : (0:ℝ) ≤ scale)).trans
    push_cast
    unfold R
    dsimp [d]
    apply le_of_eq
    have ns : (scale:ℝ) ≠ 0 := by positivity
    have na : (a:ℝ)+b ≠ 0 := by positivity
    have nt : (rate:ℝ) ≠ 0 := by positivity
    have nb : (radix:ℝ) ≠ 0 := by positivity
    rw [div_pow]
    field_simp [ns,na,nt,nb]
    ring_nf
set_option maxHeartbeats 0 in
theorem checkMass : scale < mass 19 1 1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem checkRate : radix^100000 * 2^18697 < rate^100000 := by decide +kernel

theorem surplus : 1 < value 19 1 1 := by
  have h := rounding 19 1 1 (by decide) (by decide)
  have e : (scale:ℝ) < mass 19 1 1 := by exact_mod_cast checkMass
  exact lt_of_mul_lt_mul_right (by rw [one_mul]; exact e.trans_le h)
    (Nat.cast_nonneg scale)
end
end MC.Renewal
