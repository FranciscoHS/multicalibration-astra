import Rates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace MC.Waves
open Real Finset
open scoped Classical
variable {m : ℕ}

def dist (k : Fin (m+1)) (i : Fin m) : ℝ := 2*((k.val:ℝ)-i.val)-1

lemma telescope (x : ℝ) (m : ℕ) :
    2 * sin x * ∑ j : Fin m, sin ((2*(j.val:ℝ)+1)*x) =
      1 - cos (2*m*x) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => sin ((2*(j:ℝ)+1)*x)),mul_sum]
  let f := fun j : ℕ => cos (2*j*x)
  calc
    _ = ∑ j ∈ range m, (f j - f (j+1)) := by
      apply sum_congr rfl
      intro j _
      unfold f
      push_cast
      rw [show 2*(j:ℝ)*x = (2*j+1)*x-x by ring,
          show 2*((j:ℝ)+1)*x = (2*j+1)*x+x by ring,cos_sub,cos_add]
      ring
    _ = _ := by rw [sum_range_sub']; simp [f]

def angle (j : Fin m) : ℝ := (2*j.val+1:ℝ)*π/(2*m)

def target (k : Fin (m+1)) (i : Fin m) :=
  (∑ j : Fin m, sin (dist k i * angle j)) / (2*m:ℝ)

/-- The midpoint sine sum has the required sign and inverse-distance margin. -/
lemma margin (k : Fin (m+1)) (i : Fin m) : 1 ≤ 4 * dist k i * target k i := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := i.isLt; omega)
  let d := dist k i
  let x := d*π/(2*m)
  let S := ∑ j : Fin m, sin (dist k i * angle j)
  have he : sin x * S = 1 := by
    have hh := telescope x m
    have eq (j : Fin m) : (2*(j.val:ℝ)+1)*x = dist k i * angle j := by
      unfold x d angle; ring
    simp_rw [eq] at hh
    rw [show 2*m*x = ((k.val:ℤ)-i.val : ℤ)*(2*π)-π by
          unfold x d dist; push_cast; field_simp; ring,
        cos_int_mul_two_pi_sub_pi] at hh
    unfold S
    linarith
  have hd : -2*(m:ℝ) < d ∧ d < 2*(m:ℝ) := by
    unfold d dist
    have hk : (k.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hi : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val,Nat.cast_nonneg (α := ℝ) i.val]
  have hx : -π < x ∧ x < π := by
    unfold x
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [hd.1,hd.2,pi_pos]
  have hxs : 1 ≤ x*S := by
    rcases lt_trichotomy x 0 with h|h|h
    · have hsin := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith)
      rw [sin_neg] at hsin
      have hs : S ≤ 0 := by
        apply le_of_mul_le_mul_left _ hsin; linarith
      have hh := sin_le (neg_pos.mpr h).le
      rw [sin_neg] at hh
      nlinarith
    · simp [h] at he
    have hsin := sin_pos_of_pos_of_lt_pi h hx.2
    have hs : 0 ≤ S := by
      apply le_of_mul_le_mul_left _ hsin; linarith
    nlinarith [sin_le h.le]
  unfold x at hxs
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hxs
  change 1 ≤ 4*d*(S/(2*m))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hs : 0 ≤ d*S := by
    apply nonneg_of_mul_nonneg_left _ pi_pos
    linarith
  nlinarith [mul_le_mul_of_nonneg_right pi_le_four hs]

variable {X : Type} [Fintype X]

def round (f : X → ℝ) (hf : ∀ i, |f i| ≤ 1) (i : X) : Law Bool where
  p a := if a then (1+f i)/2 else (1-f i)/2
  pos a := by split <;> linarith [abs_le.mp (hf i)]
  total := by simp [Fintype.sum_bool]; ring

variable [DecidableEq X]
def independent (d : X → Law Bool) : Law (X → Bool) where
  p s := ∏ i, (d i).p (s i)
  pos s := prod_nonneg fun i _ => (d i).pos _
  total := by rw [← Fintype.prod_sum (fun i => (d i).p)]; simp only [Law.total,prod_const_one]

lemma marginal (f : X → ℝ) (hf : ∀ i, |f i| ≤ 1) (i : X) :
    avg (independent (round f hf)) (fun s => sign (s i)) = f i := by
  let d := round f hf
  let g := fun j a => (d j).p a * (if j = i then sign a else 1)
  have eq (s : X → Bool) : (∏ j, g j (s j)) = (∏ j, (d j).p (s j)) * sign (s i) := by
    simp only [g,prod_mul_distrib]; simp
  have hh (j) : ∑ a, g j a = if j = i then f i else 1 := by
    by_cases h : j = i
    · subst j; simp [g,d,round,sign,Fintype.sum_bool]; ring
    simp only [g,h,if_false,mul_one,Law.total]
  have ht := Fintype.prod_sum g
  simp_rw [eq,hh] at ht
  simp at ht
  exact ht.symm


abbrev Trial (m : ℕ) := Fin m × Bool × (Fin m → Bool)

def feature (j : Fin m) (b : Bool) (i : Fin m) :=
  if b then cos (2*i.val*angle j) else sin (2*i.val*angle j)

def coef (k : Fin (m+1)) (j : Fin m) (b : Bool) :=
  if b then sin ((2*k.val-1)*angle j) else -cos ((2*k.val-1)*angle j)

def score (k : Fin (m+1)) (i : Fin m) (a : Trial m) :=
  coef k a.1 a.2.1 * sign (a.2.2 i)

lemma boundedCoef (k : Fin (m+1)) (j : Fin m) (b : Bool) : |coef k j b| ≤ 1 := by
  cases b <;> simp [coef,abs_cos_le_one,abs_sin_le_one]

def law (j : Fin m) (b : Bool) :=
  independent (round (feature j b) (by intro i; cases b <;> simp [feature,abs_cos_le_one,abs_sin_le_one]))

def sample (m : ℕ) [NeZero m] : Law (Trial m) where
  p a := 1/(2*m:ℝ) * (law a.1 a.2.1).p a.2.2
  pos a := mul_nonneg (by positivity) (Law.pos _ _)
  total := by
    have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,← mul_sum,Law.total,sum_const,card_univ,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp

lemma expected [NeZero m] (k : Fin (m+1)) (i : Fin m) :
    avg (sample m) (score k i) = target k i := by
  rw [avg,Fintype.sum_prod_type,target,div_eq_inv_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  have cond (b : Bool) : ∑ s, (sample m).p (j,b,s) * score k i (j,b,s) =
      1/(2*m:ℝ) * (coef k j b * feature j b i) := by
    simp only [sample,score,mul_assoc,← mul_sum]
    congr 1
    change avg (law j b) (fun s => coef k j b * sign (s i)) = _
    rw [avgMul]
    unfold law
    rw [marginal]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,cond,cond,← mul_add,one_div]
  unfold coef feature
  rw [show dist k i * angle j = (2*k.val-1)*angle j - 2*i.val*angle j by unfold dist; ring,sin_sub]
  simp only [if_true,Bool.false_eq_true,if_false]
  ring


def count (b r : ℕ) := 400*r*b^3
abbrev Col (b r : ℕ) := Fin (count b r) × Bool

variable {b r : ℕ}

def signal (a : Fin (count b r) → Trial m) (k : Fin (m+1)) (i : Fin m) :=
  (∑ j, score k i (a j)) / (count b r:ℝ)

lemma approx [NeZero m] (hb : 0 < b) (hr : 0 < r) (hm : m = 2^(b*r)) :
    ∃ a : Fin (count b r) → Trial m, ∀ k i,
      |signal a k i - target k i| ≤ 1/(2*b:ℝ) := by
  let η : ℝ := 1/(12*b)
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < η := by unfold η; positivity
  have hs : 2*η ≤ 1 := by
    unfold η
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  let E := Fin (m+1) × Fin m × Bool
  have hc : (Fintype.card E:ℝ) ≤ exp (count b r * (2*η^2)) := by
    have hu : (m:ℝ) ≤ exp ((b:ℝ)*r) := by
      rw [hm, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_mul,← mul_one ((↑(b*r:ℕ)):ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    have hl : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
    have hn : (Fintype.card E:ℝ) ≤ 4*(m:ℝ)^2 := by
      simp only [E,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      push_cast
      nlinarith
    have ht : 4*(m:ℝ)^2 ≤ exp 1 * exp 1 * (exp ((b:ℝ)*r))^2 := by
      have hh := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2)
        (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      gcongr
      linarith
    refine hn.trans (ht.trans ?_)
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    have he : (count b r:ℝ)*(2*η^2) = 50/9 * b * r := by
      unfold count η
      push_cast
      field_simp
      ring
    rw [he]
    nlinarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  let f := fun (e : E) (x : Trial m) => sign e.2.2 * score e.1 e.2.1 x
  have absSign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]
  have hf (e : E) (x : Trial m) : |f e x| ≤ 1 := by
    unfold f score
    rw [abs_mul,abs_mul,absSign,absSign,one_mul,mul_one]
    exact boundedCoef ..
  obtain ⟨a,ha⟩ := Digit.simultaneous (sample m) f hf η hp hs _ hc
  refine ⟨a,fun k i => ?_⟩
  have aux (s : Bool) := ha (k,i,s)
  simp only [f,avgMul,expected,← mul_sum] at aux
  have hpos : (0:ℝ) < count b r := by unfold count; positivity
  have hη : 6*η = 1/(2*b:ℝ) := by unfold η; ring
  have h := aux true
  have h' := aux false
  simp only [sign,if_true,Bool.false_eq_true,if_false,hη] at h h'
  rw [abs_le,signal]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hpos]
  linarith

def groups (a : Fin (count b r) → Trial m) (j : Col b r) (i : Fin m) :=
  decide ((a j.1).2.2 i = j.2)

def coefficients (a : Fin (count b r) → Trial m) (k : Fin (m+1)) (j : Col b r) :=
  coef k (a j.1).1 (a j.1).2.1 * sign j.2 / (count b r:ℝ)

lemma expansion (a : Fin (count b r) → Trial m) (k : Fin (m+1)) (i : Fin m) :
    (∑ j, if groups a j i then coefficients a k j else 0) = signal a k i := by
  rw [Fintype.sum_prod_type,signal,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j _
  simp [groups,coefficients,score,Fintype.sum_bool,div_eq_mul_inv]

lemma coeffBound (a : Fin (count b r) → Trial m) (k : Fin (m+1)) (j : Col b r) :
    |coefficients a k j| ≤ 1/(count b r:ℝ) := by
  rw [coefficients,abs_div,abs_of_nonneg (by positivity : 0 ≤ (count b r:ℝ)),abs_mul]
  have hh : |sign j.2| = 1 := by unfold sign; split <;> norm_num
  rw [hh,mul_one]
  exact div_le_div_of_nonneg_right (boundedCoef ..) (by positivity)
end MC.Waves
