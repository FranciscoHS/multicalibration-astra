import Large
import Mathlib.Order.PiLex

noncomputable section
namespace MC.Digit
open Finset Real
open scoped Classical

variable {A E : Type} [Fintype A] [Fintype E]

def copies (d : Law A) (R : ℕ) : Law (Fin R → A) where
  p a := ∏ i, d.p (a i)
  pos a := prod_nonneg fun i _ => d.pos _
  total := by rw [← Fintype.prod_sum (fun _ : Fin R => d.p)]; simp [d.total]

lemma factorize (d : Law A) (R : ℕ) (f : A → ℝ) :
    avg (copies d R) (fun a => exp (∑ i, f (a i))) = (avg d (fun x => exp (f x)))^R := by
  simp only [avg,copies,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin R => fun a => d.p a * exp (f a))]
  simp

lemma simultaneous (d : Law A) (f : E → A → ℝ) (hf : ∀ e a, |f e a| ≤ 1)
    (η : ℝ) (hp : 0 < η) (hs : 2*η ≤ 1) (R : ℕ)
    (hc : (Fintype.card E:ℝ) ≤ exp (R * (2*η^2))) :
    ∃ a : Fin R → A, ∀ e, R * avg d (f e) - ∑ i, f e (a i) ≤ R * (6*η) := by
  let F := fun e (a : Fin R → A) => exp (∑ i, η * (avg d (f e) - f e (a i)))
  have hb (e : E) : avg (copies d R) (F e) ≤ exp (R * (4*η^2)) := by
    unfold F
    rw [factorize d R (fun x => η * (avg d (f e) - f e x)),exp_nat_mul]
    apply pow_le_pow_left₀ _ (mgf d _ (hf e) hp.le hs)
    exact sum_nonneg fun a _ => mul_nonneg (d.pos _) (exp_pos _).le
  have hh : avg (copies d R) (fun a => ∑ e, F e a) ≤ exp (R * (6*η^2)) := by
    calc
      _ = ∑ e, avg (copies d R) (F e) := by simp only [avg,mul_sum]; rw [sum_comm]
      _ ≤ ∑ _e : E, exp (R * (4*η^2)) := sum_le_sum fun e _ => hb e
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans (le_of_eq ?_)
        rw [← exp_add]
        congr 1
        ring
  have hex : ∃ a, ∑ e, F e a ≤ exp (R * (6*η^2)) := by
    by_contra! h
    let D := copies d R
    obtain ⟨a,ha⟩ : ∃ a, 0 < D.p a := by
      by_contra! h'
      have := sum_nonpos (s := univ) (fun a _ => h' a)
      rw [D.total] at this
      norm_num at this
    have hz : avg D (fun _ => exp (R * (6*η^2))) < avg D (fun a => ∑ e, F e a) :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (D.pos i))
        ⟨a,mem_univ _,mul_lt_mul_of_pos_left (h a) ha⟩
    rw [const] at hz
    exact (not_lt.mpr hh) hz
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,fun e => ?_⟩
  have hx := (single_le_sum (f := fun i => F i a)
    (fun _ _ => (exp_pos _).le) (mem_univ e)).trans ha
  unfold F at hx
  rw [exp_le_exp,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
  apply le_of_mul_le_mul_left _ hp
  linarith

abbrev Word (b : ℕ) := Lex (Fin b → Bool)
abbrev Trial (b : ℕ) := Fin b × (Word b → Bool)
variable {b : ℕ}

def prefixAt (i : Fin b) (x : Word b) : Word b := toLex fun j => if j < i then x j else false
def bitVal (x : Bool) : ℝ := if x then 1 else 0
def trial (x y : Word b) (a : Trial b) :=
  sign (a.2 (prefixAt a.1 x)) * sign (a.2 (prefixAt a.1 y)) *
    (bitVal (y a.1) - bitVal (x a.1))

lemma trialBound (x y : Word b) (a : Trial b) : |trial x y a| ≤ 1 := by
  unfold trial sign bitVal
  split_ifs <;> norm_num

def sample [NeZero b] : Law (Trial b) where
  p a := (uniform _).p a.1 * (uniform _).p a.2
  pos _ := mul_nonneg ((uniform _).pos _) ((uniform _).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

lemma trialMean [NeZero b] (x y : Word b) (h : x < y) :
    avg sample (trial x y) = 1/(b:ℝ) := by
  obtain ⟨k,hk,hb⟩ : ∃ k, (∀ j, j < k → x j = y j) ∧ x k < y k := h
  have h0 : x k = false := by cases hh : x k <;> cases hj : y k <;> simp_all; exact absurd hb (by decide)
  have h1 : y k = true := by cases hh : y k <;> simp_all
  have eq : prefixAt k x = prefixAt k y := by
    apply congrArg toLex
    funext j
    split
    · exact hk _ ‹_›
    rfl
  have step (i : Fin b) : avg (uniform _) (fun r => trial x y (i,r)) =
      if i = k then 1 else 0 := by
    rcases lt_trichotomy i k with hi|rfl|hi
    · simp [trial,hk _ hi,hi.ne,const]
    · have he : (fun r => trial x y (i,r)) = fun _ => 1 := by
        funext r
        simp only [trial,eq,h0,h1,sign,bitVal]
        split <;> norm_num
      rw [he,const,if_pos rfl]
    have hn : prefixAt i y ≠ prefixAt i x := by
      intro e
      have hh := congrFun (congrArg ofLex e) k
      simp [prefixAt,hi,h0,h1] at hh
    let f := fun r => trial x y (i,r)
    have he : (fun r => f (flipAt (prefixAt i x) r)) = fun r => -1 * f r := by
      funext r
      have neg (u : Bool) : sign (!u) = -sign u := by cases u <;> norm_num [sign]
      simp only [f,trial,flipSelf,flipOther _ _ _ hn,neg]
      ring
    have hv : avg (uniform _) (fun r => f (flipAt (prefixAt i x) r)) = avg (uniform _) f :=
      (flipAt (prefixAt i x)).sum_comp (fun r => (uniform _).p r * f r)
    rw [he,avgMul] at hv
    rw [if_neg hi.ne']
    change avg (uniform _) f = 0
    linarith
  rw [avg,Fintype.sum_prod_type]
  simp only [sample,mul_assoc,← mul_sum]
  change ∑ i, (uniform (Fin b)).p i * avg (uniform _) (fun r => trial x y (i,r)) = _
  simp only [step]
  simp [uniform]

def R (b : ℕ) := 1024*b^3
abbrev Column (b : ℕ) := Fin (R b) × Bool × Bool

lemma trials [NeZero b] :
    ∃ a : Fin (R b) → Trial b, ∀ x y : Word b, x < y →
      1 ≤ (3*b/(2*R b : ℝ)) * ∑ i, trial x y (a i) ∧
      (3*b/(2*R b : ℝ)) * ∑ i, trial x y (a i) ≤ 2 := by
  let η : ℝ := 1/(32*b)
  have hp : (0:ℝ) < b := by exact_mod_cast (NeZero.pos b)
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (NeZero.pos b)
  have hr : (0:ℝ) < R b := by have := NeZero.pos b; unfold R; positivity
  have hs : 2*η ≤ 1 := by unfold η; field_simp; rw [div_le_iff₀ (by positivity)]; linarith
  have hc : (Fintype.card (Word b × Word b):ℝ) ≤ exp (R b * (2*η^2)) := by
    have eq : (R b:ℝ) * (2*η^2) = b * (1:ℝ) + b * (1:ℝ) := by
      unfold R η
      push_cast
      field_simp
      ring
    rw [eq,exp_add,exp_nat_mul]
    simp [Word,Fintype.card_fun]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) b
    simpa using mul_self_le_mul_self (by positivity) hh
  obtain ⟨a,ha⟩ := simultaneous sample (fun p : Word b × Word b => trial p.1 p.2)
    (fun p => trialBound _ _) η (by unfold η; positivity) hs (R b) hc
  refine ⟨a,?_⟩
  intro x y h
  have h1 := ha (x,y)
  have h2 := ha (y,x)
  have rev : trial y x = fun a => -1 * trial x y a := by
    funext z
    unfold trial
    ring
  dsimp only at h1 h2
  rw [rev,avgMul,← mul_sum,trialMean x y h] at h2
  rw [trialMean x y h] at h1
  unfold η at h1 h2
  field_simp at h1 h2
  rw [div_le_div_iff₀ hp (by positivity)] at h1 h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith [mul_pos hp hr]

structure Model (X J : Type) [LinearOrder X] [Fintype J] (B : ℝ) where
  group : J → X → Bool
  c : X → J → ℝ
  bound : J → ℝ
  env : ∀ y j, |c y j| ≤ bound j
  total : ∑ j, bound j ≤ B
  diag : ∀ x, (∑ j, if group j x then c x j else 0) = 0
  lt : ∀ x y, x < y → 1 ≤ (∑ j, if group j x then c y j else 0) ∧
    (∑ j, if group j x then c y j else 0) ≤ 2
  gt : ∀ x y, y < x → -2 ≤ (∑ j, if group j x then c y j else 0) ∧
    (∑ j, if group j x then c y j else 0) ≤ -1

def digitModel (b : ℕ) [NeZero b] : Model (Word b) (Column b) (6*b) := by
  let a := (trials (b := b)).choose
  have ha := (trials (b := b)).choose_spec
  let L : ℝ := 3*b/(2*R b)
  have hr : (0:ℝ) < R b := by have := NeZero.pos b; unfold R; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  let tag := fun (i : Fin (R b)) (x : Word b) =>
    ((a i).2 (prefixAt (a i).1 x),x (a i).1)
  let g := fun j : Column b => fun x => decide (tag j.1 x = j.2)
  let c := fun (y : Word b) (j : Column b) =>
    L * (sign j.2.1 * sign (tag j.1 y).1 * (bitVal (tag j.1 y).2 - bitVal j.2.2))
  have eq (x y : Word b) : (∑ j, if g j x then c y j else 0) =
      L * ∑ i, trial x y (a i) := by
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [g,c,tag,trial]
  refine ⟨g,c,fun _ => L,?_,?_,?_,?_,?_⟩
  · intro y j
    unfold c
    rw [abs_mul,abs_of_nonneg hl]
    apply mul_le_of_le_one_right hl
    unfold sign bitVal
    split_ifs <;> norm_num
  · rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,L]
    push_cast
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro x
    rw [eq]
    simp [trial]
  · intro x y h
    rw [eq]
    exact ha x y h
  intro x y h
  rw [eq]
  have rev : (∑ i, trial x y (a i)) = -∑ i, trial y x (a i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold trial
    ring
  rw [rev,mul_neg]
  exact ⟨neg_le_neg (ha y x h).2,neg_le_neg (ha y x h).1⟩

end MC.Digit
