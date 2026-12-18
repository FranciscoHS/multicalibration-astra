import Critical

noncomputable section
namespace MC.Critical
open Finset
open scoped Classical
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

def freq (c : A → I) (l : List A) (hn : 0 < l.length) : Law I where
  p i := total (MC.mass c i) l / l.length
  pos i := by
    refine div_nonneg ?_ (by positivity)
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      rw [total]
      apply add_nonneg
      · cases l with
        | nil => simp [total]
        | cons => exact ih (by simp)
      simp [MC.mass,part]; split <;> norm_num
  total := by
    have hh : ∑ i, total (MC.mass c i) l = (l.length:ℝ) := by
      clear hn
      induction l with
      | nil => simp [total]
      | cons a l ih =>
        simp only [total,sum_add_distrib,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
        simp [MC.mass,part]
    rw [← sum_div,hh,div_self (by positivity)]

def risk (p Y a P H : ℝ) := max 0 (|a*p-Y|-p*H) + H*|p-P|

lemma risk_pos {p Y a P H : ℝ} (hh : 0 ≤ H) : 0 ≤ risk p Y a P H :=
  add_nonneg (le_max_left _ _) (mul_nonneg hh (abs_nonneg _))

lemma squareRisk {p Y a P H : ℝ} (hp : 0 ≤ p) (ha : |a| ≤ 1) (hh : 0 < H) :
    p*H*risk p Y a P H ≤ (a*P-Y)^2 + (P-p)^2 + p^2*H^4 := by
  have he : |a*p-Y| ≤ |a*P-Y|+|P-p| := by
    calc
      _ = |(a*P-Y)-a*(P-p)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by
        rw [abs_mul]
        linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (P-p))])
  have h1 : p*H*max 0 (|a*p-Y|-p*H) ≤ ((a*P-Y)^2+(P-p)^2)/2 := by
    rcases le_total (|a*p-Y|-p*H) 0 with h|h
    · rw [max_eq_left h]; nlinarith [sq_nonneg (a*P-Y),sq_nonneg (P-p)]
    rw [max_eq_right h]
    nlinarith [sq_nonneg (|a*P-Y|-p*H),sq_nonneg (|P-p|-p*H),
      sq_abs (a*P-Y),sq_abs (P-p),mul_le_mul_of_nonneg_left he (mul_nonneg hp hh.le)]
  unfold risk
  rw [abs_sub_comm p P]
  nlinarith [sq_nonneg (|P-p|-p*H^2),sq_abs (P-p),sq_nonneg (a*P-Y),sq_nonneg (p*H^2)]

variable (d : Law A) (c : A → I) (y : A → ℝ)
def pilotCost (H : ℝ) (i : I) (l : List A) :=
  risk (avg d (MC.mass c i)) (avg d (part c y i)) (estimate c y l i)
    (total (MC.mass c i) l / l.length) H

omit [Fintype I] in
lemma cellVar (i : I) (n : ℕ) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    iid d n (fun l => (err d (part c y i) l)^2) ≤ n * avg d (MC.mass c i) := by
  refine (variance d _ _).trans (mul_le_mul_of_nonneg_left (mono d ?_) (by positivity))
  intro a
  simp only [part,MC.mass]
  split
  · nlinarith [(hy a).1,(hy a).2]
  norm_num

omit [Fintype I] in
lemma cellPilot (H : ℝ) (hh : 0 < H) (i : I) (n : ℕ) (hn : 0 < n)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    iid d n (pilotCost d c y H i) ≤ 2/(n*H) + avg d (MC.mass c i)*H^3 := by
  let p := avg d (MC.mass c i)
  let Y := avg d (part c y i)
  have hp : 0 ≤ p := sum_nonneg fun a _ => mul_nonneg (d.pos a) (by
    simp only [MC.mass,part]; split <;> norm_num)
  have hN : (0:ℝ) < n := by positivity
  have main : (n:ℝ)^2 * (p*H) * iid d n (pilotCost d c y H i) ≤
      n*p + n*p + n^2*p^2*H^4 := by
    rw [← iidMul]
    refine le_trans (b := iid d n (fun l => (err d (part c y i) l)^2 +
      (err d (MC.mass c i) l)^2 + n^2*p^2*H^4)) ?_ ?_
    · apply iidMono
      intro l hl
      obtain ⟨h0,h1,he⟩ := estimateSpec c y hy l i
      let P := total (MC.mass c i) l / n
      let a := estimate c y l i
      have ha : |a| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
      have he1 : err d (part c y i) l = n*(a*P-Y) := by
        unfold err P a Y; rw [hl,← he]; field_simp
      have he2 : err d (MC.mass c i) l = n*(P-p) := by
        unfold err P p; rw [hl]; field_simp
      rw [he1,he2]
      unfold pilotCost
      rw [hl]
      change _ * risk p Y a P H ≤ _
      linarith [mul_le_mul_of_nonneg_left (squareRisk (P:=P) (Y:=Y) hp ha hh)
        (sq_nonneg (n:ℝ))]
    rw [iidAdd,iidAdd,iidConst]
    exact add_le_add (add_le_add (cellVar d c y i n hy) (cellVar d c (fun _ => 1) i n (fun _ => ⟨zero_le_one,le_rfl⟩))) le_rfl
  rcases hp.eq_or_lt with hz|hp'
  · have hy0 : 0 ≤ Y := sum_nonneg fun a _ => mul_nonneg (d.pos a) (by
      simp only [part]; split; exact (hy a).1; exact le_rfl)
    have hY : Y ≤ p := mono d fun a => by
      simp only [MC.mass,part]; split; exact (hy a).2; exact le_rfl
    have y0 : Y = 0 := by linarith
    have hvar : iid d n (fun l => (err d (MC.mass c i) l)^2) ≤ n*p :=
      cellVar d c (fun _ => 1) i n (fun _ => ⟨zero_le_one,le_rfl⟩)
    have hb : ∀ l : List A, l.length = n → pilotCost d c y H i l ≤
        H * (err d (MC.mass c i) l)^2 := by
      intro l hl
      change risk p Y _ _ H ≤ _
      rw [← hz,y0]
      have htot : total (MC.mass c i) l = 0 ∨ 1 ≤ total (MC.mass c i) l := by
        clear hl
        induction l with
        | nil => simp [total]
        | cons a l ih =>
          rw [total]
          simp only [MC.mass,part] at *
          split <;> rcases ih with h|h <;> first | left; linarith | right; linarith
      have he : err d (MC.mass c i) l = total (MC.mass c i) l := by
        change total _ _ - _ * p = _; rw [← hz]; ring
      rw [he]
      simp only [risk,mul_zero,zero_mul,sub_zero,abs_zero,max_self,zero_add,zero_sub,abs_neg,hl]
      apply mul_le_mul_of_nonneg_left _ hh.le
      rcases htot with h|h
      · simp [h]
      rw [abs_of_nonneg (by positivity)]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_self (by linarith) hn1).trans (by nlinarith)
    have h' := iidMono d n hb
    rw [iidMul] at h'
    change _ ≤ 2/((n:ℝ)*H)+p*H^3
    rw [← hz] at hvar ⊢
    exact (h'.trans (mul_le_mul_of_nonneg_left hvar hh.le)).trans (by
      rw [mul_zero,mul_zero,zero_mul,add_zero]; positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)< (n:ℝ)^2*(p*H) by positivity)
  apply main.trans
  change _ ≤ _ * (2/((n:ℝ)*H)+p*H^3)
  apply le_of_eq
  field_simp
  ring

theorem pilot (H r : ℝ) (hh : 0 < H) (hr : 0 < r) (n : ℕ) (hn : 0 < n)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)
    (size : (Fintype.card I:ℝ)*(2/(n*H))+H^3 ≤ r*(1/6)) :
    failure d n (fun l => ∑ i, pilotCost d c y H i l ≤ r) ≤ 1/6 := by
  apply le_of_mul_le_mul_left _ hr
  unfold failure
  rw [← iidMul]
  refine le_trans (b := iid d n (fun l => ∑ i, pilotCost d c y H i l)) ?_ ?_
  · apply iidMono
    intro l _
    split
    · rw [mul_zero]; exact sum_nonneg fun i _ => risk_pos hh.le
    rename_i h; rw [mul_one]; exact (lt_of_not_ge h).le
  rw [iidSum d n (pilotCost d c y H)]
  apply (sum_le_sum (fun i _ => cellPilot d c y H hh i n hn hy)).trans
  have he : ∑ i, avg d (MC.mass c i) = 1 := by
    unfold avg
    rw [sum_comm]
    simp [MC.mass,part,d.total]
  rw [sum_add_distrib,← sum_mul,he,one_mul,sum_const,nsmul_eq_mul,card_univ]
  exact size
