import CriticalPilot
import CriticalGrid
noncomputable section
namespace MC.Critical
open Finset Real
open scoped Classical
variable {A E P I V G : Type} [Fintype A] [Fintype E] [Fintype I] [Fintype V] [Fintype G]

section
variable {δ : ℝ} (g : Game A E P δ) (η : ℝ) (d : Law A)
lemma guaranteeSix [Nonempty E] (hp : 0 < η) (hs : 2*η ≤ 1) (n : ℕ)
    (hn : 2 * log (6 * Fintype.card E) ≤ n * η^2)
    (good : List A → Prop)
    (suff : ∀ l : List A, l.length = n →
      (∀ e, pop g η d l e ≤ n * (δ + 6*η)) → good l) :
    failure d n good ≤ 1/6 := by
  classical
  let N : ℝ := Fintype.card E
  have hN : 0 < N := by unfold N; positivity
  let C := 6 * N * exp (n * (4*η^2))
  have hc : 0 < C := by unfold C; positivity
  apply le_of_mul_le_mul_left _ hc
  unfold failure
  rw [← iidMul]
  refine le_trans (b := iid d n (potential g η d)) ?_ ?_
  · apply iidMono
    intro l hl
    have hpos : ∀ e, 0 ≤ exp (η * (pop g η d l e - emp g η l e)) :=
      fun _ => (exp_pos _).le
    split
    · rw [mul_zero]
      exact sum_nonneg fun i _ => hpos i
    · rename_i h
      rw [mul_one]
      by_contra! hsmall
      apply h (suff l hl _)
      intro e
      have h₁ := (single_le_sum (f := fun i => exp (η * emp g η l i))
        (fun i _ => (exp_pos _).le) (mem_univ e)).trans (wealthBound g η hp.le hs l)
      rw [hl] at h₁
      have h₂ := (single_le_sum (fun i _ => hpos i) (mem_univ e)).trans hsmall.le
      have hx := mul_le_mul h₁ h₂ (hpos e) (by positivity)
      rw [← exp_add] at hx
      have hlog : exp (η * emp g η l e + η * (pop g η d l e - emp g η l e)) ≤
          exp (log N + n * (η*δ + η^2) + (log (6*N) + n * (4*η^2))) := by
        rw [exp_add (log N + _), exp_add (log N), exp_add (log (6*N)),
            exp_log hN, exp_log (by positivity)]
        exact hx
      have hy := exp_le_exp.mp hlog
      have hz := Real.log_le_log hN (show N ≤ 6*N by linarith)
      change 2 * log (6*N) ≤ _ at hn
      apply le_of_mul_le_mul_left _ hp
      linarith
  · refine (potentialBound g η d hp.le hs n).trans ?_
    unfold C N
    exact le_of_eq (by ring)
end
variable [Nonempty E]
def norm (w : E → ℝ) : Law E :=
  if hw : (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i then
    ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (hw.1 i) hw.2.le,
      by rw [← sum_div,div_self hw.2.ne']⟩
  else uniform E

lemma normSpec (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (f : E → ℝ) :
    (∑ i, w i)*avg (norm w) f = ∑ i, w i*f i := by
  rcases (sum_nonneg (s:=univ) (f:=w) (fun i _ => hw i)).eq_or_lt with h|h
  · rw [← h,zero_mul]
    symm
    apply sum_eq_zero
    intro i hi
    have hh := single_le_sum (f:=w) (fun j _ => hw j) hi
    rw [show w i = 0 by linarith [hw i],zero_mul]
  unfold norm avg
  rw [dif_pos ⟨hw,h⟩,mul_sum]
  exact sum_congr rfl fun i _ => by dsimp; field_simp

def centered (z : P → A → E → ℝ) (resp : Law E → P) (hb : ∀ p a e, |z p a e| ≤ 1) :
    Game A E (P × Law E) 0 where
  z p a i := (z p.1 a i - avg p.2 (z p.1 a))/2
  play w := (resp (norm w),norm w)
  bound p a i := by
    have ha := bounded p.2 _ (hb p.1 a)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_sub (z p.1 a i) (avg p.2 (z p.1 a)),hb p.1 a i]
  safe w hw a := by
    dsimp
    simp only [← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,normSpec w hw]
    simp

abbrev Test (G V : Type) := G × (V → Bool)
abbrev Rule (I V : Type) [Fintype V] := I → Law V

def coeff (x : G → Bool) (k : V) (e : Test G V) := if x e.1 then sign (e.2 k) else 0
def pay (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (p : Rule I V) (a : A) (e : Test G V) :=
  avg (p (c a)) fun k => coeff (x (c a)) k e * (v k-y a)

def score (w : Law (Test G V)) (k : V) (x : G → Bool) := avg w (coeff x k)

def marginal (w : Law (Test G V)) (g : G) :=
  ∑ e ∈ univ.filter (fun e => e.1 = g), w.p e

lemma scoreLipschitz (w : Law (Test G V)) (k : V) (x y : G → Bool) :
    score w k x - score w k y ≤ dist (marginal w) x y := by
  have he : dist (marginal w) x y =
      ∑ e, w.p e * (if x e.1 = y e.1 then 0 else 1) := by
    rw [← sum_fiberwise univ (fun e : Test G V => e.1)]
    apply sum_congr rfl
    intro g _
    have he' : (∑ e ∈ univ.filter (fun e : Test G V => e.1=g),
        w.p e * (if x e.1 = y e.1 then 0 else 1)) =
        marginal w g * (if x g = y g then 0 else 1) := by
      unfold marginal
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [he']; split <;> simp
  rw [he,score,score,← avgSub]
  apply mono
  intro e
  unfold coeff sign
  cases x e.1 <;> cases y e.1 <;> cases e.2 k <;> norm_num

omit [Fintype V] [Fintype G] in
lemma coeffBound (x : G → Bool) (k : V) (e : Test G V) : |coeff x k e| ≤ 1 := by
  unfold coeff sign
  split_ifs <;> norm_num

omit [Fintype A] [Fintype I] [Fintype G] in
lemma payBound (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (p : Rule I V) (a : A) (e : Test G V) : |pay c y x v p a e| ≤ 1 := by
  apply bounded
  intro k
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (coeffBound _ _ _)).trans
  exact abs_le.mpr ⟨by linarith [(hy a).2,(hv k).1], by linarith [(hy a).1,(hv k).2]⟩

lemma extension (a b p Y P H h u w : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ h)
    (hp : 0 ≤ p) (hy : 0 ≤ Y ∧ Y ≤ p) (hw : |w| ≤ 1) (hh : h ≤ H)
    (safe : ∀ z ∈ uncertain a H, u-z*w ≤ b) :
    p*u-Y*w ≤ P*b + risk p Y a P H := by
  have hc : p*b ≤ P*b+H*|p-P| := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (p-P)) hb.1,
      mul_le_mul_of_nonneg_left (hb.2.trans hh) (abs_nonneg (p-P))]
  unfold risk
  have hl := le_max_left (0:ℝ) (|a*p-Y|-p*H)
  have he := le_max_right (0:ℝ) (|a*p-Y|-p*H)
  rcases hp.eq_or_lt with hz|pos
  · have hy0 : Y=0 := by linarith [hy.1,hy.2]
    rw [← hz] at hc
    rw [← hz,hy0] at hl ⊢
    linarith
  let z := Y/p
  have hz : z*p = Y := div_mul_cancel₀ _ pos.ne'
  have hu : 0 ≤ z ∧ z ≤ 1 := ⟨div_nonneg hy.1 hp,(div_le_one pos).mpr hy.2⟩
  have h0 := hb.1.trans (hb.2.trans hh)
  have test (t : ℝ) (ht : t ∈ uncertain a H) :
      p*u-Y*w ≤ p*b + |t*p-Y| := by
    have hh' := mul_le_mul_of_nonneg_left (safe t ht) hp
    have he' : (t*p-Y)*w ≤ |t*p-Y| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw)
    linarith
  rcases lt_or_ge z (a-H) with h1|h1
  · have hh' := test (a-H) ⟨max_le (by linarith [hu.1]) le_rfl,
      le_min (by linarith [ha.2]) (by linarith)⟩
    rw [abs_of_nonneg (by linarith [mul_le_mul_of_nonneg_right h1.le hp] :
      0 ≤ (a-H)*p-Y)] at hh'
    linarith [le_abs_self (a*p-Y)]
  rcases lt_or_ge (a+H) z with h2|h2
  · have hh' := test (a+H) ⟨max_le (by linarith [ha.1]) (by linarith),
      le_min (by linarith [hu.2]) le_rfl⟩
    rw [abs_of_nonpos (by linarith [mul_le_mul_of_nonneg_right h2.le hp] :
      (a+H)*p-Y ≤ 0)] at hh'
    linarith [neg_le_abs (a*p-Y)]
  have hh' := test z ⟨max_le hu.1 h1,le_min hu.2 h2⟩
  rw [hz,sub_self,abs_zero] at hh'
  linarith

variable [DecidableEq I]
lemma mixBound (d : Law A) (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)
    (l : List A) (hn : 0 < l.length) (h H r : ℝ) (hh : h ≤ H)
    (hc : ∑ i, pilotCost d c y H i l ≤ r)
    (w : Law (Test G V)) (p : Rule I V) (b : I → ℝ)
    (hb : avg (freq c l hn) b ≤ 2*r) (bd : ∀ i, 0 ≤ b i ∧ b i ≤ h)
    (resp : ∀ i, ∀ z ∈ uncertain (estimate c y l i) H,
        avg (p i) (fun k => (v k-z)*score w k (x i)) ≤ b i) :
    avg d (fun a => avg w (pay c y x v p a)) ≤ 3*r := by
  let u := fun i => avg (p i) (fun k => v k * score w k (x i))
  let t := fun i => avg (p i) (fun k => score w k (x i))
  have aff (i : I) (z : ℝ) : avg (p i) (fun k => (v k-z)*score w k (x i)) =
      u i-z*t i := by
    simp only [u,t,sub_mul,avgSub,avgMul]
  have payeq (a : A) : avg w (pay c y x v p a) = u (c a)-y a*t (c a) := by
    rw [← aff]
    unfold pay avg score
    simp only [avg,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring
  have eq : avg d (fun a => avg w (pay c y x v p a)) =
      ∑ i, (avg d (MC.mass c i)*u i - avg d (part c y i)*t i) := by
    simp_rw [payeq]
    simp only [avg,sum_mul,← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single (c a)]
    · simp [part,MC.mass]; ring
    · intro i _ hi
      simp [part,MC.mass,Ne.symm hi]
    simp
  rw [eq]
  apply le_trans _ (show avg (freq c l hn) b + ∑ i, pilotCost d c y H i l ≤ 3*r by linarith)
  rw [avg,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨h0,h1,_⟩ := estimateSpec c y hy l i
  apply extension _ _ _ _ _ _ _ _ _ ⟨h0,h1⟩ (bd i) _ _ _ hh
  · intro z hz; rw [← aff]; exact resp i z hz
  · exact sum_nonneg fun a _ => mul_nonneg (d.pos a) (by simp [MC.mass,part]; split <;> norm_num)
  · constructor
    · exact sum_nonneg fun a _ => mul_nonneg (d.pos a) (by
        unfold part; split; exact (hy a).1; exact le_rfl)
    apply mono
    intro a; simp only [MC.mass,part]; split; exact (hy a).2; exact le_rfl
  exact bounded _ _ fun k => bounded _ _ (coeffBound _ _)

variable [Nonempty G] [Nonempty V]

def run (g : Game A (Test G V) (Rule I V × Law (Test G V)) 0) (η : ℝ) :
    List A → Rule I V
  | [] => fun _ => uniform V
  | _ :: l => fun i => blend (run g η l i) ((nextPlay g η l).1 i)
      l.length 1 (by positivity) (by norm_num) (by positivity)

def good (d : Law A) (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (p : Rule I V) (ε : ℝ) :=
  ∀ j, ∑ k, |avg d (fun a => if x (c a) j then (p (c a)).p k*(v k-y a) else 0)| ≤ ε

omit [DecidableEq I] [Nonempty G] [Nonempty V] [Fintype G] [Fintype I] in
lemma goodOfPay (d : Law A) (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (p : Rule I V) (ε : ℝ) (h : ∀ e, avg d (fun a => pay c y x v p a e) ≤ ε) :
    good d c y x v p ε := by
  intro j
  let f := fun k => avg d (fun a => if x (c a) j then (p (c a)).p k*(v k-y a) else 0)
  let s := fun k => decide (0 ≤ f k)
  apply le_trans _ (h (j,s))
  apply le_of_eq
  calc
    _ = ∑ k, sign (s k)*f k := by
      apply sum_congr rfl
      intro k _
      change |f k| = _
      by_cases hp : 0 ≤ f k
      · simp [sign,s,hp,abs_of_nonneg hp]
      simp [sign,s,hp,abs_of_neg (lt_of_not_ge hp)]
    _ = _ := by
      simp only [pay,f,avg,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro k _
      simp only [coeff]
      split <;> ring

omit [DecidableEq I] [Fintype I] in
theorem learn (d : Law A) (c : A → I) (y : A → ℝ) (x : I → G → Bool) (v : V → ℝ)
    (resp : Law (Test G V) → Rule I V)
    (hb : ∀ p a e, |pay c y x v p a e| ≤ 1) (r η : ℝ)
    (hs : ∀ w, avg d (fun a => avg w (pay c y x v (resp w) a)) ≤ 3*r)
    (hp : 0 < η) (he : 2*η ≤ 1) (n : ℕ) (hn : 0 < n)
    (size : 2*log (6*(Fintype.card (Test G V):ℝ)) ≤ n*η^2) :
    failure d n (fun l => good d c y x v
      (run (centered (pay c y x v) resp hb) η l) (3*r+12*η)) ≤ 1/6 := by
  let g := centered (pay c y x v) resp hb
  apply guaranteeSix g η d hp he n size
  intro l hl hh
  apply goodOfPay
  intro e
  have aux (m : List A) : (m.length:ℝ) * avg d (fun a => pay c y x v (run g η m) a e) ≤
      2*pop g η d m e + m.length*(3*r) := by
    induction m with
    | nil => simp [pop]
    | cons a m ih =>
      let w := norm (fun i => exp (η * emp g η m i))
      have hc : avg d (fun b => g.z (nextPlay g η m) b e) =
          (1/2)*(avg d (fun b => pay c y x v (resp w) b e) -
            avg d (fun b => avg w (pay c y x v (resp w) b))) := by
        rw [← avgSub,← avgMul]
        apply congrArg (avg d)
        funext b
        change (pay c y x v (resp w) b e - avg w (pay c y x v (resp w) b))/2 = (1/2:ℝ)*_
        ring
      have ha : ((a::m).length:ℝ)*avg d (fun b => pay c y x v (run g η (a::m)) b e) =
          (m.length:ℝ)*avg d (fun b => pay c y x v (run g η m) b e) +
          avg d (fun b => pay c y x v (resp w) b e) := by
        simp only [run,pay,atBlend,List.length_cons,Nat.cast_add,Nat.cast_one]
        change _ = _ + avg d (fun b => avg ((nextPlay g η m).1 (c b)) _)
        unfold avg
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro b _
        have hn' : (m.length:ℝ)+1 ≠ 0 := by positivity
        field_simp
        ring
      rw [ha]
      simp only [pop,hc,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [hs w]
  have haux := aux l
  rw [hl] at haux
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  change _ * avg d (fun a => pay c y x v (run g η l) a e) ≤ _
  linarith [hh e]
