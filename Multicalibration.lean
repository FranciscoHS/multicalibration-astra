import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace MC
open Real Finset
variable {A E X G : Type} [Fintype A] [Fintype E] [Fintype G]

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

def avg (d : Law A) (f : A → ℝ) := ∑ a, d.p a * f a

lemma mono (d : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg d f ≤ avg d g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (d.pos a)

lemma const (d : Law A) (c : ℝ) : avg d (fun _ => c) = c := by
  rw [avg, ← sum_mul, d.total, one_mul]

lemma bounded (d : Law A) (f : A → ℝ) (h : ∀ a, |f a| ≤ 1) :
    |avg d f| ≤ 1 := by
  rw [abs_le]
  exact ⟨(const d (-1)).symm.le.trans (mono d fun a => (abs_le.mp (h a)).1),
    (mono d (g := fun _ => 1) fun a => (abs_le.mp (h a)).2).trans (const d 1).le⟩

lemma expQuad {x r : ℝ} (h : |x| ≤ r) (hr : r ≤ 1) :
    exp x ≤ 1 + x + r^2 := by
  have t := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hr))).2
  nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) h]

lemma mgf (d : Law A) (f : A → ℝ) (h : ∀ a, |f a| ≤ 1)
    {η : ℝ} (hp : 0 ≤ η) (hs : 2*η ≤ 1) :
    avg d (fun a => exp (η * (avg d f - f a))) ≤ exp (4*η^2) := by
  calc
    _ ≤ avg d (fun a => 1 + η * (avg d f - f a) + (2*η)^2) := by
      apply mono
      intro a
      apply expQuad _ hs
      rw [abs_mul, abs_of_nonneg hp, mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ hp
      linarith [abs_sub (avg d f) (f a), bounded d f h, h a]
    _ = 4*η^2 + 1 := by
      simp only [avg, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
        ← mul_assoc, ← sum_mul, d.total]
      simp_rw [mul_assoc (d.p _) η, mul_left_comm (d.p _) η, ← mul_sum]
      ring
    _ ≤ _ := add_one_le_exp _

def iid (d : Law A) : ℕ → (List A → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => iid d n fun l => avg d fun a => f (a :: l)

lemma iidMono (d : Law A) (n : ℕ) {f g : List A → ℝ}
    (h : ∀ l, l.length = n → f l ≤ g l) : iid d n f ≤ iid d n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro l hl
    exact mono d fun a => h _ (by simp [hl])

lemma iidConst (d : Law A) (n : ℕ) (c : ℝ) : iid d n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iid, const, ih]

lemma iidMul (d : Law A) (n : ℕ) (c : ℝ) (f : List A → ℝ) :
    iid d n (fun l => c * f l) = c * iid d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iid, avg, mul_left_comm (d.p _) c, ← mul_sum, ih]

variable {P : Type}

structure Game (A E P : Type) [Fintype E] (δ : ℝ) where
  z : P → A → E → ℝ
  play : (E → ℝ) → P
  bound : ∀ q a e, |z q a e| ≤ 1
  safe : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∀ a,
    ∑ e, w e * z (play w) a e ≤ (∑ e, w e) * δ

variable {δ : ℝ} (g : Game A E P δ) (η : ℝ) (d : Law A)

def emp : List A → E → ℝ
  | [] => fun _ => 0
  | a :: l => fun e => emp l e + g.z (g.play (fun i => exp (η * emp l i))) a e

def nextPlay (l : List A) := g.play fun i => exp (η * emp g η l i)

def pop : List A → E → ℝ
  | [] => fun _ => 0
  | _ :: l => fun e => pop l e + avg d (fun a => g.z (nextPlay g η l) a e)

def wealth (l : List A) := ∑ e, exp (η * emp g η l e)

omit [Fintype A] in
lemma wealthBound (hp : 0 ≤ η) (hs : 2*η ≤ 1) (l : List A) :
    wealth g η l ≤ Fintype.card E * exp (l.length * (η*δ + η^2)) := by
  induction l with
  | nil => simp [wealth, emp]
  | cons a l ih =>
    let w := fun i => exp (η * emp g η l i)
    let z := g.z (nextPlay g η l) a
    have hw : ∀ i, 0 ≤ w i := fun _ => (exp_pos _).le
    have hz : ∑ i, w i * z i ≤ (∑ i, w i) * δ := g.safe w hw a
    have hn : 0 ≤ wealth g η l := sum_nonneg fun i _ => hw i
    calc
      _ = ∑ i, w i * exp (η * z i) := by
        simp only [wealth, emp, mul_add, exp_add, w, z, nextPlay]
      _ ≤ ∑ i, w i * (1 + η * z i + η^2) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (expQuad ?_ (by linarith)) (hw i)
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_of_le_one_right hp (g.bound _ _ _)
      _ = wealth g η l * (1 + η^2) + η * ∑ i, w i * z i := by
        change _ = (∑ i, w i) * _ + _
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ wealth g η l * (η*δ + η^2 + 1) := by
        change _ + _ ≤ (∑ i, w i) * _
        change (∑ i, w i) * _ + _ ≤ _
        linarith [mul_le_mul_of_nonneg_left hz hp]
      _ ≤ wealth g η l * exp (η*δ + η^2) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) hn
      _ ≤ _ := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add (↑l.length * _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (exp_pos _).le

def potential (l : List A) :=
  ∑ e, exp (η * (pop g η d l e - emp g η l e))

lemma drift (hp : 0 ≤ η) (hs : 2*η ≤ 1) (l : List A) :
    avg d (fun a => potential g η d (a :: l)) ≤ exp (4*η^2) * potential g η d l := by
  unfold avg potential
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  let f := fun a => g.z (nextPlay g η l) a e
  let c := exp (η * (pop g η d l e - emp g η l e))
  calc
    _ = avg d (fun a => exp (η * (avg d f - f a))) * c := by
      rw [avg, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_assoc, show c = _ from rfl, ← exp_add]
      congr 2
      change η * (pop g η d l e + avg d f - (emp g η l e + f a)) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mgf d f (fun a => g.bound _ a e) hp hs) (exp_pos _).le

lemma potentialBound (hp : 0 ≤ η) (hs : 2*η ≤ 1) (n : ℕ) :
    iid d n (potential g η d) ≤ Fintype.card E * exp (n * (4*η^2)) := by
  induction n with
  | zero => simp [iid, potential, pop, emp]
  | succ n ih =>
    rw [iid]
    refine (iidMono d n (fun l _ => drift g η d hp hs l)).trans ?_
    rw [iidMul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add, ← mul_assoc,
      mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right ih (exp_pos _).le

def failure (d : Law A) (n : ℕ) (good : List A → Prop) : ℝ := by
  classical
  exact iid d n fun l => if good l then 0 else 1

lemma guarantee [Nonempty E] (hp : 0 < η) (hs : 2*η ≤ 1) (n : ℕ)
    (hn : 2 * log (3 * Fintype.card E) ≤ n * η^2)
    (good : List A → Prop)
    (suff : ∀ l : List A, l.length = n →
      (∀ e, pop g η d l e ≤ n * (δ + 6*η)) → good l) :
    failure d n good ≤ 1/3 := by
  classical
  let N : ℝ := Fintype.card E
  have hN : 0 < N := by unfold N; positivity
  let C := 3 * N * exp (n * (4*η^2))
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
          exp (log N + n * (η*δ + η^2) + (log (3*N) + n * (4*η^2))) := by
        rw [exp_add (log N + _), exp_add (log N), exp_add (log (3*N)),
            exp_log hN, exp_log (by positivity)]
        exact hx
      have hy := exp_le_exp.mp hlog
      have hz := Real.log_le_log hN (show N ≤ 3*N by linarith)
      change 2 * log (3*N) ≤ _ at hn
      apply le_of_mul_le_mul_left _ hp
      linarith
  · refine (potentialBound g η d hp.le hs n).trans ?_
    unfold C N
    exact le_of_eq (by ring)

abbrev Grid (K : ℕ) := Fin (K+1)
variable {K : ℕ}

def value (i : Grid K) : ℝ := i.val / (K : ℝ)

lemma unitValue (hk : 0 < K) (i : Grid K) : 0 ≤ value i ∧ value i ≤ 1 := by
  unfold value
  refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < K)).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

def point (i : Grid K) : Law (Grid K) where
  p j := if i = j then 1 else 0
  pos j := by split <;> norm_num
  total := by simp

lemma atPoint (i : Grid K) (f : Grid K → ℝ) : avg (point i) f = f i := by
  simp [avg, point]

def blend (p q : Law A) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a+b) : Law A where
  p i := (a*p.p i + b*q.p i)/(a+b)
  pos i := div_nonneg (add_nonneg (mul_nonneg ha (p.pos i)) (mul_nonneg hb (q.pos i))) ht.le
  total := by simp only [div_eq_mul_inv, ← sum_mul]; rw [← div_eq_mul_inv, sum_add_distrib, ← mul_sum, ← mul_sum, p.total, q.total,
    mul_one, mul_one, div_self ht.ne']

lemma atBlend (p q : Law A) (a b : ℝ) (ha hb ht) (f : A → ℝ) :
    avg (blend p q a b ha hb ht) f = (a*avg p f + b*avg q f)/(a+b) := by
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i _ => by simp only [blend, div_eq_mul_inv]; ring

/-- Scan from the right, stopping at the first negative predecessor.
The counter records comparisons of scores against zero. -/
def scan (s : Grid K → ℝ) : (j : ℕ) → j ≤ K → Law (Grid K) × ℕ
  | 0, _ => (point 0, 0)
  | j+1, h =>
    let i : Grid K := ⟨j, by omega⟩
    let r : Grid K := ⟨j+1, by omega⟩
    if hi : s i < 0 then
      if hr : 0 ≤ s r then
        (blend (point i) (point r) _ _ hr (neg_pos.mpr hi).le
          (add_pos_of_nonneg_of_pos hr (neg_pos.mpr hi)), 2)
      else (point r, 2)
    else
      let q := scan s j (by omega)
      (q.1,q.2+1)

def respond (s : Grid K → ℝ) : Law (Grid K) × ℕ :=
  if s (Fin.last K) ≤ 0 then (point (Fin.last K),1)
  else
    let q := scan s K le_rfl
    (q.1,q.2+1)

lemma scanCost (s : Grid K → ℝ) (j : ℕ) (h : j ≤ K) :
    (scan s j h).2 ≤ j+1 := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [scan]
    specialize ih (by omega)
    dsimp only
    split_ifs <;> simp only <;> omega

theorem responseCost (s : Grid K → ℝ) : (respond s).2 ≤ K+2 := by
  have := scanCost s K le_rfl
  unfold respond
  split <;> dsimp only <;> omega

lemma scanSafe (s : Grid K → ℝ) (W : ℝ) (hw : 0 ≤ W)
    (lo : ∀ i, -s i ≤ W) (j : ℕ) (h : j ≤ K)
    (hr : 0 ≤ s ⟨j,by omega⟩) (y : ℝ) (hy : 0 ≤ y) :
    avg (scan s j h).1 (fun i => s i * (value i - y)) ≤ W * (1 / (K:ℝ)) := by
  induction j with
  | zero =>
    rw [scan,atPoint]
    exact (mul_nonpos_of_nonneg_of_nonpos hr (by simp [value,hy])).trans (by positivity)
  | succ j ih =>
    let i : Grid K := ⟨j, by omega⟩
    let r : Grid K := ⟨j+1, by omega⟩
    change 0 ≤ s r at hr
    by_cases hi : s i < 0
    · rw [scan]
      dsimp only
      rw [dif_pos hi,dif_pos hr,atBlend,atPoint,atPoint,
        div_le_iff₀ (add_pos_of_nonneg_of_pos hr (neg_pos.mpr hi))]
      have hv : value r = value i + 1/(K:ℝ) := by simp [value,i,r,add_div]
      rw [hv]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_refl (s r)) (lo i) (neg_pos.mpr hi).le hr)
        (by positivity : (0:ℝ) ≤ 1/K)
      nlinarith only [hh, mul_nonneg (mul_nonneg (neg_pos.mpr hi).le hw)
        (by positivity : (0:ℝ) ≤ 1/K)]
    rw [scan]
    dsimp only
    rw [dif_neg hi]
    exact ih (by omega) (le_of_not_gt hi)

lemma response (hk : 0 < K) (s : Grid K → ℝ) (W : ℝ) (hw : 0 ≤ W)
    (lo : ∀ i, -s i ≤ W) (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1) :
    avg (respond s).1 (fun i => s i * (value i - y)) ≤ W * (1 / (K:ℝ)) := by
  unfold respond
  split
  · rename_i hr
    rw [atPoint]
    have hv : value (Fin.last K) = 1 := div_self (by positivity : (K:ℝ) ≠ 0)
    exact (mul_nonpos_of_nonpos_of_nonneg hr (by rw [hv]; linarith)).trans (by positivity)
  rename_i hr
  exact scanSafe s W hw lo K le_rfl (lt_of_not_ge hr).le y hy

abbrev Expert (G : Type) (K : ℕ) := G × (Grid K → Bool)
abbrev Policy (X : Type) (K : ℕ) := X → Law (Grid K)

def sign (b : Bool) : ℝ := if b then 1 else -1
variable (group : G → X → Bool) (x : A → X) (y : A → ℝ)

def coeff (u : X) (i : Grid K) (e : Expert G K) : ℝ :=
  if group e.1 u then sign (e.2 i) else 0

def payoff (q : Policy X K) (a : A) (e : Expert G K) :=
  avg (q (x a)) fun i => coeff group (x a) i e * (value i - y a)

def score (w : Expert G K → ℝ) (u : X) (i : Grid K) :=
  ∑ e, w e * coeff group u i e

lemma scoreBound (w : Expert G K → ℝ) (hw : ∀ e, 0 ≤ w e) (u : X) (i : Grid K) :
    -score group w u i ≤ ∑ e, w e := by
  rw [score, ← sum_neg_distrib]
  apply sum_le_sum
  intro e _
  have := hw e
  unfold coeff sign
  split_ifs <;> linarith

open scoped Classical in
def game (hk : 0 < K) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    Game A (Expert G K) (Policy X K) (1 / (K:ℝ)) where
  z := payoff group x y
  play w u := (respond (score group w u)).1
  bound q a e := by
    apply bounded
    intro i
    have := unitValue hk i
    have := hy a
    unfold coeff sign
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  safe w hw a := by
    refine le_trans (le_of_eq ?_) (response hk (score group w (x a)) _
      (sum_nonneg fun e _ => hw e) (scoreBound group w hw (x a))
      (y a) (hy a).1 (hy a).2)
    simp only [payoff, avg, score, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def train (g : Game A (Expert G K) (Policy X K) δ) (η : ℝ) :
    List A → Policy X K
  | [] => fun _ => point 0
  | _ :: l => fun u => blend (train g η l u) (nextPlay g η l u)
      l.length 1 (by positivity) (by norm_num) (by positivity)

variable (hk : 0 < K) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)

lemma mixture (l : List A) (e : Expert G K) :
    pop (game group x y hk hy) η d l e = l.length *
      avg d (fun a => payoff group x y (train (game group x y hk hy) η l) a e) := by
  induction l with
  | nil => simp [pop]
  | cons a l ih =>
    simp only [pop, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [game, train, payoff, atBlend]
    unfold avg
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro b _
    have hp : (l.length : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

def bias (q : Policy X K) (j : G) (i : Grid K) :=
  avg d fun a => if group j (x a) then (q (x a)).p i * (value i - y a) else 0

def calibrated (q : Policy X K) (ε : ℝ) :=
  ∀ j, ∑ i, |bias d group x y q j i| ≤ ε

omit [Fintype G] in
lemma signs (q : Policy X K) (j : G) :
    ∃ e : Expert G K, ∑ i, |bias d group x y q j i| =
      avg d (fun a => payoff group x y q a e) := by
  let s := fun i => decide (0 ≤ bias d group x y q j i)
  refine ⟨(j,s), ?_⟩
  calc
    _ = ∑ i, sign (s i) * bias d group x y q j i := by
      apply sum_congr rfl
      intro i _
      by_cases h : 0 ≤ bias d group x y q j i
      · simp [sign,s,h,abs_of_nonneg h]
      simp [sign,s,h,abs_of_neg (lt_of_not_ge h)]
    _ = _ := by
      simp only [payoff, bias, avg, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro i _
      simp only [coeff]
      split <;> ring

theorem sampleBound [Nonempty G] (ε : ℝ) (hp : 0 < η) (hs : 2*η ≤ 1)
    (he : 1 / (K:ℝ) + 6*η ≤ ε) (n : ℕ) (hn : 0 < n)
    (hsize : 2 * log (3 * (Fintype.card G : ℝ) * 2^(K+1)) ≤ n * η^2) :
    failure d n (fun l =>
      calibrated d group x y (train (game group x y hk hy) η l) ε) ≤ 1/3 := by
  apply guarantee (game group x y hk hy) η d hp hs n
  · simp only [Expert, Grid, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    exact hsize
  intro l hl hall j
  obtain ⟨e,heq⟩ := signs d group x y (train (game group x y hk hy) η l) j
  rw [heq]
  have h := hall e
  rw [mixture, hl] at h
  exact (le_of_mul_le_mul_left h (by positivity : (0:ℝ) < n)).trans he

include hy in
/-- One distribution-independent learner works for every finite source law.
The sample list is processed from tail to head. -/
theorem additive [Nonempty G] (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1) (n : ℕ)
    (hn : 0 < n)
    (hsize : 288 * (log (3 * (Fintype.card G : ℝ)) + (2/ε + 2)*log 2) / ε^2 ≤ n) :
    ∃ learn : List A → Policy X ⌈2/ε⌉₊, ∀ D : Law A,
      failure D n (fun l => calibrated D group x y (learn l) ε) ≤ 1/3 := by
  let k := ⌈2/ε⌉₊
  have hlo : 2/ε ≤ (k:ℝ) := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2/ε) hlo)
  refine ⟨train (game group x y hk hy) (ε/12), fun D => ?_⟩
  apply sampleBound (ε/12) D group x y hk hy ε (by positivity) (by linarith) _ n hn
  · rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_add, Nat.cast_one]
    have hu : (k:ℝ) < 2/ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlog := mul_le_mul_of_nonneg_right (show (k:ℝ)+1 ≤ 2/ε+2 by linarith)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have ht := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hsize
    linarith
  · have h := (div_le_iff₀ hp).mp hlo
    have hu : 1/(k:ℝ) ≤ ε/2 := (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr (by linarith)
    linarith
end MC
