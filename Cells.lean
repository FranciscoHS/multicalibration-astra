import Multicalibration

noncomputable section
namespace MC
open Finset
variable {A C G : Type} [Fintype A] [Fintype C] [Fintype G] (d : Law A)

lemma avgAdd (f g : A → ℝ) :
    avg d (fun a => f a + g a) = avg d f + avg d g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avgSub (f g : A → ℝ) :
    avg d (fun a => f a - g a) = avg d f - avg d g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avgMul (t : ℝ) (f : A → ℝ) :
    avg d (fun a => t * f a) = t * avg d f := by
  simp only [avg, mul_left_comm (d.p _) t, ← mul_sum]

lemma iidAdd (n : ℕ) (f g : List A → ℝ) :
    iid d n (fun l => f l + g l) = iid d n f + iid d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iid, avgAdd, ih]

lemma iidSum (n : ℕ) (f : C → List A → ℝ) :
    iid d n (fun l => ∑ i, f i l) = ∑ i, iid d n (f i) := by
  classical
  generalize (univ : Finset C) = s
  induction s using Finset.induction_on with
  | empty => simp [iidConst]
  | insert i s hi ih => simp only [sum_insert hi, iidAdd, ih]

def total (f : A → ℝ) : List A → ℝ
  | [] => 0
  | a :: l => total f l + f a

def err (f : A → ℝ) (l : List A) := total f l - l.length * avg d f

lemma variance (f : A → ℝ) (n : ℕ) :
    iid d n (fun l => (err d f l)^2) ≤ n * avg d (fun a => f a ^ 2) := by
  induction n with
  | zero => simp [iid,err,total]
  | succ n ih =>
    rw [iid]
    refine le_trans (b := iid d n (fun l => (err d f l)^2 + avg d (fun a => f a ^ 2))) ?_ ?_
    · apply iidMono
      intro l _
      have h : (fun a => err d f (a :: l)^2) = fun a =>
          (err d f l - avg d f)^2 + (2 * (err d f l - avg d f)) * f a + f a ^ 2 := by
        funext a
        simp only [err,total,List.length_cons,Nat.cast_add,Nat.cast_one]
        ring
      rw [h, avgAdd, avgAdd, const, avgMul]
      nlinarith [sq_nonneg (avg d f)]
    · rw [iidAdd, iidConst, Nat.cast_add, Nat.cast_one]
      linarith

def part [DecidableEq C] (c : A → C) (y : A → ℝ) (i : C) (a : A) :=
  if c a = i then y a else 0

variable [DecidableEq C] (c : A → C) (y : A → ℝ)

def deviation (l : List A) := ∑ i, |err d (part c y i) l|

lemma deviationBound (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (n : ℕ) (t : ℝ) (_ht : 0 < t) :
    2*t * iid d n (deviation d c y) ≤ n + Fintype.card C * t^2 := by
  have h : ∑ i, avg d (fun a => part c y i a ^ 2) ≤ 1 := by
    unfold avg
    rw [sum_comm]
    refine le_trans (b := ∑ a, d.p a) ?_ d.total.le
    apply sum_le_sum
    intro a _
    rw [← mul_sum]
    apply mul_le_of_le_one_right (d.pos a)
    simp [part,ite_pow]
    rw [abs_of_nonneg (hy a).1]; exact (hy a).2
  unfold deviation
  rw [iidSum d n (fun i l => |err d (part c y i) l|), mul_sum]
  calc
    _ ≤ ∑ i, ((n:ℝ) * avg d (fun a => part c y i a ^ 2) + t^2) := by
      apply sum_le_sum
      intro i _
      rw [← iidMul]
      refine le_trans (b := iid d n (fun l => err d (part c y i) l ^ 2 + t^2)) ?_ ?_
      · apply iidMono
        intro l _
        have hh := sq_nonneg (|err d (part c y i) l| - t)
        nlinarith [sq_abs (err d (part c y i) l)]
      rw [iidAdd, iidConst]
      exact add_le_add_right (variance d _ n) _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      gcongr
      exact mul_le_of_le_one_right (by positivity) h

def mass (c : A → C) := part c (fun _ => 1)

def estimate (l : List A) (i : C) := total (part c y i) l / total (mass c i) l

omit [Fintype A] [Fintype C] in
lemma estimateSpec (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (l : List A) (i : C) :
    0 ≤ estimate c y l i ∧ estimate c y l i ≤ 1 ∧
    estimate c y l i * total (mass c i) l = total (part c y i) l := by
  have hb : 0 ≤ total (part c y i) l ∧ total (part c y i) l ≤ total (mass c i) l := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      simp only [total,mass,part] at *
      split <;> constructor <;> linarith [(hy a).1,(hy a).2]
  unfold estimate
  rcases (hb.1.trans hb.2).eq_or_lt with h|h
  · have hz : total (part c y i) l = 0 := by linarith
    simp [hz]
  exact ⟨div_nonneg hb.1 h.le, (div_le_one h).mpr hb.2, div_mul_cancel₀ _ h.ne'⟩

/-- All signed tests on cells, including any group times any sign of its prediction. -/
def cellGood (q : C → ℝ) (ε : ℝ) :=
  ∀ s : C → ℝ, (∀ i, |s i| ≤ 1) →
    avg d (fun a => s (c a) * (q (c a) - y a)) ≤ ε

lemma cellTest (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (l : List A) (ε : ℝ)
    (hn : 0 < l.length)
    (h : deviation d c (fun _ => 1) l + deviation d c y l ≤ l.length * ε) :
    cellGood d c y (estimate c y l) ε := by
  intro s hs
  let q := estimate c y l
  have heq : avg d (fun a => s (c a) * (q (c a) - y a)) =
      ∑ i, s i * (q i * avg d (mass c i) - avg d (part c y i)) := by
    simp only [← avgMul, ← avgSub]
    unfold avg
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single (c a)]
    · simp [part,mass]
    · intro i _ hi
      simp [part,mass,Ne.symm hi]
    · simp
  rw [heq]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < l.length)
  refine le_trans ?_ h
  rw [mul_sum, deviation, deviation, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨h0,h1,he⟩ := estimateSpec c y hy l i
  change q i * _ = _ at he
  have hq : |q i| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have id : (l.length:ℝ) * (s i * (q i * avg d (mass c i) - avg d (part c y i))) =
      s i * (err d (part c y i) l - q i * err d (mass c i) l) := by
    unfold err
    rw [← he]
    ring
  rw [id]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hs i)).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_comm]
  exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hq) _

theorem cellBound (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (ε : ℝ) (hp : 0 < ε)
    (n : ℕ) (hn : 0 < n) (hb : 36 * Fintype.card C ≤ (n:ℝ) * ε^2) :
    failure d n (fun l => cellGood d c y (estimate c y l) ε) ≤ 1/3 := by
  classical
  have ht : (0:ℝ) < 6/ε := by positivity
  have hu : (Fintype.card C:ℝ)*(6/ε)^2 ≤ n := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ε^2)]
    linarith
  have h1 := deviationBound d c y hy n _ ht
  have h2 := deviationBound d c (fun _ => 1) (fun _ => by norm_num) n _ ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)*ε)
  unfold failure
  rw [← iidMul]
  refine le_trans (b := iid d n fun l => deviation d c (fun _ => 1) l + deviation d c y l) ?_ ?_
  · apply iidMono
    intro l hl
    split
    · rw [mul_zero]
      exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    · rename_i h
      rw [mul_one]
      by_contra! hlt
      exact h (cellTest d c y hy l ε (by omega) (by rw [hl]; exact hlt.le))
  rw [iidAdd]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*(6/ε))
  rw [show 2*(6/ε)*(n*ε*(1/3)) = 4*n by field_simp; ring]
  linarith

/-- Group ECE in its signed-test form, allowing coinciding predictions. -/
def groupGood (u : A → G → Bool) (q : (G → Bool) → ℝ) (ε : ℝ) :=
  ∀ j : G, ∀ s : ℝ → ℝ, (∀ v, |s v| ≤ 1) →
    avg d (fun a => if u a j then s (q (u a)) * (q (u a) - y a) else 0) ≤ ε

theorem membershipBound (u : A → G → Bool) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)
    (ε : ℝ) (hp : 0 < ε) (n : ℕ) (hn : 0 < n)
    (hb : 36 * 2^Fintype.card G ≤ (n:ℝ) * ε^2) :
    ∃ learn : List A → (G → Bool) → ℝ,
      (∀ l i, 0 ≤ learn l i ∧ learn l i ≤ 1) ∧
      ∀ D : Law A, failure D n (fun l => groupGood D y u (learn l) ε) ≤ 1/3 := by
  classical
  refine ⟨estimate u y, fun l i => ?_, fun D => ?_⟩
  · have h := estimateSpec u y hy l i
    exact ⟨h.1,h.2.1⟩
  have hc := cellBound D u y hy ε hp n hn (by simpa [Fintype.card_fun] using hb)
  refine le_trans ?_ hc
  unfold failure
  apply iidMono
  intro l _
  split
  · split <;> norm_num
  rename_i h
  split
  · rename_i hgood
    exfalso
    apply h
    intro j s hs
    have hh := hgood (fun i => if i j then s (estimate u y l i) else 0)
      (by intro i; dsimp; split; exact hs _; simp)
    simpa only [ite_mul,zero_mul] using hh
  exact le_rfl

end MC
