import Cells
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace MC
open Finset Real
variable {A H : Type} [Fintype A] [Fintype H]

/-- A one-observation density with a second moment bound. -/
structure Comparison (p q : Law A) (M : ℝ) where
  r : A → ℝ
  ratio : ∀ a, p.p a = q.p a * r a
  moment : avg q (fun a => (r a)^2) ≤ M

lemma interchange (q : Law A) (n : ℕ) (f : A → List A → ℝ) :
    iid q n (fun l => avg q (fun a => f a l)) = avg q (fun a => iid q n (f a)) := by
  unfold avg
  rw [iidSum q n (fun a l => q.p a * f a l)]
  simp only [iidMul]

lemma transfer {p q : Law A} {M : ℝ} (h : Comparison p q M) (hm : 1 ≤ M)
    (n : ℕ) (f : List A → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) (t : ℝ) :
    2*t * iid p n f ≤ t^2 * M^n + iid q n f := by
  induction n generalizing f t with
  | zero =>
    simp only [iid, pow_zero,mul_one]
    nlinarith [sq_nonneg (t - f []), (hf []).1, (hf []).2]
  | succ n ih =>
    have hp : 0 ≤ M := by linarith
    have step := mono q (f := fun a => 2*(t*h.r a) * iid p n (fun l => f (a :: l)))
      (g := fun a => (t*h.r a)^2 * M^n + iid q n (fun l => f (a :: l)))
      (fun a => ih _ (fun l => hf (a :: l)) _)
    have left : 2*t * iid p (n+1) f =
        avg q (fun a => 2*(t*h.r a) * iid p n (fun l => f (a :: l))) := by
      rw [iid, interchange p n (fun a l => f (a :: l)), avg, avg, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [h.ratio]
      ring
    rw [left]
    refine step.trans ?_
    rw [avgAdd, iid, interchange q n (fun a l => f (a :: l))]
    apply add_le_add_right
    calc
      _ = (t^2 * M^n) * avg q (fun a => h.r a ^ 2) := by
        rw [← avgMul]
        exact congrArg (avg q) (funext fun a => by ring)
      _ ≤ (t^2 * M^n) * M := mul_le_mul_of_nonneg_left h.moment (by positivity)
      _ = _ := by ring

/-- A decoder may randomize. For every list its probabilities are subnormalized. -/
def decoder (f : H → List A → ℝ) (cap : ℝ := 1) :=
  (∀ i l, 0 ≤ f i l ∧ f i l ≤ 1) ∧ ∀ l, ∑ i, f i l ≤ cap

theorem prefixCounting (p : H → Law A) (q : Law A) (M : ℝ) (hm : 1 ≤ M)
    (h : ∀ i, Comparison (p i) q M) (T : ℕ)
    (f : H → List A → ℝ) (cap : ℝ) (hf : decoder f cap)
    (success : ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ 2/3 ≤ iid (p i) n (f i)) :
    4 * (Fintype.card H : ℝ) ≤ 9 * T * M^T * cap := by
  have hp : 0 < M := by linarith
  have ht : 0 < M^T := by positivity
  have hsum : ∑ i, ∑ n ∈ Icc 1 T, iid q n (f i) ≤ (T:ℝ)*cap := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _n ∈ Icc 1 T, cap := by
        apply sum_le_sum
        intro n _
        rw [← iidSum]
        exact (iidMono q n (g := fun _ => cap) (fun l _ => hf.2 l)).trans (iidConst q n cap).le
      _ = _ := by simp [nsmul_eq_mul]
  have one : ∀ i, 4 ≤ 9 * M^T * ∑ n ∈ Icc 1 T, iid q n (f i) := by
    intro i
    obtain ⟨n,hn,hnT,hs⟩ := success i
    let t := (2/3) / M^T
    have hpos : 0 < t := by unfold t; positivity
    have hh := transfer (h i) hm n (f i) (hf.1 i) t
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*t)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hnT) (sq_nonneg t)
    have hc : 2*t*(2/3) - t^2*M^T ≤ iid q n (f i) := by linarith
    have hd : iid q n (f i) ≤ ∑ j ∈ Icc 1 T, iid q j (f i) := by
      apply single_le_sum _ (mem_Icc.mpr ⟨hn,hnT⟩)
      intro j _
      exact (iidConst q j 0).symm.le.trans (iidMono q j (fun l _ => (hf.1 i l).1))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc.trans hd) (by positivity : 0 ≤ 9*M^T))
    unfold t
    field_simp
    ring
  have hh := sum_le_sum (s := univ) (fun i _ => one i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 9*M^T)]

variable {X V G : Type} [Fintype X] [Fintype V] [Fintype G]

def coin (u : ℝ) (b : Bool) := if b then u else 1-u

def experiment (d : Law X) (u : X → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    Law (X × Bool) where
  p z := d.p z.1 * coin (u z.1) z.2
  pos z := by
    apply mul_nonneg (d.pos _)
    unfold coin
    split
    · exact (hu _).1
    exact sub_nonneg.mpr (hu _).2
  total := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ d.total
    apply sum_congr rfl
    intro i _
    simp [Fintype.sum_bool,coin]
    ring

lemma chi (u v a : ℝ) (hv : 1/4 ≤ v ∧ v ≤ 3/4) (ha : |u-v| ≤ a) :
    v * (u/v)^2 + (1-v) * ((1-u)/(1-v))^2 ≤ exp (16*a^2) := by
  have hp : 0 < v := by linarith
  have hq : 0 < 1-v := by linarith
  have id : v * (u/v)^2 + (1-v) * ((1-u)/(1-v))^2 =
      (u-v)^2 / (v*(1-v)) + 1 := by field_simp; ring
  rw [id]
  refine le_trans (add_le_add_right ?_ 1) (add_one_le_exp _)
  rw [div_le_iff₀ (by positivity : 0 < v*(1-v))]
  have hl : 1 ≤ 16 * (v*(1-v)) := by nlinarith [hv.1,hv.2]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg a),
    mul_self_le_mul_self (abs_nonneg _) ha, sq_abs (u-v)]

def coinComparison (d : Law X) (u v : X → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i, 1/4 ≤ v i ∧ v i ≤ 3/4) (a : ℝ) (ha : ∀ i, |u i - v i| ≤ a) :
    Comparison (experiment d u hu)
      (experiment d v (by intro i; constructor <;> linarith [hv i])) (exp (16*a^2)) where
  r z := coin (u z.1) z.2 / coin (v z.1) z.2
  ratio z := by
    have hh : coin (v z.1) z.2 ≠ 0 := by unfold coin; split <;> linarith [hv z.1]
    simp only [experiment, mul_assoc, mul_div_cancel₀ _ hh]
  moment := by
    rw [avg,Fintype.sum_prod_type]
    refine le_trans (b := ∑ i, d.p i * exp (16*a^2)) ?_ (const d _).le
    apply sum_le_sum
    intro i _
    simp only [Fintype.sum_bool, experiment, coin, if_true, Bool.false_eq_true, if_false,
      mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (chi _ _ _ (hv i) (ha i)) (d.pos i)

theorem packing (d : Law X) (u : H → X → ℝ) (v : X → ℝ)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) (hv : ∀ j, 1/4 ≤ v j ∧ v j ≤ 3/4)
    (a : ℝ) (ha : ∀ i j, |u i j - v j| ≤ a)
    (T : ℕ) (f : H → List (X × Bool) → ℝ) (cap : ℝ) (hf : decoder f cap)
    (success : ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      2/3 ≤ iid (experiment d (u i) (hu i)) n (f i)) :
    4 * (Fintype.card H : ℝ) ≤ 9 * T * exp (T * (16*a^2)) * cap := by
  rw [exp_nat_mul]
  exact prefixCounting _ _ _ (one_le_exp (by positivity))
    (fun i => coinComparison d (u i) v (hu i) hv a (ha i)) T f cap hf success

variable (d : Law X) (g : G → X → Bool) (t : X → ℝ)
  (q : X → Law V) (value : V → ℝ)

def residual (i : X) (v : V) := d.p i * (q i).p v * (value v - t i)

def bucket (j : G) (v : V) :=
  ∑ i, if g j i then residual d t q value i v else 0

def accurate (ε : ℝ) :=
  ∀ j, ∑ v, |bucket d g t q value j v| ≤ ε

/-- Uniform envelope for all real cuts, including exterior ones. -/
def cuts (B : ℝ) :=
  ∃ b : G → ℝ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) ≤ B ∧
    ∀ r : ℝ, ∃ c : G → ℝ, (∀ j, |c j| ≤ b j) ∧
      ∀ i, |r-t i| ≤ (∑ j, if g j i then c j else 0) * (r-t i)

lemma cutBound {B ε : ℝ} (hb : cuts g t B) (he : 0 ≤ ε)
    (h : accurate d g t q value ε) :
    ∑ i, ∑ v, |residual d t q value i v| ≤ B * ε := by
  obtain ⟨b,hb0,hbs,hc⟩ := hb
  calc
    _ ≤ ∑ v, ∑ j, b j * |bucket d g t q value j v| := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      obtain ⟨c,hc1,hc2⟩ := hc (value v)
      refine le_trans (b := ∑ j, c j * bucket d g t q value j v) ?_ ?_
      · simp only [bucket,mul_sum]
        rw [sum_comm (s := (univ : Finset G))]
        apply sum_le_sum
        intro i _
        have hp := mul_nonneg (d.pos i) ((q i).pos v)
        rw [residual,abs_mul,abs_of_nonneg hp]
        refine (mul_le_mul_of_nonneg_left (hc2 i) hp).trans (le_of_eq ?_)
        rw [sum_mul,mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> ring
      apply sum_le_sum
      intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc1 j) (abs_nonneg _)
    _ ≤ (∑ j, b j) * ε := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h j) (hb0 j)
    _ ≤ _ := mul_le_mul_of_nonneg_right hbs he

lemma coordinate {B ε : ℝ} (hb : cuts g t B) (he : 0 ≤ ε)
    (h : accurate d g t q value ε) (i : X) :
    |d.p i * (avg (q i) value - t i)| ≤ B * ε := by
  have hh : d.p i * (avg (q i) value - t i) = ∑ v, residual d t q value i v := by
    conv_lhs => rhs; rhs; rw [← const (q i) (t i)]
    rw [← avgSub,avg,mul_sum]
    simp only [residual,mul_assoc]
  rw [hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (single_le_sum (f := fun j => ∑ v, |residual d t q value j v|)
    (fun j _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (cutBound d g t q value hb he h)

open scoped Classical in
def indicator (P : Prop) : ℝ := if P then 1 else 0

/-- A random training seed may select any finite output alphabet. Allowing
arbitrary real output values only strengthens the lower bounds. -/
structure Forecast (X : Type) where
  n : ℕ
  q : X → Law (Fin n)
  out : Fin n → ℝ

open MeasureTheory

structure Learner (X : Type) where
  Seed : Type
  measurable : MeasurableSpace Seed
  μ : @Measure Seed measurable
  prob : @IsProbabilityMeasure Seed measurable μ
  run : List (X × Bool) → Seed → Forecast X

attribute [instance] Learner.measurable Learner.prob

def event (L : Learner X) (d : Law X) (g : G → X → Bool) (t : X → ℝ) (ε : ℝ)
    (l : List (X × Bool)) (s : L.Seed) :=
  indicator (accurate d g t (L.run l s).q (L.run l s).out ε)

def wins (L : Learner X) (d : Law X) (g : G → X → Bool) (t : X → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (ε : ℝ) (n : ℕ) :=
  (∀ l, Integrable (event L d g t ε l) L.μ) ∧
  2/3 ≤ iid (experiment d t ht) n (fun l => ∫ s, event L d g t ε l s ∂L.μ)

omit [Fintype X] in
lemma randomDecoder (L : Learner X) (f : H → List (X × Bool) → L.Seed → ℝ)
    (cap : ℝ) (hint : ∀ i l, Integrable (f i l) L.μ)
    (hb : ∀ i l s, 0 ≤ f i l s ∧ f i l s ≤ 1)
    (hc : ∀ l s, ∑ i, f i l s ≤ cap) :
    decoder (fun i l => ∫ s, f i l s ∂L.μ) cap := by
  constructor
  · intro i l
    refine ⟨integral_nonneg (fun s => (hb i l s).1),?_⟩
    simpa [Measure.real] using integral_mono (hint i l) (integrable_const (1:ℝ))
      (show f i l ≤ fun _ => 1 from fun s => (hb i l s).2)
  intro l
  have hh (i : H) (_ : i ∈ univ) := hint i l
  rw [← integral_finset_sum _ hh]
  simpa [Measure.real] using integral_mono (integrable_finset_sum _ hh) (integrable_const cap)
    (show (fun s => ∑ i, f i l s) ≤ fun _ => cap from hc l)

omit [Fintype G] in
lemma eventUnit (L : Learner X) (t : X → ℝ) (ε : ℝ) (l : List (X × Bool)) (s : L.Seed) :
    0 ≤ event L d g t ε l s ∧ event L d g t ε l s ≤ 1 := by
  unfold event indicator
  split <;> norm_num

omit [Fintype A] in
lemma exclusive (good : H → List A → Prop)
    (disj : ∀ l i j, good i l → good j l → i = j) :
    decoder (fun i l => indicator (good i l)) := by
  classical
  constructor
  · intro i l
    unfold indicator
    dsimp; split <;> norm_num
  intro l
  by_cases hh : ∃ i, good i l
  · obtain ⟨i,hi⟩ := hh
    rw [sum_eq_single i]
    · simp [indicator,hi]
    · intro j _ hj
      exact if_neg (fun h => hj (disj l j i h hi))
    · simp
  push_neg at hh
  simp [indicator,hh]

/-- Every hypothesis may use its own sample size. The learner and group
family are common. The output alphabet may be relabeled after sampling. -/
theorem cutPacking (u : H → X → ℝ) (v : X → ℝ)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) (hv : ∀ j, 1/4 ≤ v j ∧ v j ≤ 3/4)
    (a : ℝ) (ha : ∀ i j, |u i j - v j| ≤ a)
    (ε B : ℝ) (he : 0 ≤ ε) (hc : ∀ i, cuts g (u i) B)
    (sep : ∀ i j, i ≠ j → ∃ k, 2 * (B*ε) < |d.p k * (u i k - u j k)|)
    (T : ℕ) (L : Learner X)
    (success : ∀ i, ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ wins L d g (u i) (hu i) ε n) :
    4 * (Fintype.card H : ℝ) ≤ 9 * T * exp (T * (16*a^2)) := by
  let f := fun i => event L d g (u i) ε
  rw [← mul_one (9 * T * exp (T * (16*a^2)))]
  apply packing d u v hu hv a ha T (fun i l => ∫ s, f i l s ∂L.μ) 1
  · apply randomDecoder L f 1 (fun i => (success i).choose_spec.2.2.1)
      (fun i => eventUnit d g L _ _)
    intro l s
    let Q := L.run l s
    let good := fun i (_ : List X) => accurate d g (u i) Q.q Q.out ε
    suffices hd : ∀ l i j, good i l → good j l → i = j from (exclusive good hd).2 []
    intro _ i j hi hj
    by_contra h
    obtain ⟨k,hk⟩ := sep i j h
    have h1 := abs_le.mp (coordinate d g _ Q.q Q.out (hc i) he hi k)
    have h2 := abs_le.mp (coordinate d g _ Q.q Q.out (hc j) he hj k)
    exact (not_le.mpr hk) (abs_le.mpr (by constructor <;> linarith))
  intro i
  obtain ⟨n,hn,ht,hs⟩ := success i
  exact ⟨n,hn,ht,hs.2⟩

end MC
