import Large
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace MC
open Real Finset MeasureTheory
open scoped Classical
variable {X G V : Type} [Fintype X] [Fintype G] [Fintype V]

def shifted (t : X → ℝ) (δ : ℝ) (θ : X → Bool) (i : X) :=
  t i + if θ i then δ else -δ

def cost (t : X → ℝ) (δ : ℝ) (q : X → Law V) (out : V → ℝ) (i : X) (b : Bool) :=
  |avg (q i) out - (t i + if b then δ else -δ)|

omit [Fintype X] in
lemma localCount (t : X → ℝ) (δ : ℝ) (hd : 0 < δ)
    (q : X → Law V) (out : V → ℝ) (i : X) :
    ∑ b, exp (1/64 - cost t δ q out i b / δ) ≤ 7/4 := by
  let c := cost t δ q out i
  have hh : δ ≤ c true ∨ δ ≤ c false := by
    simp [c,cost]
    by_cases h : avg (q i) out ≤ t i
    · left; exact le_trans (by linarith) (neg_le_abs _)
    right; exact le_trans (by linarith) (le_abs_self _)
  have he : exp (1/64) ≤ 7/6 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h1 (b : Bool) : exp (1/64 - c b / δ) ≤ 7/6 := by
    have hc : 0 ≤ c b := abs_nonneg _
    exact (exp_le_exp.mpr (sub_le_self _ (div_nonneg hc hd.le))).trans he
  have h2 (b : Bool) (hb : δ ≤ c b) : exp (1/64 - c b / δ) ≤ 7/12 := by
    have hl := (one_le_div hd).mpr hb
    refine le_trans (exp_le_exp.mpr (sub_le_sub_left hl _)) ?_
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 1]
  rw [Fintype.sum_bool]
  change exp (1/64 - c true / δ) + exp (1/64 - c false / δ) ≤ _
  rcases hh with h|h
  · linarith [h2 true h, h1 false]
  linarith [h1 true,h2 false h]

variable [Nonempty X] (g : G → X → Bool) (t : X → ℝ) (δ ε B : ℝ)
  (q : X → Law V) (out : V → ℝ)

lemma totalCost (θ : X → Bool) (hc : cuts g (shifted t δ θ) B) (he : 0 ≤ ε)
    (h : accurate (uniform _) g (shifted t δ θ) q out ε) :
    ∑ i, cost t δ q out i (θ i) ≤ Fintype.card X * (B*ε) := by
  have hm : 0 < (Fintype.card X:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (one_div_pos.mpr hm)
  rw [← mul_assoc,one_div, inv_mul_cancel₀ hm.ne',one_mul, mul_sum]
  refine le_trans ?_ (cutBound _ _ _ _ _ hc he h)
  apply sum_le_sum
  intro i _
  have eq : (1 / (Fintype.card X:ℝ)) * cost t δ q out i (θ i) =
      |∑ v, residual (uniform _) (shifted t δ θ) q out i v| := by
    have hh : avg (q i) out - shifted t δ θ i =
        avg (q i) (fun v => out v - shifted t δ θ i) := by rw [avgSub,const]
    change 1 / _ * |avg (q i) out - shifted t δ θ i| = _
    rw [hh, ← abs_of_pos (one_div_pos.mpr hm), ← abs_mul,avg,mul_sum]
    simp only [residual,uniform,mul_assoc]
  rw [← one_div,eq]
  exact abs_sum_le_sum_abs _ _

lemma listSize (hd : 0 < δ) (he : 0 ≤ ε) (hs : 64 * (B*ε) ≤ δ)
    (hc : ∀ θ, cuts g (shifted t δ θ) B) :
    ∑ θ, indicator (accurate (uniform _) g (shifted t δ θ) q out ε) ≤
      (7/4 : ℝ)^Fintype.card X := by
  let f := fun i b => exp (1/64 - cost t δ q out i b / δ)
  calc
    _ ≤ ∑ θ : X → Bool, ∏ i, f i (θ i) := by
      apply sum_le_sum
      intro θ _
      unfold indicator f
      rw [← Real.exp_sum]
      split
      · rename_i h
        apply one_le_exp
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
        have hdv : ∀ a : X → ℝ, ∑ i, a i / δ = (∑ i, a i) / δ := by intro a; simp only [div_eq_mul_inv, sum_mul]
        rw [hdv]
        apply sub_nonneg.mpr
        rw [div_le_iff₀ hd]
        refine (totalCost g t δ ε B q out θ (hc θ) he h).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (exp_pos _).le
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : X, (7/4 : ℝ) := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      (fun i _ => localCount t δ hd q out i)
    _ = _ := by rw [prod_const,card_univ]

/-- Direct list counting replaces the greedy code and Fano steps. -/
theorem staircase (hd : 0 < δ) (he : 0 ≤ ε) (hs : 64 * (B*ε) ≤ δ)
    (hc : ∀ θ, cuts g (shifted t δ θ) B) (ht : ∀ i, 1/4 ≤ t i ∧ t i ≤ 3/4)
    (hu : ∀ θ i, 0 ≤ shifted t δ θ i ∧ shifted t δ θ i ≤ 1)
    (T : ℕ) (hT : 0 < T) (L : Learner X)
    (success : ∀ θ, ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      wins L (uniform _) g (shifted t δ θ) (hu θ) ε n) :
    (Fintype.card X:ℝ) * log (8/7) ≤ log 9 + log T + 16*T*δ^2 := by
  let f := fun θ => event L (uniform _) g (shifted t δ θ) ε
  have hh := packing (uniform _) (shifted t δ) t hu ht δ
    (by intro θ i; unfold shifted; split <;> rw [abs_le] <;> constructor <;> linarith)
    T (fun θ l => ∫ s, f θ l s ∂L.μ) ((7/4:ℝ)^Fintype.card X)
    (randomDecoder L f _ (fun θ => (success θ).choose_spec.2.2.1)
      (fun θ => eventUnit _ _ _ _ _)
      (fun l s => listSize g t δ ε B (L.run l s).q (L.run l s).out hd he hs hc))
    (by
      intro θ
      obtain ⟨n,hn,ht',h⟩ := success θ
      exact ⟨n,hn,ht',h.2⟩)
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hh
  have h := log_le_log (by positivity : (0:ℝ) < 2^Fintype.card X)
    ((show (2:ℝ)^Fintype.card X ≤ 4 * 2^Fintype.card X by
      linarith [show (0:ℝ) < 2^Fintype.card X by positivity]).trans hh)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow] at h
  rw [show (8:ℝ)/7 = 2/(7/4) by norm_num,log_div (by positivity) (by positivity)]
  linarith
end MC
