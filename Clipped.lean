import Staircase
noncomputable section
namespace MC.Clip
open Real Finset MeasureTheory
open scoped Classical
variable {X G V : Type} [Fintype X] [Fintype G] [Fintype V]

/-- A score may shrink away from its cut. Only errors reaching δ pay. -/
def loss (δ x : ℝ) := if δ ≤ |x| then δ else 0

def certificate (g : G → X → Bool) (t : X → ℝ) (δ B : ℝ) :=
  ∃ b : G → ℝ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) ≤ B ∧
    ∀ r : ℝ, ∃ c : G → ℝ, (∀ j, |c j| ≤ b j) ∧
      ∀ i, loss δ (r-t i) ≤ (∑ j, if g j i then c j else 0) * (r-t i)

def cost (t : X → ℝ) (δ : ℝ) (q : X → Law V) (out : V → ℝ) (i : X) (b : Bool) :=
  avg (q i) (fun v => loss δ (out v - (t i + if b then δ else -δ)))

variable [Nonempty X] (g : G → X → Bool) (t : X → ℝ)
  (q : X → Law V) (value : V → ℝ)
  (δ ε B : ℝ)

lemma totalCost (θ : X → Bool) (hc : certificate g (shifted t δ θ) δ B) (he : 0 ≤ ε)
    (h : accurate (uniform _) g (shifted t δ θ) q value ε) :
    ∑ i, cost t δ q value i (θ i) ≤ Fintype.card X * (B*ε) := by
  have hm : 0 < (Fintype.card X:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (one_div_pos.mpr hm)
  rw [← mul_assoc,one_div, inv_mul_cancel₀ hm.ne',one_mul,← one_div,mul_sum]
  simp only [cost,avg,mul_sum]
  obtain ⟨b,hb0,hbs,hc⟩ := hc
  calc
    _ ≤ ∑ v, ∑ j, b j * |bucket (uniform _) g (shifted t δ θ) q value j v| := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      obtain ⟨c,hc1,hc2⟩ := hc (value v)
      refine le_trans (b := ∑ j, c j * bucket (uniform _) g (shifted t δ θ) q value j v) ?_ ?_
      · simp only [bucket,mul_sum]
        rw [sum_comm (s := (univ : Finset G))]
        apply sum_le_sum
        intro i _
        have hp := mul_nonneg ((uniform X).pos i) ((q i).pos v)
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hc2 i) hp).trans (le_of_eq ?_)
        rw [sum_mul,mul_sum]
        apply sum_congr rfl
        intro j _
        simp only [residual,uniform]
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


omit [Fintype X] [Nonempty X] in
lemma localCount (t : X → ℝ) (δ : ℝ) (hd : 0 < δ)
    (q : X → Law V) (out : V → ℝ) (i : X) :
    ∑ b, exp (1/64 - cost t δ q out i b / δ) ≤ 7/4 := by
  let c := cost t δ q out i
  have hn (a : ℝ) : 0 ≤ loss δ a := by unfold loss; split <;> linarith
  have hc (b) : 0 ≤ c b := sum_nonneg fun v _ => mul_nonneg ((q i).pos v) (hn _)
  have both : δ ≤ c true + c false := by
    unfold c cost
    rw [← avgAdd]
    refine (const (q i) δ).symm.le.trans (mono _ ?_)
    intro v
    simp only [if_true,Bool.false_eq_true,if_false]
    unfold loss
    split_ifs <;> first | linarith | skip
    rename_i a b
    have h1 := lt_of_not_ge a
    have h2 := lt_of_not_ge b
    rw [abs_lt] at h1 h2
    linarith
  have he : exp (1/64) ≤ 21/20 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h1 (b : Bool) : exp (1/64 - c b / δ) ≤ 21/20 :=
    (exp_le_exp.mpr (sub_le_self _ (div_nonneg (hc b) hd.le))).trans he
  have h2 (b : Bool) (hb : δ/2 ≤ c b) : exp (1/64 - c b / δ) ≤ 7/10 := by
    have hl : 1/2 ≤ c b / δ := (le_div_iff₀ hd).mpr (by linarith)
    refine le_trans (exp_le_exp.mpr (sub_le_sub_left hl _)) ?_
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (1/2)]
  rw [Fintype.sum_bool]
  change exp (1/64 - c true / δ) + exp (1/64 - c false / δ) ≤ _
  by_cases h : δ/2 ≤ c true
  · linarith [h2 true h, h1 false]
  linarith [h1 true,h2 false (by linarith)]

variable (out : V → ℝ)

lemma listSize (hd : 0 < δ) (he : 0 ≤ ε) (hs : 64 * (B*ε) ≤ δ)
    (hc : ∀ θ, certificate g (shifted t δ θ) δ B) :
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
        refine (totalCost g t q out δ ε B θ (hc θ) he h).trans ?_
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
    (hc : ∀ θ, certificate g (shifted t δ θ) δ B) (ht : ∀ i, 1/4 ≤ t i ∧ t i ≤ 3/4)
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
      (fun l s => listSize g t (L.run l s).q δ ε B (L.run l s).out hd he hs hc))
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
end MC.Clip
