import Lower
noncomputable section
namespace MC
open Real Finset MeasureTheory

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  p _ := 1 / Fintype.card X
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

variable {H V : Type} [Fintype H] [Fintype V]

def bit (i : H) (x : H → Bool) := x i

def hidden (ε : ℝ) (i : H) (x : H → Bool) :=
  if x i then 1/2 + 8*ε else 1/2 - 8*ε

def opposite : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

open scoped Classical in
def flipAt (i : H) : (H → Bool) ≃ (H → Bool) :=
  Equiv.piCongrRight (fun j => if j = i then opposite else Equiv.refl Bool)

omit [Fintype H] in
lemma flipSelf (x : H → Bool) (i : H) : flipAt i x i = !(x i) := by
  classical
  simp [flipAt,opposite]

omit [Fintype H] in
lemma flipOther (x : H → Bool) (i j : H) (h : i ≠ j) : flipAt j x i = x i := by
  classical
  simp [flipAt,h]

open scoped Classical
lemma invariant (f : (H → Bool) → ℝ) (i : H) :
    avg (uniform _) (fun x => f (flipAt i x)) = avg (uniform _) f := by
  exact (flipAt i).sum_comp (fun x => (1 / (Fintype.card (H → Bool) : ℝ)) * f x)

lemma gap (i j : H) (h : i ≠ j) (ε : ℝ) :
    avg (uniform _) (fun x => if x i then hidden ε i x - hidden ε j x else 0) = 4*ε := by
  let f := fun x : H → Bool => if x i then hidden ε i x - hidden ε j x else 0
  let r := fun x : H → Bool => if x i then 16*ε else 0
  have hr : 2 * avg (uniform _) r = 16*ε := by
    have hh := avgAdd (uniform _) r (fun x => r (flipAt i x))
    have eq : (fun x => r x + r (flipAt i x)) = fun _ => 16*ε := by
      funext x
      simp only [r,flipSelf]
      cases x i <;> simp
    rw [eq,const,invariant] at hh
    linarith
  have hh := avgAdd (uniform _) f (fun x => f (flipAt j x))
  have eq : (fun x => f x + f (flipAt j x)) = r := by
    funext x
    simp only [f,r,hidden,flipSelf,flipOther x i j h]
    cases x i <;> cases x j <;> simp <;> ring
  rw [eq,invariant] at hh
  change avg (uniform _) f = _
  linarith

lemma totalBias (i : H) (t : (H → Bool) → ℝ) (q : (H → Bool) → Law V)
    (out : V → ℝ) (ε : ℝ) (h : accurate (uniform _) bit t q out ε) :
    |avg (uniform _) (fun x => if x i then avg (q x) out - t x else 0)| ≤ ε := by
  have eq : avg (uniform _) (fun x => if x i then avg (q x) out - t x else 0) =
      ∑ v, bucket (uniform _) bit t q out i v := by
    unfold bucket
    rw [sum_comm]
    unfold avg
    apply sum_congr rfl
    intro x _
    unfold bit
    cases hx : x i
    · simp [hx]
    simp only [hx, if_true, mul_sub,residual, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib,
      ← sum_mul, (q x).total,one_mul]
  rw [eq]
  exact (abs_sum_le_sum_abs _ _).trans (h i)

lemma identify (i j : H) (ε : ℝ) (hp : 0 < ε)
    (q : (H → Bool) → Law V) (out : V → ℝ)
    (hi : accurate (uniform _) bit (hidden ε i) q out ε)
    (hj : accurate (uniform _) bit (hidden ε j) q out ε) : i = j := by
  by_contra h
  have a := (abs_le.mp (totalBias i _ q out ε hi)).1
  have b := (abs_le.mp (totalBias i _ q out ε hj)).2
  have c := gap i j h ε
  have eq : (fun x => if x i then hidden ε i x - hidden ε j x else 0) =
      fun x => (if x i then avg (q x) out - hidden ε j x else 0) -
        (if x i then avg (q x) out - hidden ε i x else 0) := by
    funext x
    split <;> ring
  rw [eq,avgSub] at c
  linarith

omit [Fintype H] in
lemma validHidden (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/32) (i : H) (x : H → Bool) :
    0 ≤ hidden ε i x ∧ hidden ε i x ≤ 1 := by
  unfold hidden
  split <;> constructor <;> linarith

theorem manyGroups [Nonempty H] (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/32)
    (T : ℕ) (ht : 0 < T)
    (L : Learner (H → Bool))
    (success : ∀ i : H, ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      wins L (uniform _) bit (hidden ε i) (validHidden ε hp hs i) ε n) :
    log (Fintype.card H) ≤ log 9 + log T + 1024*T*ε^2 := by
  let f := fun i : H => event L (uniform _) bit (hidden ε i) ε
  have hd : decoder (fun i l => ∫ s, f i l s ∂L.μ) := by
    refine randomDecoder L f 1 (fun i => (success i).choose_spec.2.2.1)
      (fun i => eventUnit _ _ _ _ _) ?_
    intro l s
    let Q := L.run l s
    let good := fun i (_ : List H) => accurate (uniform _) bit (hidden ε i) Q.q Q.out ε
    exact (exclusive good (fun _ i j => identify i j ε hp Q.q Q.out)).2 []
  have hh := packing (uniform _) (hidden ε : H → _) (fun _ => 1/2) (validHidden ε hp hs)
    (by intro; norm_num) (8*ε) (by intro i x; unfold hidden; split <;> rw [abs_le] <;>
      constructor <;> linarith) T (fun i l => ∫ s, f i l s ∂L.μ) 1 hd
    (by
      intro i
      obtain ⟨n,hn,ht',h⟩ := success i
      exact ⟨n,hn,ht',h.2⟩)
  rw [mul_one] at hh
  have hc : 0 < (Fintype.card H:ℝ) := by positivity
  have h := log_le_log hc ((show (Fintype.card H:ℝ) ≤ 4 * Fintype.card H by linarith).trans hh)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp] at h
  linarith

lemma removeLog {ε L : ℝ} {T : ℕ} (hp : 0 < ε) (hs : ε ≤ 1/32)
    (ht : 0 < T) (hl : 1/ε ≤ L)
    (h : L ≤ log 9 + log T + 1024*T*ε^2) :
    L ≤ 4100*T*ε^2 := by
  have h₁ := log_le_sub_one_of_pos (by positivity : 0 < (T:ℝ)*ε^2)
  rw [log_mul (by positivity) (by positivity),log_pow] at h₁
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < 1/ε/8)
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hp.ne',log_one] at h₂
  have h₃ : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
  have h₅ : 32 ≤ 1/ε := (le_div_iff₀ hp).mpr (by linarith)
  norm_num at h₁
  linarith
end MC
