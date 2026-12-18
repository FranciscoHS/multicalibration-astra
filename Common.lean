import Large
noncomputable section
namespace MC
open Real MeasureTheory

def allGroup (_ _ : Unit) := true

lemma constantCut (u : Unit → ℝ) : cuts allGroup u 1 := by
  refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
  intro r
  refine ⟨fun _ => if 0 ≤ r - u () then 1 else -1,?_,?_⟩
  · intro j; split <;> norm_num
  rintro ⟨⟩
  simp [allGroup]
  split
  · rename_i h; simp [abs_of_nonneg (sub_nonneg.mpr h)]
  rename_i h
  simp [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]

/-- A common sample size for two Bernoulli means already costs order ε⁻². -/
theorem commonSize (L : Learner Unit) (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/8)
    (n : ℕ) (h : ∀ (u : Unit → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1),
      wins L (uniform _) allGroup u hu ε n) :
    log (4/3) ≤ 144*n*ε^2 := by
  let d := uniform Unit
  let u := fun _ : Unit => (1/2:ℝ)
  let v := fun _ : Unit => (1/2:ℝ) + 3*ε
  have hu (i) : 1/4 ≤ u i ∧ u i ≤ 3/4 := by unfold u; norm_num
  have hv (i) : 0 ≤ v i ∧ v i ≤ 1 := by unfold v; constructor <;> linarith
  have hu' (i) : 0 ≤ u i ∧ u i ≤ 1 := by unfold u; norm_num
  let f := fun l => ∫ s, event L d allGroup v ε l s ∂L.μ
  let g := fun l => ∫ s, event L d allGroup u ε l s ∂L.μ
  have hd : decoder (fun i : Bool => if i then f else g) := by
    let a := fun i : Bool => if i then v else u
    have hh := randomDecoder L (fun i => event L d allGroup (a i) ε) 1
      (by intro i; cases i; exact (h u hu').1; exact (h v hv).1)
      (fun i => eventUnit _ _ _ _ _)
    have eq : (fun i : Bool => if i then f else g) =
        fun i l => ∫ s, event L d allGroup (a i) ε l s ∂L.μ := by
      funext i; cases i <;> rfl
    rw [eq]
    apply hh
    intro l s
    rw [Fintype.sum_bool]
    let Q := L.run l s
    have aux (t : Unit → ℝ) (ht : accurate d allGroup t Q.q Q.out ε) :
        |avg (Q.q ()) Q.out - t ()| ≤ ε := by
      simpa [d,uniform] using coordinate d allGroup t Q.q Q.out (constantCut t) hp.le ht ()
    change indicator (accurate d allGroup v Q.q Q.out ε) +
      indicator (accurate d allGroup u Q.q Q.out ε) ≤ 1
    unfold indicator
    split_ifs with h1 h2
    · have h₁ := abs_le.mp (aux v h1)
      have h₂ := abs_le.mp (aux u h2)
      unfold v at h₁
      unfold u at h₂
      linarith
    all_goals norm_num
  let q := experiment d u hu'
  have hf : iid q n f ≤ 1/3 := by
    have hh : iid q n (fun l => f l + g l) ≤ 1 := by
      refine le_trans (iidMono q n (g := fun _ => 1) ?_) (iidConst _ _ _).le
      intro l _
      simpa [Fintype.sum_bool] using hd.2 l
    rw [iidAdd] at hh
    have hg : 2/3 ≤ iid q n g := (h u hu').2
    linarith
  have hc := coinComparison d v u hv hu (3*ε) (by
    intro i; unfold v u; rw [abs_le]; constructor <;> linarith)
  have ht := transfer hc (one_le_exp (by positivity)) n f (hd.1 true) (1/2)
  change 2*(1/2) * iid (experiment d v hv) n f ≤ _ + iid q n f at ht
  have hh : 2/3 ≤ iid (experiment d v hv) n f := (h v hv).2
  have he : 4/3 ≤ exp (n * (16*(3*ε)^2)) := by rw [exp_nat_mul]; linarith
  have hl := log_le_log (by norm_num) he
  rw [log_exp] at hl
  linarith
end MC
