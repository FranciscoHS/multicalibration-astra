import Population

noncomputable section
namespace MC
open MeasureTheory Finset
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ)
  (hu : ∀ i, MeasurableSet {w | u w = i}) (hy : Measurable y) (hb : ∀ w, 0 ≤ y w ∧ y w ≤ 1)

def cellBias (q : (G → Bool) → ℝ) (j : G) (v : ℝ) :=
  ∫ w, (if u w j then (if q (u w) = v then v - y w else 0) else 0) ∂μ

include hu hy hb in
lemma expandCell (q : (G → Bool) → ℝ) (j : G) (s : ℝ → ℝ) :
    (∫ w, (if u w j then s (q (u w)) * (q (u w) - y w) else 0) ∂μ) =
      ∑ v ∈ univ.image q, s v * cellBias μ u y q j v := by
  let d := compressed μ u y hu hy hb
  let f := fun (s : ℝ → ℝ) (z : Record G) =>
    if z.1 j then s (q z.1) * (q z.1 - label z) else 0
  have eq (s : ℝ → ℝ) : avg d (f s) =
      ∫ w, (if u w j then s (q (u w)) * (q (u w) - y w) else 0) ∂μ := by
    unfold avg d
    rw [show (compressed μ u y hu hy hb).p = fun z => ∫ w, kernel u y z w ∂μ from rfl,
      integrateToss μ u y hu hy hb]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp only [toss,f,label,if_true,Bool.false_eq_true,if_false]
    split <;> ring
  let single := fun v x : ℝ => if x = v then (1:ℝ) else 0
  have hv (v : ℝ) : cellBias μ u y q j v = avg d (f (single v)) := by
    rw [eq,cellBias]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp only [single]
    split_ifs with h h'
    · simp [h']
    all_goals simp
  rw [← eq]
  simp only [hv,avg,mul_sum]
  rw [sum_comm (s := univ.image q)]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (q z.1)]
  · unfold f single
    split <;> simp; ring
  · intro v _ h
    simp [f,single,Ne.symm h]
  · simp

include hu hy hb in
theorem cellECE (q : (G → Bool) → ℝ) (ε : ℝ) :
    cellPopulation μ u y q ε ↔
      ∀ j, ∑ v ∈ univ.image q, |cellBias μ u y q j v| ≤ ε := by
  constructor
  · intro h j
    let s := fun v => if 0 ≤ cellBias μ u y q j v then (1:ℝ) else -1
    have hh := h j s (fun v => by unfold s; split <;> norm_num)
    rw [expandCell μ u y hu hy hb] at hh
    refine le_trans (le_of_eq ?_) hh
    apply sum_congr rfl
    intro v _
    unfold s
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  intro h j s hs
  rw [expandCell μ u y hu hy hb]
  refine le_trans ?_ (h j)
  apply sum_le_sum
  intro v _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs v)
end MC
