import Cells
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace MC
open MeasureTheory Finset
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G]
abbrev Record (G : Type) := (G → Bool) × Bool

/-- An observation yields its membership vector and a fresh Bernoulli(y) bit. -/
def toss (u : Ω → G → Bool) (y : Ω → ℝ) (f : Record G → ℝ) (w : Ω) :=
  y w * f (u w,true) + (1-y w) * f (u w,false)

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ)
  (hu : ∀ i, MeasurableSet {w | u w = i}) (hy : Measurable y) (hb : ∀ w, 0 ≤ y w ∧ y w ≤ 1)

def kernel (z : Record G) (w : Ω) :=
  if u w = z.1 then (if z.2 then y w else 1-y w) else 0

include hu hy hb in
lemma kernelInt (z : Record G) : Integrable (kernel u y z) μ := by
  have iy : Integrable y μ := (integrable_const (1:ℝ)).mono' hy.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb w).1]; exact (hb w).2)
  have ih : Integrable (fun w => if z.2 then y w else 1-y w) μ := by
    cases z.2
    · simpa using (integrable_const (1:ℝ)).sub iy
    simpa using iy
  have eq : kernel u y z = Set.indicator {w | u w = z.1} (fun w => if z.2 then y w else 1-y w) := by
    funext w
    simp [kernel,Set.indicator]
  rw [eq]
  exact ih.indicator (hu z.1)

include hu hy hb in
lemma integrateToss (f : Record G → ℝ) :
    ∑ z, (∫ w, kernel u y z w ∂μ) * f z = ∫ w, toss u y f w ∂μ := by
  simp_rw [← integral_mul_const]
  rw [← integral_finset_sum _ (fun z _ => (kernelInt μ u y hu hy hb z).mul_const (f z))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  dsimp only
  rw [Fintype.sum_prod_type, sum_eq_single (u w)]
  · simp [kernel,toss,Fintype.sum_bool]
  · intro i _ hi
    simp [kernel,Ne.symm hi]
  · simp

def compressed (hu : ∀ i, MeasurableSet {w | u w = i}) (hy : Measurable y)
    (hb : ∀ w, 0 ≤ y w ∧ y w ≤ 1) : Law (Record G) where
  p z := ∫ w, kernel u y z w ∂μ
  pos z := by
    apply integral_nonneg
    intro w
    change 0 ≤ kernel u y z w
    unfold kernel
    split_ifs <;> linarith [hb w]
  total := by
    have h := integrateToss μ u y hu hy hb (fun _ => 1)
    simpa [toss, integral_const,Measure.real] using h

/-- Iterated independent sampling, integrating the data and the learner's
label-rounding coin at each draw. -/
def draws : ℕ → (List (Record G) → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => draws n fun l => ∫ w, toss u y (fun z => f (z :: l)) w ∂μ

include hu hy hb in
lemma drawLaw (n : ℕ) (f : List (Record G) → ℝ) :
    draws μ u y n f = iid (compressed μ u y hu hy hb) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [draws,ih,iid]
    congr 1
    funext l
    exact (integrateToss μ u y hu hy hb _).symm

def label (z : Record G) : ℝ := if z.2 then 1 else 0

omit [Fintype G] in
lemma labelUnit (z : Record G) : 0 ≤ label z ∧ label z ≤ 1 := by
  unfold label
  split <;> norm_num

def bitGroup (j : G) (x : G → Bool) := x j
def population {K : ℕ} (q : Policy (G → Bool) K) (ε : ℝ) :=
  ∀ j, ∑ i, |∫ w, (if u w j then (q (u w)).p i * (value i - y w) else 0) ∂μ| ≤ ε

include hu hy hb in
lemma preserve {K : ℕ} (q : Policy (G → Bool) K) (ε : ℝ) :
    population μ u y q ε ↔
      calibrated (compressed μ u y hu hy hb) bitGroup Prod.fst label q ε := by
  unfold population calibrated
  apply forall_congr'
  intro j
  suffices hh : ∀ i, bias (compressed μ u y hu hy hb) bitGroup Prod.fst label q j i =
      ∫ w, (if u w j then (q (u w)).p i * (value i - y w) else 0) ∂μ by simp_rw [hh]
  intro i
  simp only [bias,avg,compressed]
  rw [integrateToss μ u y hu hy hb]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  simp only [toss, bitGroup, label, if_true,Bool.false_eq_true,if_false]
  split <;> ring

/-- The learner is chosen before the source law, membership map and label.
Its only input is the list of rounded records. -/
theorem populationBound (G : Type) [Fintype G] [Nonempty G]
    (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1) (n : ℕ) (hn : 0 < n)
    (hsize : 288 * (Real.log (3 * (Fintype.card G : ℝ)) +
      (2/ε + 2)*Real.log 2) / ε^2 ≤ n) :
    ∃ learn : List (Record G) → Policy (G → Bool) ⌈2/ε⌉₊,
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ),
      (∀ i, MeasurableSet {w | u w = i}) → Measurable y → (∀ w, 0 ≤ y w ∧ y w ≤ 1) →
      draws μ u y n (fun l => if population μ u y (learn l) ε then 0 else 1) ≤ 1/3 := by
  obtain ⟨learn,h⟩ := additive (bitGroup (G := G)) Prod.fst label labelUnit ε hp hs n hn hsize
  refine ⟨learn, ?_⟩
  intro μ _ u y hu hy hb
  rw [drawLaw μ u y hu hy hb]
  simp_rw [preserve μ u y hu hy hb]
  exact h _

def cellPopulation (q : (G → Bool) → ℝ) (ε : ℝ) :=
  ∀ j : G, ∀ s : ℝ → ℝ, (∀ v, |s v| ≤ 1) →
    (∫ w, (if u w j then s (q (u w)) * (q (u w) - y w) else 0) ∂μ) ≤ ε

include hu hy hb in
lemma preserveCell (q : (G → Bool) → ℝ) (ε : ℝ) :
    cellPopulation μ u y q ε ↔ groupGood (compressed μ u y hu hy hb) label Prod.fst q ε := by
  unfold cellPopulation groupGood
  refine forall_congr' fun j => forall_congr' fun s => ?_
  simp only [avg,compressed]
  rw [integrateToss μ u y hu hy hb]
  have eq : (fun w => toss u y (fun z =>
      if z.1 j then s (q z.1) * (q z.1 - label z) else 0) w) =
      fun w => if u w j then s (q (u w)) * (q (u w) - y w) else 0 := by
    funext w
    simp only [toss,label,if_true,Bool.false_eq_true,if_false]
    split <;> ring
  rw [eq]

theorem populationCells (G : Type) [Fintype G] (ε : ℝ) (hp : 0 < ε)
    (n : ℕ) (hn : 0 < n) (hb : 36 * 2^Fintype.card G ≤ (n:ℝ) * ε^2) :
    ∃ learn : List (Record G) → (G → Bool) → ℝ,
      (∀ l i, 0 ≤ learn l i ∧ learn l i ≤ 1) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ),
      (∀ i, MeasurableSet {w | u w = i}) → Measurable y → (∀ w, 0 ≤ y w ∧ y w ≤ 1) →
      draws μ u y n (fun l => if cellPopulation μ u y (learn l) ε then 0 else 1) ≤ 1/3 := by
  obtain ⟨learn,hr,h⟩ := membershipBound (label (G := G)) Prod.fst labelUnit ε hp n hn hb
  refine ⟨learn,hr,?_⟩
  intro μ _ u y hu hy hby
  rw [drawLaw μ u y hu hy hby]
  simp_rw [preserveCell μ u y hu hy hby]
  exact h _
end MC
