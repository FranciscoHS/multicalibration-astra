import PaperUpper
noncomputable section
namespace MC.Paper
open Finset MeasureTheory
open scoped Classical
variable {X G : Type} [Fintype G]

def family (g : G → X → Bool) := univ.image g

theorem budget (g : G → X → Bool) : (family g).card ≤ Fintype.card G :=
  card_image_le.trans (card_univ.le)

def setGood (P : Expect X) (s : Finset (X → Bool)) (q : Q X) (ε : ℝ) :=
  ∀ j ∈ s, err P q (binary j) ≤ ε

theorem family_iff (P : Expect X) (g : G → X → Bool) (q : Q X) (ε : ℝ) :
    good P g q ε ↔ setGood P (family g) q ε := by
  simp [good, setGood, family]

variable (s : Finset (X → Bool)) (h : s.card ≤ Fintype.card G)
def slots : ↥s ↪ G :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h : Fintype.card ↥s ≤ Fintype.card G)).some

def pad (j : G) : X → Bool :=
  if hj : ∃ f, slots s h f = j then hj.choose.val else fun _ => false

theorem padded (f : ↥s) : pad s h (slots s h f) = f.val := by
  unfold pad
  split
  next hj => exact congrArg Subtype.val ((slots s h).injective hj.choose_spec)
  next hj => exact (hj ⟨f,rfl⟩).elim

theorem pad_iff (P : Expect X) (hz : P (fun _ _ => 0) = 0)
    (q : Q X) {ε : ℝ} (he : 0 ≤ ε) :
    good P (pad s h) q ε ↔ setGood P s q ε := by
  constructor
  · intro hg j hj
    simpa only [padded] using hg (slots s h ⟨j,hj⟩)
  · intro hg j
    unfold pad
    split
    next hj => exact hg _ hj.choose.property
    next => simpa [err, biasAt, binary, hz] using he

#print axioms budget
#print axioms family_iff
#print axioms pad_iff

theorem bias_integrable (p : Instance G) (a : Algorithm G) (ha : observable a p)
    (l : List (Obs p.X)) (r : a.Seed) (j : G) (v : ℝ) :
    Integrable (fun w => binary (p.g j) (p.x w) *
      (a.run _ p.g l r).atom (p.x w) v * (v - p.y w)) p.μ := by
  let q := a.run _ p.g l r
  have hm : Measurable (fun w => binary (p.g j) (p.x w)) :=
    through_cells p (fun b => if b j then 1 else 0)
  have hi : Integrable (fun w => v - p.y w) p.μ := by
    refine (integrable_const v).sub ?_
    apply (integrable_const (μ := p.μ) (1:ℝ)).mono' p.meas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (p.unit w).1] using (p.unit w).2
  refine hi.mono ((hm.mul (ha l r v)).mul (measurable_const.sub p.meas)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  have hu : q.atom (p.x w) v ≤ 1 := by
    by_cases hv : v ∈ q.support
    · exact (single_le_sum (f := q.atom (p.x w)) (fun i _ => q.nonneg _ i) hv).trans_eq (q.total _)
    · rw [q.outside _ _ hv]; norm_num
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  change ‖binary _ _ * q.atom (p.x w) v‖ ≤ 1
  unfold binary
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg (q.nonneg _ _), hu]

#print axioms bias_integrable
end MC.Paper
