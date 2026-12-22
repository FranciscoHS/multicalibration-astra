import Paper
noncomputable section
namespace MC.Paper
open Finset MeasureTheory Real
open scoped Classical
variable {X G A : Type}

section Discrete
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
def discrete (d : Law A) : Measure A :=
  ∑ i, ENNReal.ofReal (d.p i) • Measure.dirac i

omit [MeasurableSingletonClass A] in
theorem probability (d : Law A) : IsProbabilityMeasure (discrete d) where
  measure_univ := by
    simp [discrete,Measure.finset_sum_apply,← ENNReal.ofReal_sum_of_nonneg (fun i _ => d.pos i),d.total]

theorem integrate (d : Law A) (f : A → ℝ) :
    (∫ i, f i ∂discrete d) = avg d f := by
  rw [discrete,integral_finset_sum_measure]
  · simp [avg,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal,d.pos]
  intro i _
  exact integrable_dirac.smul_measure ENNReal.ofReal_ne_top
end Discrete

variable (a : Algorithm G) (g : G → X → Bool)

def observe (z : X × Bool) : Obs X := (z.1,if z.2 then 1 else 0,z.2)

def restrict : Learner X where
  Seed := a.Seed
  measurable := a.space
  μ := a.μ
  prob := a.prob
  run l s := (a.run X g (l.map observe) s).encode

section Binary
variable [Fintype X] (d : Law X) (t : X → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
local instance : MeasurableSpace (X × Bool) := ⊤
local instance : MeasurableSingletonClass (X × Bool) := ⟨fun _ => trivial⟩

def hard : Instance G where
  X := X
  g := g
  Ω := X × Bool
  space := ⊤
  μ := discrete (experiment d t ht)
  prob := probability _
  x := Prod.fst
  y z := if z.2 then 1 else 0
  cells _ := trivial
  meas := fun _ _ => trivial
  unit z := by split <;> norm_num

theorem expectation : expect (hard g d t ht) = bern d t ht := by
  funext f
  exact integrate (experiment d t ht) (fun z => f z.1 (if z.2 then 1 else 0))

theorem sampling (n : ℕ) (f : List (Obs X) → ℝ) :
    trials (hard g d t ht) n f = iid (experiment d t ht) n (fun l => f (l.map observe)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [trials,ih,iid]
    congr 1
    funext l
    refine (integrate (experiment d t ht) (addObs (hard g d t ht) f (l.map observe))).trans ?_
    unfold avg
    apply sum_congr rfl
    rintro ⟨i,b⟩ _
    cases b <;> simp [addObs,hard,observe]

theorem transfer (ε : ℝ) (n : ℕ) (h : success ε a (hard g d t ht) n) :
    wins (restrict a g) d g t ht ε n := by
  obtain ⟨_,hi,_,hs⟩ := h
  let L := restrict a g
  let f := fun l => ∫ s, event L d g t ε l s ∂L.μ
  let F := fun l => ∫ s, loss ε a (hard g d t ht) l s ∂a.μ
  have he (l : List (X × Bool)) :
      event L d g t ε l = fun s => 1 - loss ε a (hard g d t ht) (l.map observe) s := by
    funext s
    unfold event indicator loss
    rw [expectation]
    simp only [hard,finite_iff,L,restrict]
    split <;> norm_num
  have hf (l) : f l + F (l.map observe) = 1 := by
    unfold f F
    rw [he]
    change (∫ s, 1 - loss ε a (hard g d t ht) (l.map observe) s ∂a.μ) + _ = _
    rw [integral_sub (integrable_const _) (hi _)]
    simp [integral_const,Measure.real]
  constructor
  · intro l
    rw [he]
    exact (integrable_const _).sub (hi _)
  have heq := iidAdd (experiment d t ht) n f (fun l => F (l.map observe))
  simp_rw [hf,iidConst] at heq
  rw [sampling] at hs
  change 1 - iid (experiment d t ht) n (fun l => F (l.map observe)) ≥ _ at hs
  change _ ≤ iid (experiment d t ht) n f
  linarith
end Binary

#print axioms expectation
#print axioms sampling
#print axioms transfer

theorem fixed_lower (G : Type) [Fintype G] [Nonempty G] :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (ε : ℝ), 0 < ε → SC G ε ≤ (T : WithTop ℕ) →
      let k := 2^Fintype.card G - 1
      C ≤ (T:ℝ)^(k+2)*ε^(2*k) := by
  obtain ⟨C,hC,h⟩ := Fixed.fixedLower G
  refine ⟨C,hC,fun T ε hp hs => ?_⟩
  obtain ⟨a,ha⟩ := (literal_iff _ _).mp hs
  have hw : Fixed.succeeds T ε (restrict a Fixed.groups) := by
    intro t ht
    obtain ⟨n,hn,hle,he⟩ := ha (hard Fixed.groups (uniform _) t ht)
    exact ⟨n,hn,hle,transfer a _ _ _ _ ε n he⟩
  obtain ⟨n,hn,hle,_⟩ := hw (fun _ => 0) (by intro i; norm_num)
  exact h T ε _ (hn.trans hle) hp hw

theorem common_lower (T : ℕ) (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1/8)
    (h : commonSC Unit ε ≤ (T : WithTop ℕ)) :
    log (4/3) ≤ 144*T*ε^2 := by
  obtain ⟨a,n,hn,hle,ha⟩ := (common_iff _ _).mp h
  apply le_trans (commonSize (restrict a allGroup) ε hp hs n ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hle) (by norm_num)) (sq_nonneg _)
  exact fun t ht => transfer a _ _ _ _ ε n (ha (hard allGroup (uniform _) t ht))

#print axioms fixed_lower
#print axioms common_lower
end MC.Paper
