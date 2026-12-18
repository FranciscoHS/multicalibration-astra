import CriticalBound
import Population
noncomputable section
namespace MC.Critical
open Real
open scoped Classical

/-- U is forecast spacing in units of accuracy. Z controls the pilot width. -/
theorem budgetOfScale (N t n : ℕ) (E U Z : ℝ)
    (hn : 0 < N) (ht : t ≤ N/2)
    (hu : 1 ≤ U) (hz : U ≤ Z) (he : 1 ≤ E)
    (hd : (2:ℝ)^N * U = E*Z)
    (hsmall : N*U ≤ E)
    (hp : 192*Z^3 ≤ E^2)
    (hs : 64*t*U ≤ (N:ℝ))
    (hpack : 16*Z^2*U ≤ ((N/2).choose t : ℝ) ∨ ¬ largeCode N (U/E) (1/(16*E)) (Z*U/E))
    (size : 1000000*E^3 ≤ n*U) :
    Budget N (2^N) t n (U/E) (Z/E) (1/(16*E)) (Z*U/E) (1/(32*E)) (1/E) := by
  have u : 0 < U := by linarith
  have z : 0 < Z := by linarith
  have e : 0 < E := by linarith
  have p : 0 < n := by
    by_contra h
    have hh : n=0 := by omega
    rw [hh,Nat.cast_zero,zero_mul] at size
    linarith [show 0 < 1000000*E^3 by positivity]
  have en : U ≤ E := by
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  refine ⟨hn,p,by positivity,div_le_div_of_nonneg_right hz e.le,by positivity,
    by positivity,by positivity,?_,?_,ht,?_,?_,?_,?_⟩
  · field_simp; rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos e]
  · field_simp; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [mul_le_mul_of_nonneg_right hs e.le]
  · apply hpack.imp_left
    intro pack
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [congrArg (fun x : ℝ => x*(Z*U)*E) hd,
      mul_le_mul_of_nonneg_left pack (sq_nonneg E)]
  · push_cast
    have h1 : (2:ℝ)^N * (2/(n*(Z/E))) ≤ 1/(192*E) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply le_of_mul_le_mul_right _ u
      linarith [congrArg (fun x : ℝ => x*E^2) hd,
        mul_le_mul_of_nonneg_right size z.le,show 0 ≤ E^3*Z by positivity]
    have h2 : (Z/E)^3 ≤ 1/(192*E) := by
      field_simp; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [mul_le_mul_of_nonneg_right hp e.le]
    linarith [show 1/(192*E) + 1/(192*E) = 1/(16*E)*(1/6) by field_simp; ring]
  · have h1 : (N:ℝ) ≤ E/U := (le_div_iff₀ u).mpr hsmall
    have h2 : 1 ≤ E/U := (one_le_div u).mpr en
    have h3 : (14*(Z/E)/(1/(16*E))+2)/(Z*U/E) ≤ 226*(E/U) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hz u.le, mul_le_mul_of_nonneg_right (hu.trans hz) (show 0 ≤ E*U by positivity)]
    have h4 : 480*(E/U) ≤ n*(1/(32*E))^2 := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show 0 < E^3 by positivity]
    rw [one_div_div]
    linarith

lemma chooseFour (N : ℕ) (hn : 1000 ≤ N) :
    (N:ℝ)^4 ≤ 6144*((N/2).choose 4 : ℝ) := by
  have hh : N ≤ 4 * (N/2+1-4) := by omega
  have he := Nat.pow_le_pow_left hh 4
  rw [mul_pow] at he
  have hf := Nat.pow_sub_le_descFactorial (N/2) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hf
  have ha := he.trans (Nat.mul_le_mul_left _ hf)
  norm_num [Nat.factorial] at ha
  exact_mod_cast (show N^4 ≤ 6144 * (N/2).choose 4 by omega)

lemma expLarge (N : ℕ) (hn : 1000 ≤ N) : (N:ℝ)^2 ≤ (2:ℝ)^N := by
  induction N,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hh : (1000:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (2:ℝ) n,Nat.cast_succ]; nlinarith

theorem criticalBudget (N n : ℕ) (hn : 1000 ≤ N)
    (size : 1000000000*((2:ℝ)^N)^3 ≤ n*(N:ℝ)) :
    Budget N (2^N) 4 n ((N:ℝ)/1000/2^N) ((N:ℝ)/1000/2^N)
      (1/(16*2^N)) (((N:ℝ)/1000)*(N/1000)/2^N) (1/(32*2^N)) (1/2^N) := by
  have hh : (1000:ℝ) ≤ N := by exact_mod_cast hn
  have hd := expLarge N hn
  apply budgetOfScale N 4 n ((2:ℝ)^N) (N/1000) (N/1000) (by omega) (by omega)
    (by linarith) le_rfl (by nlinarith) rfl
  · nlinarith
  · have h4 : (N:ℝ)^4 ≤ ((2:ℝ)^N)^2 := by
      rw [show (N:ℝ)^4=((N:ℝ)^2)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) hd 2
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (N:ℝ)^3 by positivity),
      show 0 ≤ (N:ℝ)^3 by positivity]
  · norm_num; linarith
  · left
    linarith [chooseFour N hn,mul_le_mul_of_nonneg_right hh (show 0 ≤ (N:ℝ)^3 by positivity),
      show 0 ≤ (N:ℝ)^3 by positivity]
  linarith

/-- The learner is independent of the law. Each of the two batches has n samples. -/
theorem criticalUpper {G A : Type} [Fintype G] [Nonempty G] [Fintype A]
    (N n : ℕ) (ng : Fintype.card G = N) (hn : 1000 ≤ N)
    (size : 1000000000*((2:ℝ)^N)^3 ≤ n*(N:ℝ))
    (x : A → G → Bool) (y : A → ℝ) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) :
    achievable x y id (1/(2:ℝ)^N) n := by
  exact twoStage (criticalBudget N n hn size) ng (by rw [Fintype.card_fun,Fintype.card_bool,ng])
    x y id hy

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G]

def calibratedFit (μ : Measure Ω) (u : Ω → G → Bool) (y : Ω → ℝ)
    (ε : ℝ) (p : Fit (G → Bool)) :=
  ∀ j, ∑ k : ↥p.grid,
    |∫ w, (if u w j then (p.rule (u w)).p k * (k.val - y w) else 0) ∂μ| ≤ ε

lemma fitPreserve (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ)
    (hu : ∀ i, MeasurableSet {w | u w = i}) (hy : Measurable y)
    (hb : ∀ w, 0 ≤ y w ∧ y w ≤ 1) (ε : ℝ) (p : Fit (G → Bool)) :
    calibratedFit μ u y ε p ↔ success (compressed μ u y hu hy hb) Prod.fst label id ε p := by
  unfold calibratedFit success good
  apply forall_congr'
  intro j
  apply iff_of_eq
  apply congrArg (fun z : ℝ => z ≤ ε)
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  symm
  simp only [avg,compressed,id_eq]
  rw [integrateToss μ u y hu hy hb]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  simp only [toss,label,if_true,Bool.false_eq_true,if_false]
  split <;> ring

def populationRate (Ω : Type*) [MeasurableSpace Ω] (G : Type) [Fintype G] (ε : ℝ) (n : ℕ) :=
  ∃ learn : List (Record G) → List (Record G) → Fit (G → Bool),
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ),
      (∀ i, MeasurableSet {w | u w = i}) → Measurable y → (∀ w, 0 ≤ y w ∧ y w ≤ 1) →
      draws μ u y n (fun l => draws μ u y n (fun m =>
        if calibratedFit μ u y ε (learn l m) then 0 else 1)) ≤ 1/3

theorem populationOfBudget [Nonempty G] {N t n : ℕ} {h H r L η ε : ℝ}
    (ng : Fintype.card G = N) (b : Budget N (2^N) t n h H r L η ε) :
    populationRate Ω G ε n := by
  obtain ⟨learn,hl⟩ := twoStage b ng
    (show Fintype.card (G → Bool) = 2^N by rw [Fintype.card_fun,Fintype.card_bool,ng])
    (Prod.fst : Record G → G → Bool) label id labelUnit
  refine ⟨learn,?_⟩
  intro μ _ u y hu hy hb
  simp_rw [drawLaw μ u y hu hy hb,fitPreserve μ u y hu hy hb]
  exact hl _

/-- At accuracy 2⁻ᴺ and N groups, two batches of O(2^(3N)/N) observations
suffice for unnormalized mean ECE on general probability spaces. -/
theorem criticalPopulation [Nonempty G] (N n : ℕ) (ng : Fintype.card G = N) (hn : 1000 ≤ N)
    (size : 1000000000*((2:ℝ)^N)^3 ≤ n*(N:ℝ)) :
    populationRate Ω G (1/(2:ℝ)^N) n :=
  populationOfBudget ng (criticalBudget N n hn size)

theorem windowPopulation [Nonempty G] (N t n : ℕ) (E U Z : ℝ)
    (ng : Fintype.card G = N)
    (hn : 0 < N) (ht : t ≤ N/2)
    (hu : 1 ≤ U) (hz : U ≤ Z) (he : 1 ≤ E)
    (hd : (2:ℝ)^N * U = E*Z)
    (hsmall : N*U ≤ E)
    (hp : 192*Z^3 ≤ E^2)
    (hs : 64*t*U ≤ (N:ℝ))
    (hpack : 16*Z^2*U ≤ ((N/2).choose t : ℝ))
    (size : 1000000*E^3 ≤ n*U) :
    populationRate Ω G (1/E) n :=
  populationOfBudget ng (budgetOfScale N t n E U Z hn ht hu hz he hd hsmall hp hs (Or.inl hpack) size)

/-- If the sample bound fails, a large reciprocal comparison code exists. -/
theorem necessaryCode [Nonempty G] (N n : ℕ) (E U : ℝ)
    (ng : Fintype.card G = N) (hn : 0 < N)
    (hu : 1 ≤ U) (he : 1 ≤ E) (hd : (2:ℝ)^N = E)
    (hsmall : N*U ≤ E) (hp : 192*U^3 ≤ E^2)
    (size : 1000000*E^3 ≤ n*U)
    (hard : ¬ populationRate Ω G (1/E) n) :
    largeCode N (U/E) (1/(16*E)) (U*U/E) := by
  by_contra no
  exact hard (populationOfBudget ng (budgetOfScale N 0 n E U U hn (Nat.zero_le _)
    hu le_rfl he (by rw [hd]) hsmall hp (by simp) (Or.inr no) size))
