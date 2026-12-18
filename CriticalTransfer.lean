import CriticalRate
import CriticalLower
noncomputable section
namespace MC.Critical
open Real MeasureTheory

/-- Convert a code extracted at one scale into a bound at any finer accuracy.
The output budget M can be larger than the code dimension. -/
theorem transferCode {N M T : ℕ} {E U ε : ℝ} (hn : 0 < N) (hm : N ≤ M)
    (hu : 1 ≤ U) (he : U ≤ E)
    (code : largeCode N (U/E) (1/(16*E)) (U*U/E))
    (hp : 0 < ε) (hs : 262144*E*N*ε ≤ 1) (ht : 0 < T)
    (big : 2048*U^3*(1+log (1/ε)) ≤ E)
    (big' : 2048*U^3 ≤ E)
    (sufficient : Reciprocal.sufficient ε M T) :
    E ≤ 137438953472*T*(N:ℝ)^2*U^5*ε^2 := by
  obtain ⟨X,G,fi,fg,x,s,ng,hc,hsize⟩ := code
  have u : 0 < U := by linarith
  have e : 0 < E := by linarith
  have m : E < 16*(Fintype.card X:ℝ)*U^3 := by
    field_simp at hsize
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hsize
    apply lt_of_mul_lt_mul_right _ e.le
    linarith
  have hm0 : 0 < (Fintype.card X:ℝ) := pos_of_mul_pos_left
    (by linarith : 0 < (Fintype.card X:ℝ)*U^3) (by positivity)
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast hm0)
  rw [show 1/(U/E) = E/U by field_simp,
    show U/E/(1/(16*E)) = 16*U by field_simp; ring] at hc
  have hh := codeLower hc ((one_le_div u).mpr he) (by linarith) N M T ng hn hm hp
    (by field_simp; rw [div_le_iff₀ u]; linarith [mul_le_mul_of_nonneg_right hs u.le]) ht sufficient
  have hb : 1 ≤ 4*(N:ℝ)*(16*U) := by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  have hl : 128*(1+log (1/ε)) ≤ (Fintype.card X:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < U^3 by positivity)
    linarith
  have hl' : 128 ≤ (Fintype.card X:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < U^3 by positivity)
    linarith
  have h := absorb ht hp hb hl hl' (by linarith)
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ U^3 by positivity)]

/-- Finite dichotomy underlying the proposed exponent characterization. -/
theorem criticalDichotomy {Ω : Type*} [MeasurableSpace Ω] {G : Type} [Fintype G] [Nonempty G]
    (N n : ℕ) (E U : ℝ) (ng : Fintype.card G = N) (hn : 0 < N)
    (hu : 1 ≤ U) (he : 1 ≤ E) (hd : (2:ℝ)^N = E)
    (hsmall : N*U ≤ E) (hp : 192*U^3 ≤ E^2)
    (size : 1000000*E^3 ≤ n*U) :
    populationRate Ω G (1/E) n ∨
    (largeCode N (U/E) (1/(16*E)) (U*U/E) ∧
     ∀ (M T : ℕ) (ε : ℝ), N ≤ M → 0 < ε → 262144*E*N*ε ≤ 1 → 0 < T →
      2048*U^3*(1+log (1/ε)) ≤ E → 2048*U^3 ≤ E →
      Reciprocal.sufficient ε M T →
        E ≤ 137438953472*T*(N:ℝ)^2*U^5*ε^2) := by
  by_cases h : populationRate Ω G (1/E) n
  · exact Or.inl h
  have hcode := necessaryCode N n E U ng hn hu he hd hsmall hp size h
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact Or.inr ⟨hcode,fun _ _ _ hm => transferCode hn hm hu (by nlinarith) hcode⟩
