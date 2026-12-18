import CriticalGame
noncomputable section
namespace MC.Critical
open Finset Real
open scoped Classical
variable {G X V : Type} [Fintype G] [Fintype X] [Fintype V]

def linear (c : G → ℝ) (x : G → Bool) := ∑ g, if x g then c g else 0

/-- Real slots are allowed, with a separation of at least one.
The sign parameter selects which side contains the pivot. -/
structure Code (x : X → G → Bool) (s : X → ℝ) (D B : ℝ) : Prop where
  range : ∀ i, 0 ≤ s i ∧ s i ≤ D
  sep : ∀ i j, i ≠ j → 1 ≤ |s i-s j|
  cut : ∀ i (b : Bool), ∃ c : G → ℝ, (∑ g, |c g|) ≤ B ∧
    (if b then 1 ≤ linear c (x i) else linear c (x i) ≤ -1) ∧
    ∀ j, (s j < s i → 1 ≤ (1+(s i-s j))*linear c (x j)) ∧
      (s i < s j → (1+(s j-s i))*linear c (x j) ≤ -1)

lemma scoreCoeffs (w : Law (Test G V)) (k : V) :
    ∃ c : G → ℝ, (∑ g, |c g|) ≤ 1 ∧ ∀ x, linear c x = score w k x := by
  let c := fun g => ∑ e ∈ univ.filter (fun e : Test G V => e.1=g), w.p e * sign (e.2 k)
  refine ⟨c,?_,?_⟩
  · rw [← w.total,← sum_fiberwise univ (fun e : Test G V => e.1)]
    apply sum_le_sum
    intro g _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro e _
    rw [abs_mul,abs_of_nonneg (w.pos e)]
    unfold sign; split <;> simp
  intro x
  unfold score avg
  rw [← sum_fiberwise univ (fun e : Test G V => e.1)]
  apply sum_congr rfl
  intro g _
  unfold c
  split
  · rename_i h
    exact sum_congr rfl fun i hi => by simp [coeff,(mem_filter.mp hi).2,h]
  rename_i h
  symm
  exact sum_eq_zero fun i hi => by simp [coeff,(mem_filter.mp hi).2,h]

lemma scaled (c : G → ℝ) (x : G → Bool) (d : ℝ) :
    linear (fun g => d*c g) x = d*linear c x := by
  unfold linear
  rw [mul_sum]
  exact sum_congr rfl fun g _ => by split <;> simp

omit [Fintype X] in
lemma extract (x : X → G → Bool) (z : X → ℝ) (v : V → ℝ)
    (w : Law (Test G V)) (h r : ℝ) (hh : 0 < h) (hr : 0 < r)
    (unit : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (far : ∀ i j, i ≠ j → h < |z i-z j|)
    (grid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∃ k, a ≤ v k ∧ v k ≤ a+h)
    (zero : ∃ k, v k = 0)
    (bad : ∀ i k, r < (v k-z i)*score w k (x i)) :
    Code x (fun i => z i/h) (1/h) (h/r) := by
  refine ⟨fun i => ⟨div_nonneg (unit i).1 hh.le,div_le_div_of_nonneg_right (unit i).2 hh.le⟩,?_,?_⟩
  · intro i j hij
    rw [← sub_div,abs_div,abs_of_pos hh]
    exact (one_le_div hh).mpr (far i j hij).le
  intro i b
  have pick : ∃ k, (if b then z i ≤ v k else v k ≤ z i) ∧
      z i-h ≤ v k ∧ v k ≤ z i+h := by
    cases b
    · by_cases lo : z i < h
      · obtain ⟨k,hk⟩ := zero
        exact ⟨k,by simp [hk,(unit i).1],by linarith,by linarith [(unit i).1]⟩
      obtain ⟨k,hk,hl⟩ := grid (z i-h) ⟨by linarith,by linarith [(unit i).2]⟩
      exact ⟨k,by simp; linarith,hk,by linarith⟩
    obtain ⟨k,hk,hl⟩ := grid (z i) (unit i)
    exact ⟨k,hk,by linarith,hl⟩
  obtain ⟨k,side,lo,hi⟩ := pick
  obtain ⟨c,hc,he⟩ := scoreCoeffs w k
  refine ⟨fun g => h/r*c g,?_,?_,?_⟩
  · simp only [abs_mul,abs_of_pos (div_pos hh hr),← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hc
  · rw [scaled,he]
    have hb := bad i k
    cases b
    · simp only [Bool.false_eq_true,if_false] at side ⊢
      have sn : score w k (x i) < 0 := by
        apply lt_of_not_ge; intro h0
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr side) h0]
      rw [div_mul_eq_mul_div,div_le_iff₀ hr]
      nlinarith [mul_le_mul_of_nonpos_right lo sn.le]
    simp only [if_true] at side ⊢
    have sn : 0 < score w k (x i) := by
      apply lt_of_not_ge; intro h0
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr side) h0]
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hi sn.le]
  intro j
  rw [scaled,he]
  have hb := bad j k
  constructor
  · intro hij
    have lt := (div_lt_div_iff_of_pos_right hh).mp hij
    have gap := far i j (fun eq => (ne_of_gt lt) (congrArg z eq))
    rw [abs_of_pos (sub_pos.mpr lt)] at gap
    have sn : 0 < score w k (x j) := by
      apply lt_of_not_ge; intro h0
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v k-z j by linarith) h0]
    rw [← mul_assoc,show (1+(z i/h-z j/h))*(h/r)=(h+z i-z j)/r by field_simp; ring,
        div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hi sn.le]
  intro hij
  have lt := (div_lt_div_iff_of_pos_right hh).mp hij
  have gap := far j i (fun eq => (ne_of_gt lt) (congrArg z eq))
  rw [abs_of_pos (sub_pos.mpr lt)] at gap
  have sn : score w k (x j) < 0 := by
    apply lt_of_not_ge; intro h0
    linarith [mul_nonpos_of_nonpos_of_nonneg (show v k-z j ≤ 0 by linarith) h0]
  rw [← mul_assoc,show (1+(z j/h-z i/h))*(h/r)=(h+z j-z i)/r by field_simp; ring,
      div_mul_eq_mul_div,div_le_iff₀ hr]
  nlinarith [mul_le_mul_of_nonpos_right lo sn.le]

def largeCode (N : ℕ) (h r L : ℝ) :=
  ∃ (I G : Type) (_fi : Fintype I) (_fg : Fintype G) (x : I → G → Bool) (s : I → ℝ),
    Fintype.card G = N ∧ Code x s (1/h) (h/r) ∧ r < Fintype.card I * L * h

theorem codeOfHard (P : Law X) (a : X → ℝ) (v : V → ℝ) (h H r L : ℝ)
    (mesh : Mesh P a v h H r L) (hh : 0 < h) (hH : h ≤ H) (hr : 0 < r)
    (N : ℕ) (hn : Fintype.card G = N) (x : X → G → Bool)
    (w : Law (Test G V))
    (s : Finset X) (z : X → ℝ)
    (hz : ∀ i ∈ s, z i ∈ uncertain (a i) H)
    (bad : ∀ i ∈ s, ∀ k, r < (v k-z i)*score w k (x i))
    (big : r < mass P s * h) : largeCode N h r L := by
  have hs (k : V) (y : G → Bool) : |score w k y| ≤ 1 := bounded _ _ (coeffBound y k)
  let F := score w
  obtain ⟨b,hb,hsep,hcov⟩ := net s a (3*H)
  have hc : mass P s ≤ b.card * L := by
    apply coverMass P a s b (3*H)
    · intro i hi
      obtain ⟨j,hj,he⟩ := hcov i hi
      refine ⟨j,hj,?_⟩
      rcases he with he|he
      · exact he
      rw [he,sub_self,abs_zero]; linarith
    intro i hi
    apply le_of_not_gt
    intro hd
    obtain ⟨hu,ha⟩ := inside (hz i (hb hi))
    obtain ⟨k,hk⟩ := gridCost v (fun k => F k (x i)) (fun k => hs k _) _ _
      (mesh.fine i hd _ hu ha)
    exact not_le.mpr (bad i (hb hi) k) hk

  have far (i j : ↥b) (hij : i ≠ j) : h < |z i-z j| := by
    have hh' := hsep _ i.property _ j.property (fun e => hij (Subtype.ext e))
    have hi := abs_le.mp (inside (hz i (hb i.property))).2
    have hj := abs_le.mp (inside (hz j (hb j.property))).2
    apply lt_of_not_ge
    intro he
    exact not_le.mpr hh' (abs_le.mpr ⟨by linarith [(abs_le.mp he).1],
      by linarith [(abs_le.mp he).2]⟩)
  refine ⟨↥b,G,inferInstance,inferInstance,fun i => x i,fun i => z i/h,hn,?_,?_⟩
  · exact extract (fun i : ↥b => x i) (fun i => z i) v w h r hh hr
      (fun i => (inside (hz i (hb i.property))).1) far mesh.coarse mesh.zero
      (fun i => bad i (hb i.property))
  rw [Fintype.card_coe]
  exact lt_of_lt_of_le big (mul_le_mul_of_nonneg_right hc hh.le)
