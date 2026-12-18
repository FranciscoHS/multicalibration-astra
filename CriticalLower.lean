import CriticalCode
noncomputable section
namespace MC.Critical
open Real Finset
open scoped Classical
variable {X G : Type} [Fintype X] [Nonempty X] [Fintype G]

def center (D : ℝ) (s : X → ℝ) (i : X) := 1/4 + s i/(2*D)

omit [Fintype X] [Nonempty X] in
lemma gap (D δ : ℝ) (s : X → ℝ) (θ : X → Bool) (i j : X)
    (hd : 0 < D) (hs : 64*D*δ ≤ 1) (hp : 0 < δ) (hij : 1 ≤ s j-s i) :
    1+(s j-s i) ≤ 8*D*(shifted (center D s) δ θ j - shifted (center D s) δ θ i) := by
  have he (k : X) : 8*D*center D s k = 2*D+4*s k := by
    unfold center; field_simp; ring
  have hh := mul_pos hd hp
  unfold shifted
  split_ifs <;> linarith [he i, he j]

lemma offPivot (D δ a b v d c : ℝ)
    (hd : 0 < D) (hs : 64*D*δ ≤ 1) (h0 : 0 < d)
    (hgap : d ≤ 8*D*(b-a)) (hnear : |v-a| ≤ |v-b|)
    (hscore : d*c ≤ -1) :
    δ ≤ 4*c*(v-b) := by
  have ha : a < b := by
    apply lt_of_not_ge; intro h
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)]
  have hv : v < b := by
    apply lt_of_not_ge; intro h
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hnear
    linarith [le_abs_self (v-a)]
  rw [abs_of_neg (sub_neg.mpr hv)] at hnear
  have hc : c < 0 := by
    apply lt_of_not_ge; intro h
    linarith [mul_nonneg h0.le h]
  have hg : d ≤ 16*D*(b-v) := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (v-a)) hd.le,
      mul_le_mul_of_nonneg_left hnear hd.le]
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonpos_right hg hc.le]

theorem certificate {D B δ : ℝ} {x : X → G → Bool} {s : X → ℝ}
    (code : Code x s D B) (hd : 0 < D) (hb : 1 ≤ B)
    (hp : 0 < δ) (hs : 64*D*δ ≤ 1) (θ : X → Bool) :
    Clip.certificate (fun g i => x i g) (shifted (center D s) δ θ) δ (4*Fintype.card G*B) := by
  have hB : 0 < B := by linarith
  refine ⟨fun _ => 4*B,fun _ => by positivity,by simp; apply le_of_eq; ring,?_⟩
  intro v
  let t := shifted (center D s) δ θ
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => |v-t j|) univ_nonempty
  obtain ⟨c,hc,he,hf⟩ := code.cut i (decide (t i ≤ v))
  refine ⟨fun g => 4*c g,?_,?_⟩
  · intro g
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left ((single_le_sum (f:=fun g => |c g|)
      (fun _ _ => abs_nonneg _) (mem_univ g)).trans hc) (by norm_num)
  intro j
  change Clip.loss δ (v-t j) ≤ linear (fun g => 4*c g) (x j)*(v-t j)
  rw [scaled]
  by_cases hij : i = j
  · subst j
    have hu : Clip.loss δ (v-t i) ≤ |v-t i| := by
      unfold Clip.loss; split; assumption; exact abs_nonneg _
    apply hu.trans
    by_cases h : t i ≤ v
    · simp [h] at he
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]
    simp [h] at he
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    nlinarith [mul_le_mul_of_nonpos_right he (sub_nonpos.mpr (le_of_not_ge h))]
  have hu : Clip.loss δ (v-t j) ≤ δ := by
    unfold Clip.loss; split; exact le_rfl; exact hp.le
  apply hu.trans
  have sep := code.sep i j hij
  have hn := hi j (mem_univ _)
  rcases le_total (s i) (s j) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
    exact offPivot D δ (t i) (t j) v (1+(s j-s i)) _ hd hs (by linarith)
      (gap D δ s θ i j hd hs hp (by linarith)) hn ((hf j).2 (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
  have hh := offPivot D δ (-t i) (-t j) (-v) (1+(s i-s j)) (-linear c (x j)) hd hs
    (by linarith) (by rw [neg_sub_neg]; exact gap D δ s θ j i hd hs hp sep)
    (by rw [neg_sub_neg,neg_sub_neg,abs_sub_comm (t i),abs_sub_comm (t j)]; exact hn)
    (by linarith [(hf j).1 (by linarith)])
  linarith

theorem codeLower {D B ε : ℝ} {x : X → G → Bool} {s : X → ℝ}
    (code : Code x s D B) (hd : 1 ≤ D) (hb : 1 ≤ B)
    (N M T : ℕ) (ng : Fintype.card G = N) (hn : 0 < N) (hm : N ≤ M)
    (hp : 0 < ε) (hs : 16384*D*N*B*ε ≤ 1) (ht : 0 < T)
    (sufficient : Reciprocal.sufficient ε M T) :
    (Fintype.card X:ℝ)*log (8/7) ≤ log 9 + log T + 16*T*(256*N*B*ε)^2 := by
  let δ := 256*N*B*ε
  have hd' : 0 < D := by linarith
  have hb' : 0 < B := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hs' : 64*D*δ ≤ 1 := by unfold δ; linarith
  have hδ' : δ ≤ 1/64 := by nlinarith
  obtain ⟨L,hL⟩ := sufficient X G (fun g i => x i g) (ng.trans_le hm)
  have hc (i : X) : 1/4 ≤ center D s i ∧ center D s i ≤ 3/4 := by
    unfold center
    obtain ⟨h0,h1⟩ := code.range i
    have hu : s i/(2*D) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  have hu (θ : X → Bool) (i : X) :
      0 ≤ shifted (center D s) δ θ i ∧ shifted (center D s) δ θ i ≤ 1 := by
    unfold shifted
    split <;> constructor <;> linarith [(hc i).1,(hc i).2]
  exact Clip.staircase (fun g i => x i g) (center D s) δ ε (4*Fintype.card G*B)
    hδ hp.le (by rw [ng]; unfold δ; apply le_of_eq; ring)
    (certificate code hd' hb hδ hs') hc hu T ht L (fun θ => hL _ (hu θ))
