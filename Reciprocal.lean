import Waves
import Clipped

noncomputable section
namespace MC.Reciprocal
open Finset Real Digit
open scoped Classical

variable {X : Type} [Fintype X] [LinearOrder X]

def idx (i : X) : Fin (Fintype.card X) :=
  ⟨rank i, card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,mem_univ _,by simp⟩)⟩

def cut (t : X → ℝ) (v : ℝ) : Fin (Fintype.card X+1) :=
  ⟨(univ.filter (fun i => t i ≤ v)).card,Nat.lt_succ_of_le (card_le_univ _)⟩

lemma between (t : X → ℝ) (ht : StrictMono t) (v : ℝ) (i : X) :
    (∃ j, i ≤ j ∧ t j ≤ v ∧ (cut t v).val = rank j + 1) ∨
    (∃ j, j ≤ i ∧ v < t j ∧ (cut t v).val = rank j) := by
  let L := univ.filter (fun x => t x ≤ v)
  let R := univ.filter (fun x => v < t x)
  rcases le_or_gt (t i) v with h|h
  · have hi : i ∈ L := mem_filter.mpr ⟨mem_univ _,h⟩
    obtain ⟨j,hj,hmax⟩ := exists_max_image L id ⟨i,hi⟩
    have hl := (mem_filter.mp hj).2
    refine Or.inl ⟨j,hmax i hi,hl,?_⟩
    have eq : L = insert j (univ.filter (fun x => x < j)) := by
      ext x
      constructor
      · intro hx
        have hle : x ≤ j := hmax x hx
        rcases hle.eq_or_lt with he|he <;> simp [he]
      intro hx
      simp only [mem_insert,mem_filter,mem_univ,true_and] at hx
      rcases hx with rfl|hx
      · exact hj
      exact mem_filter.mpr ⟨mem_univ _,(ht hx).le.trans hl⟩
    change L.card = _
    rw [eq,card_insert_of_not_mem (by simp)]
    rfl
  have hi : i ∈ R := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image R id ⟨i,hi⟩
  have hr := (mem_filter.mp hj).2
  refine Or.inr ⟨j,hmin i hi,hr,?_⟩
  have eq : L = univ.filter (fun x => x < j) := by
    ext x
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · exact fun h => ht.lt_iff_lt.mp (h.trans_lt hr)
    intro hx
    exact le_of_not_gt fun h => (not_le.mpr hx) (hmin x (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact congrArg Finset.card eq

lemma scale (δ d e w : ℝ) (hd : 0 < d) (he : 0 ≤ e)
    (hgap : δ*(d-1) ≤ e) (hw : 1 ≤ 4*d*w) :
    Clip.loss δ e ≤ 8*w*e := by
  have hp : 0 ≤ w := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 4*d*w) (by positivity)
  unfold Clip.loss
  split
  · rename_i h
    rw [abs_of_nonneg he] at h
    have hh : δ*d ≤ 2*e := by linarith
    apply le_of_mul_le_mul_left _ hd
    linarith [mul_le_mul_of_nonneg_right hw he]
  exact mul_nonneg (by positivity) he

def separated (t : X → ℝ) (δ : ℝ) :=
  StrictMono t ∧ ∀ i j, i < j → 2*δ*((rank j:ℝ)-rank i) ≤ t j-t i

lemma waveLoss (t : X → ℝ) (δ : ℝ) (hs : separated t δ) (v : ℝ) (i : X) :
    Clip.loss δ (v-t i) ≤ 8*Waves.target (cut t v) (idx i)*(v-t i) := by
  have hw := Waves.margin (cut t v) (idx i)
  have gap (x y : X) (h : x ≤ y) : 2*δ*((rank y:ℝ)-rank x) ≤ t y-t x := by
    rcases h.eq_or_lt with rfl|h
    · simp
    exact hs.2 _ _ h
  have monoRank (x y : X) (h : x ≤ y) : (rank x:ℝ) ≤ rank y := by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact_mod_cast (rankStrict h).le
  rcases between t hs.1 v i with ⟨j,hj,hv,hk⟩|⟨j,hj,hv,hk⟩
  · apply scale _ _ _ _ _ _ _ hw
    · simp only [Waves.dist,idx,hk,Nat.cast_add,Nat.cast_one]
      linarith [monoRank i j hj]
    · linarith [hs.1.monotone hj]
    simp only [Waves.dist,idx,hk,Nat.cast_add,Nat.cast_one]
    linarith [gap i j hj]
  have hh : 1 ≤ 4*(-Waves.dist (cut t v) (idx i))*(-Waves.target (cut t v) (idx i)) := by
    linarith
  have hp : 0 < -Waves.dist (cut t v) (idx i) := by
    simp only [Waves.dist,idx,hk]
    linarith [monoRank j i hj]
  have he : 0 ≤ -(v-t i) := by linarith [hs.1.monotone hj]
  have hg : δ*(-Waves.dist (cut t v) (idx i)-1) ≤ -(v-t i) := by
    simp only [Waves.dist,idx,hk]
    linarith [gap j i hj]
  simpa only [Clip.loss,abs_neg,mul_neg,neg_mul,neg_neg] using scale δ _ _ _ hp he hg hh


variable {b r : ℕ}

abbrev Columns (b r : ℕ) := Waves.Col b r ⊕ Family b r

lemma groupCount (b r : ℕ) : Fintype.card (Columns b r) = 4896*r*b^3+1 := by
  unfold Columns; rw [Fintype.card_sum,Digit.groupSize]
  simp [Waves.Col,Waves.count]
  ring

def bound (r : ℕ) : ℝ := 24*4^r

lemma correct (A S e H rho : ℝ) (hp : 0 ≤ rho) (h : |S-A| ≤ rho) (hu : |e| ≤ H*e) :
    8*A*e ≤ (8*S+8*rho*H)*e := by
  have hh : (A-S)*e ≤ rho*(H*e) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul h hu (abs_nonneg _) hp
  linarith

/-- The same binary groups certify every sufficiently separated staircase. -/
theorem construction [NeZero b] (hr : 0 < r) :
    ∃ g : Columns b r → Context b r → Bool, ∀ (t : Context b r → ℝ) (δ : ℝ),
      separated t δ → Clip.certificate g t δ (bound r) := by
  have hb := NeZero.pos b
  have hn : (0:ℝ) < Waves.count b r := by unfold Waves.count; positivity
  obtain ⟨a,ha⟩ := Waves.approx hb hr (contextSize b r)
  let rho : ℝ := 1/(2*b)
  have hl : 0 ≤ rho := by unfold rho; positivity
  let g : Columns b r → Context b r → Bool :=
    Sum.elim (fun j i => Waves.groups a j (idx i)) family
  refine ⟨g,?_⟩
  intro t δ hs
  obtain ⟨w,hw,hbnd,choose⟩ := realize t hs.1
  let W : Columns b r → ℝ := Sum.elim (fun _ => 8*(1/(Waves.count b r:ℝ)))
    (fun j => 8*rho*w j)
  refine ⟨W,?_,?_,?_⟩
  · rintro (j|j)
    · change 0 ≤ 8*(1/(Waves.count b r:ℝ)); positivity
    exact mul_nonneg (by positivity : 0 ≤ 8*rho) (hw j)
  · rw [Fintype.sum_sum_type]
    simp only [W,Sum.elim_inl,Sum.elim_inr,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    have hwave : (Fintype.card (Waves.Col b r):ℝ)*(8*(1/(Waves.count b r:ℝ))) = 16 := by
      simp only [Waves.Col,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      push_cast
      field_simp
      ring
    rw [mul_left_comm 8,hwave]
    have hh := mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ 8*rho)
    refine (add_le_add_left hh 16).trans ?_
    have h4 : (4:ℝ) ≤ 4^r := le_self_pow₀ (by norm_num) (by omega)
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have eq : 8*rho*envelope b r = 4/(b:ℝ)+16*4^r := by
      unfold rho envelope
      field_simp
      ring
    rw [eq,bound]
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 4) h1]
  intro v
  obtain ⟨c,hc,hcut⟩ := choose v
  let k := cut t v
  let C : Columns b r → ℝ := Sum.elim (fun j => 8*Waves.coefficients a k j)
    (fun j => 8*rho*c j)
  refine ⟨C,?_,?_⟩
  · rintro (j|j)
    · simp only [C,W,Sum.elim_inl,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
      exact mul_le_mul_of_nonneg_left (Waves.coeffBound a k j) (by norm_num)
    simp only [C,W,Sum.elim_inr]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*rho)]
    exact mul_le_mul_of_nonneg_left (hc j) (by positivity)
  intro i
  refine (waveLoss t δ hs v i).trans ((correct _ _ _ _ _ hl (ha k (idx i))
    (hcut i)).trans (le_of_eq ?_))
  rw [Fintype.sum_sum_type,← Waves.expansion,mul_sum,mul_sum]
  simp only [g,C,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero]


theorem lower [NeZero b]
    (ε : ℝ) (hp : 0 < ε) (hs : 512 * 2^(b*r) * bound r * ε ≤ 1)
    (hr : 0 < r) :
    ∃ g : Columns b r → Context b r → Bool,
    ∀ T : ℕ, 0 < T → ∀ L : Learner (Context b r), universal g ε T L →
    2^(b*r) * log (8/7) ≤ log 9 + log T + 65536*T*(bound r * ε)^2 := by
  obtain ⟨g,hg⟩ := construction (b := b) hr
  refine ⟨g,?_⟩
  intro T ht L h
  let m : ℝ := Fintype.card (Context b r)
  have hm : 0 < m := by unfold m; positivity
  have hcard : m = 2^(b*r) := by unfold m; rw [contextSize]; push_cast; rfl
  let t := fun i : Context b r => 1/4 + (rank i + (1/2:ℝ))/(2*m)
  let δ := 64*(bound r*ε)
  have hd : 0 < δ := by unfold δ bound; positivity
  have hh : δ*(2*m) ≤ 1/4 := by unfold δ; rw [hcard]; linarith
  have hm' : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos
  have hd' : δ ≤ 1/8 := by nlinarith
  have hc (i) : 1/4 ≤ t i ∧ t i ≤ 3/4 := by
    have hr : (rank i:ℝ) + 1 ≤ m := by
      unfold rank m
      exact_mod_cast Nat.succ_le_of_lt (card_lt_card
        ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i,mem_univ _,by simp⟩))
    unfold t
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    apply add_le_of_le_sub_left
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hv (θ : Context b r → Bool) (i) : |shifted t δ θ i - t i| ≤ δ := by
    unfold shifted
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hu (θ) (i) : 0 ≤ shifted t δ θ i ∧ shifted t δ θ i ≤ 1 := by
    have aux (x z a : ℝ) (hh : 1/4 ≤ x ∧ x ≤ 3/4) (hx : |z-x| ≤ a) (ha : a ≤ 1/8) :
        0 ≤ z ∧ z ≤ 1 := by constructor <;> linarith [abs_le.mp hx]
    exact aux _ _ _ (hc i) (hv θ i) hd'
  have cert (θ) : Clip.certificate g (shifted t δ θ) δ (bound r) := by
    apply hg
    have sep (i j : Context b r) (hij : i < j) :
        2*δ*((rank j:ℝ)-rank i) ≤ shifted t δ θ j - shifted t δ θ i := by
      have hr : (rank i:ℝ) + 1 ≤ rank j := by exact_mod_cast Nat.succ_le_of_lt (rankStrict hij)
      have gap : 4*δ*((rank j:ℝ)-rank i) ≤ t j - t i := by
        unfold t
        rw [add_sub_add_left_eq_sub, ← sub_div,le_div_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (rank j:ℝ)-rank i by linarith)]
      linarith [abs_le.mp (hv θ i),abs_le.mp (hv θ j),mul_le_mul_of_nonneg_left hr hd.le]
    refine ⟨?_,sep⟩
    intro i j hij
    have hr : (rank i:ℝ) < rank j := by exact_mod_cast rankStrict hij
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hr)) (sep i j hij))
  have hx := Clip.staircase g t δ ε (bound r) hd hp.le le_rfl cert hc hu T ht
    L (fun θ => h _ (hu θ))
  change m * _ ≤ _ at hx
  rw [hcard] at hx
  unfold δ at hx
  linarith
end MC.Reciprocal
