import Digits
import Staircase
noncomputable section
namespace MC.Digit
open Finset Real
open scoped Classical
variable {r b : ℕ}

def weight (i : Fin r) : ℝ := 4^(r-1-i.val)

lemma geometric (r : ℕ) : 3 * ∑ i : Fin r, weight i = 4^r - 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,pow_succ]
    have eq (i : Fin n) : weight i.succ = weight i := by
      unfold weight
      congr 1
      rw [Fin.val_succ]; omega
    simp only [eq]
    rw [show weight (0 : Fin (n+1)) = 4^n by simp [weight]]
    linarith

lemma dominate (f : Fin r → ℝ) (i : Fin r) (hi : 1 ≤ f i)
    (hz : ∀ j, j < i → f j = 0) (hl : ∀ j, -2 ≤ f j) :
    1 ≤ ∑ j, weight j * f j := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have eq (j : Fin n) : weight j.succ = weight j := by unfold weight; congr 1; rw [Fin.val_succ]; omega
    simp only [eq]
    cases i using Fin.cases with
    | zero =>
      have hh : (∑ j : Fin n, weight j) * (-2) ≤ ∑ j : Fin n, weight j * f j.succ := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl _) (by unfold weight; positivity)
      rw [show weight (0 : Fin (n+1)) = 4^n by simp [weight]]
      linarith [geometric n,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n),
        mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 4^n)]
    | succ i =>
      rw [hz 0 (Fin.succ_pos _),mul_zero,zero_add]
      exact ih (fun j => f j.succ) i hi (fun j h => hz _ (Fin.succ_lt_succ_iff.mpr h))
        (fun j => hl _)

abbrev Context (b r : ℕ) := Lex (Fin r → Word b)
abbrev Family (b r : ℕ) := Option (Fin r × Column b)

def family [NeZero b] : Family b r → Context b r → Bool
  | none, _ => true
  | some (i,j), x => (digitModel b).group j (x i)

def envelope (b r : ℕ) : ℝ := 1 + 4*b*4^r

lemma realize [NeZero b] (t : Context b r → ℝ) (ht : StrictMono t) :
    cuts family t (envelope b r) := by
  let M := digitModel b
  let w : Family b r → ℝ := fun o => match o with
    | none => 1
    | some (i,j) => 2 * weight i * M.bound j
  have hw (j : Column b) : 0 ≤ M.bound j :=
    (abs_nonneg _).trans (M.env (toLex fun _ => false) j)
  have hn (o : Family b r) : 0 ≤ w o := by
    rcases o with _|⟨i,j⟩
    · exact zero_le_one
    exact mul_nonneg (by unfold weight; positivity : 0 ≤ 2 * weight i) (hw j)
  refine ⟨w,hn,?_,?_⟩
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    change 1 + ∑ i : Fin r, ∑ j, 2 * weight i * M.bound j ≤ _
    simp only [← mul_sum, ← sum_mul]
    unfold envelope
    have hh := mul_le_mul_of_nonneg_left M.total (by
      have hh : 0 ≤ ∑ i : Fin r, weight i := sum_nonneg fun _ _ => by unfold weight; positivity
      positivity : 0 ≤ 2 * ∑ i : Fin r, weight i)
    linarith [congrArg (fun z : ℝ => z*b) (geometric r),show (0:ℝ) ≤ b by positivity]
  intro z
  let L := univ.filter (fun x => t x ≤ z)
  by_cases h : L.Nonempty
  · obtain ⟨y,hy,hy'⟩ := exists_max_image L id h
    let c : Family b r → ℝ := fun o => match o with
      | none => 1
      | some (i,j) => 2 * weight i * M.c (y i) j
    refine ⟨c,?_,?_⟩
    · rintro (_|⟨i,j⟩)
      · exact (abs_of_pos zero_lt_one).le
      change |2 * weight i * M.c (y i) j| ≤ 2 * weight i * M.bound j
      have hp : 0 ≤ 2 * weight i := by unfold weight; positivity
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (M.env _ _) hp
    intro x
    let f := fun i : Fin r => ∑ j, if M.group j (x i) then M.c (y i) j else 0
    have heq : (∑ j, if family j x then c j else 0) = 1 + 2 * ∑ i, weight i * f i := by
      rw [Fintype.sum_option,Fintype.sum_prod_type,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold f
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      simp [family,c,M,mul_assoc]
    have hd (i) (h : x i = y i) : f i = 0 := by unfold f; rw [h]; exact M.diag _
    have hb (i) : -2 ≤ f i ∧ f i ≤ 2 := by
      rcases lt_trichotomy (x i) (y i) with h|h|h
      · exact ⟨(by norm_num : (-2:ℝ) ≤ 1).trans (M.lt _ _ h).1,(M.lt _ _ h).2⟩
      · rw [hd i h]; norm_num
      exact ⟨(M.gt _ _ h).1,(M.gt _ _ h).2.trans (by norm_num)⟩
    rw [heq]
    rcases lt_or_ge z (t x) with hzx|hzx
    · have hxy : y < x := ht.lt_iff_lt.mp ((mem_filter.mp hy).2.trans_lt hzx)
      obtain ⟨i,h0,hi⟩ : ∃ i, (∀ j, j < i → y j = x j) ∧ y i < x i := hxy
      have hh := dominate (fun j => -f j) i (neg_le_neg_iff.mp (by
        change - -f i ≤ -(1:ℝ); rw [neg_neg]; exact (M.gt _ _ hi).2))
        (fun j hj => by dsimp only; rw [hd j (h0 j hj).symm,neg_zero])
        (fun j => neg_le_neg (hb j).2)
      simp only [mul_neg,sum_neg_distrib] at hh
      rw [abs_of_neg (sub_neg.mpr hzx)]
      simpa using mul_le_mul_of_nonpos_right
        (show 1 + 2 * ∑ i, weight i * f i ≤ -1 by linarith) (sub_nonpos.mpr hzx.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hzx)]
    apply le_mul_of_one_le_left (sub_nonneg.mpr hzx)
    have hxy : x ≤ y := hy' x (mem_filter.mpr ⟨mem_univ _,hzx⟩)
    rcases hxy.eq_or_lt with hxy|hxy
    · have he (j) := hd j (by rw [hxy])
      simp [he]
    obtain ⟨i,h0,hi⟩ : ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := hxy
    linarith [dominate f i (M.lt _ _ hi).1 (fun j hj => hd j (h0 j hj)) (fun j => (hb j).1)]
  refine ⟨fun o => if o = none then -1 else 0,?_,?_⟩
  · intro o
    dsimp only; split
    · subst o; change |(-1:ℝ)| ≤ 1; norm_num
    simpa using hn o
  intro x
  have hx : z < t x := lt_of_not_ge (fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  simp [Fintype.sum_option,family,abs_of_neg (sub_neg.mpr hx)]

lemma contextSize (b r : ℕ) : Fintype.card (Context b r) = 2^(b*r) := by
  simp [Context, Word, Fintype.card_fun,pow_mul]

lemma groupSize (b r : ℕ) : Fintype.card (Family b r) = 4096*r*b^3 + 1 := by
  simp [Family, Column, R]
  ring

def rank {X : Type} [Fintype X] [LinearOrder X] (x : X) :=
  (univ.filter (fun y => y < x)).card

lemma rankStrict {X : Type} [Fintype X] [LinearOrder X] {x y : X} (h : x < y) :
    rank x < rank y := by
  apply card_lt_card
  have hh : univ.filter (fun z => z < x) ⊆ univ.filter (fun z => z < y) :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 h⟩
  exact (ssubset_iff_of_subset hh).mpr ⟨x,by simp [h],by simp⟩

def universal {X J : Type} [Fintype X] [Nonempty X] [Fintype J]
    (g : J → X → Bool) (ε : ℝ) (T : ℕ) (L : Learner X) :=
  ∀ (u : X → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1),
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ wins L (uniform _) g u hu ε n

theorem lower [NeZero b]
    (ε : ℝ) (hp : 0 < ε) (hs : 512 * 2^(b*r) * envelope b r * ε ≤ 1)
    (T : ℕ) (ht : 0 < T)
    (L : Learner (Context b r)) (h : universal family ε T L) :
    2^(b*r) * log (8/7) ≤ log 9 + log T + 65536*T*(envelope b r * ε)^2 := by
  let m : ℝ := Fintype.card (Context b r)
  have hm : 0 < m := by unfold m; positivity
  have hcard : m = 2^(b*r) := by unfold m; rw [contextSize]; push_cast; rfl
  let t := fun i : Context b r => 1/4 + (rank i + (1/2:ℝ))/(2*m)
  let δ := 64*(envelope b r*ε)
  have hd : 0 < δ := by unfold δ envelope; positivity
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
  have cut (θ) : cuts family (shifted t δ θ) (envelope b r) := by
    apply realize
    intro i j hij
    have hr : (rank i:ℝ) + 1 ≤ rank j := by exact_mod_cast Nat.succ_le_of_lt (rankStrict hij)
    have gap : 2*δ < t j - t i := by
      unfold t
      rw [add_sub_add_left_eq_sub, ← sub_div,lt_div_iff₀ (by positivity)]
      linarith
    linarith [abs_le.mp (hv θ i),abs_le.mp (hv θ j)]
  have hx := staircase family t δ ε (envelope b r) hd hp.le le_rfl cut hc hu T ht
    L (fun θ => h _ (hu θ))
  change m * _ ≤ _ at hx
  rw [hcard] at hx
  unfold δ at hx
  linarith
end MC.Digit
