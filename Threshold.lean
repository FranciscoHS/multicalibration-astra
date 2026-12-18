import Rates
noncomputable section
namespace MC.Threshold
open Digit
open Finset Real
open scoped Classical
variable {r b : ℕ}

def weight (i : Fin r) : ℝ := 2^(r-1-i.val)

lemma geometric (r : ℕ) : ∑ i : Fin r, weight i = 2^r - 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,pow_succ]
    have eq (i : Fin n) : weight i.succ = weight i := by
      unfold weight
      congr 1
      rw [Fin.val_succ]; omega
    simp only [eq]
    rw [show weight (0 : Fin (n+1)) = 2^n by simp [weight]]
    linarith

lemma dominate (f : Fin r → ℝ) (i : Fin r) (hi : 1 ≤ f i)
    (hz : ∀ j, j < i → f j = 0) (hl : ∀ j, -1 ≤ f j) :
    1 ≤ ∑ j, weight j * f j := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have eq (j : Fin n) : weight j.succ = weight j := by unfold weight; congr 1; rw [Fin.val_succ]; omega
    simp only [eq]
    cases i using Fin.cases with
    | zero =>
      have hh : (∑ j : Fin n, weight j) * (-1) ≤ ∑ j : Fin n, weight j * f j.succ := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl _) (by unfold weight; positivity)
      rw [show weight (0 : Fin (n+1)) = 2^n by simp [weight]]
      linarith [geometric n,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n),
        mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 2^n)]
    | succ i =>
      rw [hz 0 (Fin.succ_pos _),mul_zero,zero_add]
      exact ih (fun j => f j.succ) i hi (fun j h => hz _ (Fin.succ_lt_succ_iff.mpr h))
        (fun j => hl _)

abbrev Words (b r : ℕ) := Lex (Fin r → Fin (b+1))
abbrev Col (b r : ℕ) := Option (Fin r × Fin b)

def test : Col b r → Words b r → Bool
  | none, _ => true
  | some (i,j), x => decide (x i ≤ j.castSucc)

def coeff (y : Fin (b+1)) (j : Fin b) : ℝ :=
  (if y = j.castSucc then 1 else 0) + (if y = j.succ then 1 else 0)

def offset (y : Fin (b+1)) : ℝ := (if y = Fin.last b then 1 else 0) - 1
def cmp (x y : Fin (b+1)) : ℝ := if x < y then 1 else if x = y then 0 else -1

lemma digit (x y : Fin (b+1)) :
    offset y + (∑ j : Fin b, if x ≤ j.castSucc then coeff y j else 0) = cmp x y := by
  have a : (∑ j : Fin (b+1), if y = j then (if x ≤ j then (1:ℝ) else 0) else 0) =
      if x ≤ y then 1 else 0 := by simp
  have h : (∑ j : Fin (b+1), if y = j then (if x < j then (1:ℝ) else 0) else 0) =
      if x < y then 1 else 0 := by simp
  rw [Fin.sum_univ_castSucc] at a
  rw [Fin.sum_univ_succ] at h
  have e (j : Fin b) : x < j.succ ↔ x ≤ j.castSucc := by simp [Fin.lt_def,Fin.le_def,Nat.lt_succ_iff]
  simp only [Fin.le_last,if_true] at a
  simp only [e,Fin.not_lt_zero,if_false,ite_self,zero_add] at h
  have eq (j : Fin b) : (if x ≤ j.castSucc then coeff y j else 0) =
      (if y = j.castSucc then (if x ≤ j.castSucc then (1:ℝ) else 0) else 0) +
      (if y = j.succ then (if x ≤ j.castSucc then (1:ℝ) else 0) else 0) := by
    unfold coeff
    split_ifs <;> norm_num
  simp_rw [eq,sum_add_distrib,h]
  unfold offset cmp
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · rw [if_pos hxy.le] at a
    rw [if_pos hxy,if_pos hxy]
    linarith
  · subst y
    simp at a ⊢
    linarith
  rw [if_neg (not_le.mpr hxy)] at a
  simp only [if_neg (not_lt.mpr hxy.le),if_neg hxy.ne']
  linarith

def budget (b r : ℕ) : ℝ := 2*(b+1:ℝ)*2^r

lemma realize (t : Words b r → ℝ) (ht : StrictMono t) : cuts test t (budget b r) := by
  let w : Col b r → ℝ := fun o => match o with
    | none => 1 + 2 * ∑ i : Fin r, weight i
    | some (i,_) => 2 * weight i
  have hn (i : Fin r) : 0 ≤ weight i := by unfold weight; positivity
  have hs : 0 ≤ ∑ i : Fin r, weight i := sum_nonneg fun i _ => hn i
  have hw (o : Col b r) : 0 ≤ w o := by
    rcases o with _|⟨i,j⟩ <;> simp only [w] <;> unfold weight <;> positivity
  refine ⟨w,hw,?_,?_⟩
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,geometric,budget]
    linarith [show (0:ℝ) ≤ b by positivity]
  intro z
  let L := univ.filter (fun x => t x ≤ z)
  by_cases h : L.Nonempty
  · obtain ⟨y,hy,hy'⟩ := exists_max_image L id h
    let c : Col b r → ℝ := fun o => match o with
      | none => 1 + 2 * ∑ i, weight i * offset (y i)
      | some (i,j) => 2 * weight i * coeff (y i) j
    refine ⟨c,?_,?_⟩
    · rintro (_|⟨i,j⟩)
      · simp only [w,c]
        refine (abs_add_le _ _).trans (add_le_add (by norm_num) ?_)
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro i _
        rw [abs_mul,abs_of_nonneg (hn i)]
        apply mul_le_of_le_one_right (hn i)
        unfold offset
        split <;> norm_num
      simp only [w,c]
      have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hn i)
      rw [abs_mul,abs_of_nonneg hp]
      apply mul_le_of_le_one_right hp
      unfold coeff
      have hj : j.castSucc.val + 1 = j.succ.val := rfl
      split_ifs <;> first | omega | norm_num
    intro x
    let f := fun i : Fin r => cmp (x i) (y i)
    have heq : (∑ j, if test j x then c j else 0) = 1 + 2 * ∑ i, weight i * f i := by
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      simp only [test,c,if_true,decide_eq_true_eq,f,← digit,mul_add,sum_add_distrib,
        ← add_assoc]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      split <;> ring
    have hd (i) (h : x i = y i) : f i = 0 := by simp [f,cmp,h]
    have hb (i) : -1 ≤ f i ∧ f i ≤ 1 := by unfold f cmp; split_ifs <;> norm_num
    rw [heq]
    rcases lt_or_ge z (t x) with hzx|hzx
    · have hxy : y < x := ht.lt_iff_lt.mp ((mem_filter.mp hy).2.trans_lt hzx)
      obtain ⟨i,h0,hi⟩ : ∃ i, (∀ j, j < i → y j = x j) ∧ y i < x i := hxy
      have hh := dominate (fun j => -f j) i (by simp [f,cmp,not_lt.mpr hi.le,hi.ne'])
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
    linarith [dominate f i (by simp [f,cmp,hi]) (fun j hj => hd j (h0 j hj)) (fun j => (hb j).1)]
  refine ⟨fun o => if o = none then -1 else 0,?_,?_⟩
  · intro o
    dsimp only; split
    · subst o; simp only [w,abs_neg,abs_one]; linarith
    simpa using hw o
  intro x
  have hx : z < t x := lt_of_not_ge (fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  simp [Fintype.sum_option,test,abs_of_neg (sub_neg.mpr hx)]


theorem groupCount (b r : ℕ) : Fintype.card (Col b r) = r*b+1 := by simp [Col]

theorem lower
    (ε : ℝ) (hp : 0 < ε) (hs : 512 * (b+1:ℝ)^r * budget b r * ε ≤ 1)
    (T : ℕ) (ht : 0 < T)
    (L : Learner (Words b r)) (h : universal test ε T L) :
    (b+1:ℝ)^r * log (8/7) ≤ log 9 + log T + 65536*T*(budget b r * ε)^2 := by
  let m : ℝ := Fintype.card (Words b r)
  have hm : 0 < m := by unfold m; positivity
  have hcard : m = (b+1:ℝ)^r := by unfold m; simp [Words,Fintype.card_fun]
  let t := fun i : Words b r => 1/4 + (rank i + (1/2:ℝ))/(2*m)
  let δ := 64*(budget b r*ε)
  have hd : 0 < δ := by unfold δ budget; positivity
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
  have hv (θ : Words b r → Bool) (i) : |shifted t δ θ i - t i| ≤ δ := by
    unfold shifted
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hu (θ) (i) : 0 ≤ shifted t δ θ i ∧ shifted t δ θ i ≤ 1 := by
    have aux (x z a : ℝ) (hh : 1/4 ≤ x ∧ x ≤ 3/4) (hx : |z-x| ≤ a) (ha : a ≤ 1/8) :
        0 ≤ z ∧ z ≤ 1 := by constructor <;> linarith [abs_le.mp hx]
    exact aux _ _ _ (hc i) (hv θ i) hd'
  have cut (θ) : cuts test (shifted t δ θ) (budget b r) := by
    apply realize
    intro i j hij
    have hr : (rank i:ℝ) + 1 ≤ rank j := by exact_mod_cast Nat.succ_le_of_lt (rankStrict hij)
    have gap : 2*δ < t j - t i := by
      unfold t
      rw [add_sub_add_left_eq_sub, ← sub_div,lt_div_iff₀ (by positivity)]
      linarith
    linarith [abs_le.mp (hv θ i),abs_le.mp (hv θ j)]
  have hx := staircase test t δ ε (budget b r) hd hp.le le_rfl cut hc hu T ht
    L (fun θ => h _ (hu θ))
  change m * _ ≤ _ at hx
  rw [hcard] at hx
  unfold δ at hx
  linarith

/-- With q=b+1 the gain over ε⁻² is (q/4)^r, up to a q-dependent
constant. The logarithm condition pays for instance-dependent sizes. -/
theorem transition (ε : ℝ) (hp : 0 < ε)
    (hs : 512 * (b+1:ℝ)^r * budget b r * ε ≤ 1)
    (T : ℕ) (ht : 0 < T) (L : Learner (Words b r)) (h : universal test ε T L)
    (hlog : log 9 + log T ≤ (b+1:ℝ)^r / 16) :
    ((b+1:ℝ)/4)^r ≤ 4194304*(b+1:ℝ)^2*T*ε^2 := by
  have hh := lower ε hp hs T ht L h
  have h8 : 1/8 ≤ log (8/7) := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
    rw [show (7:ℝ)/8 = (8/7)⁻¹ by norm_num,log_inv] at hl
    linarith
  have hb := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (b+1:ℝ)^r)
  unfold budget at hh
  rw [div_pow,div_le_iff₀ (by positivity),show (4:ℝ)^r = (2^r:ℝ)^2 by
    rw [← pow_mul,Nat.mul_comm r,pow_mul]; norm_num]
  linarith

end MC.Threshold
