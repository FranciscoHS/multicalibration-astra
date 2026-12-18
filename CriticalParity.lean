import Critical
noncomputable section
namespace MC.Parity
open Finset
open scoped Classical

/-- Coordinate zero is least significant. -/
abbrev Word := ℕ → Bool
abbrev Mask := Finset ℕ
abbrev Spectrum := Finset Mask

def turn (y : Word) (k : ℕ) : Word := fun j => if j=k then !(y j) else y j
def agrees (k : ℕ) (x y : Word) := ∀ j, k ≤ j → x j = y j
def chi (s : Mask) (y : Word) := ∏ j ∈ s, sign (y j)
def poly (S : Spectrum) (c : Mask → ℝ) (y : Word) := ∑ s ∈ S, c s * chi s y

def mean : ℕ → (Word → ℝ) → Word → ℝ
  | 0,f,y => f y
  | k+1,f,y => (mean k f y + mean k f (turn y k))/2

lemma children (y x : Word) (k : ℕ) :
    agrees (k+1) x y ↔ agrees k x y ∨ agrees k x (turn y k) := by
  constructor
  · intro h
    by_cases he : x k = y k
    · left; intro j hj
      rcases hj.eq_or_lt with rfl|ht
      · exact he
      exact h j ht
    right; intro j hj
    rcases hj.eq_or_lt with rfl|ht
    · simp [turn]; cases hx : x k <;> cases hy : y k <;> simp_all
    simp [turn,ne_of_gt ht,h j ht]
  rintro (h|h) j hj
  · exact h j (by omega)
  rw [h j (by omega)]
  simp [turn,show j ≠ k by omega]

lemma meanMono (k : ℕ) (f g : Word → ℝ) (y : Word)
    (h : ∀ x, agrees k x y → f x ≤ g x) : mean k f y ≤ mean k g y := by
  induction k generalizing y with
  | zero => exact h y (fun _ _ => rfl)
  | succ k ih =>
    rw [mean,mean]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih y fun x hx => h x ((children _ _ _).mpr (Or.inl hx)))
      (ih _ fun x hx => h x ((children _ _ _).mpr (Or.inr hx)))) (by norm_num)

lemma chiAbs (s : Mask) (y : Word) : |chi s y| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  exact prod_eq_one fun j _ => by unfold sign; split <;> norm_num

lemma chiTurn (s : Mask) (y : Word) (k : ℕ) :
    chi s (turn y k) = if k ∈ s then -chi s y else chi s y := by
  unfold chi
  have he (j) (hj : j ∈ s.erase k) : sign (turn y k j) = sign (y j) := by
    simp [turn,(mem_erase.mp hj).1]
  split
  · rename_i h
    rw [← prod_erase_mul _ _ h,← prod_erase_mul s (fun j => sign (y j)) h,prod_congr rfl he]
    cases hy : y k <;> simp [turn,sign,hy]
  rename_i h
  apply prod_congr rfl
  intro j hj
  apply he
  rwa [erase_eq_of_not_mem h]

def low (s : Mask) (k : ℕ) := s ∩ range k

lemma lowStep (s : Mask) (k : ℕ) :
    low s (k+1) = if k ∈ s then insert k (low s k) else low s k := by
  ext j
  by_cases hj : j=k
  · subst j; split <;> simp_all [low]
  split <;> simp [low,hj] <;> omega

lemma orthog (k : ℕ) (s t : Mask) (y : Word) :
    mean k (fun x => chi s x*chi t x) y =
      if low s k = low t k then chi s y*chi t y else 0 := by
  induction k generalizing y with
  | zero => simp [mean,low]
  | succ k ih =>
    rw [mean,ih,ih,chiTurn,chiTurn,lowStep,lowStep]
    have hs : k ∉ low s k := by simp [low]
    have ht : k ∉ low t k := by simp [low]
    have eq : insert k (low s k) = insert k (low t k) ↔ low s k = low t k := by
      constructor
      · intro h
        have := congrArg (fun u : Mask => u.erase k) h
        simpa [hs,ht] using this
      exact fun h => by rw [h]
    have ne : insert k (low s k) ≠ low t k := fun h =>
      ht (h ▸ mem_insert_self _ _)
    have ne' : low s k ≠ insert k (low t k) := fun h =>
      hs (h.symm ▸ mem_insert_self _ _)
    by_cases a : k ∈ s <;> by_cases b : k ∈ t <;> by_cases e : low s k = low t k <;>
      simp only [a,b,if_true,if_false,not_false_eq_true,eq,ne,ne',e] <;>
      simp_all

lemma meanSum (k : ℕ) (S : Spectrum) (c : Mask → ℝ) (f : Mask → Word → ℝ) (y : Word) :
    mean k (fun x => ∑ s ∈ S, c s*f s x) y = ∑ s ∈ S, c s*mean k (f s) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [mean,ih,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by ring

lemma projection (k : ℕ) (S : Spectrum) (c : Mask → ℝ) (t : Mask) (y : Word) :
    mean k (fun x => poly S c x * chi t x) y =
      (∑ s ∈ S.filter (fun s => low s k = low t k), c s * chi s y)*chi t y := by
  simp only [poly,sum_mul,mul_assoc]
  rw [meanSum k S c (fun s x => chi s x*chi t x),sum_filter]
  apply sum_congr rfl
  intro s _
  rw [orthog]
  split <;> simp

lemma meanPoly (k : ℕ) (S : Spectrum) (c : Mask → ℝ) (y : Word) :
    mean k (poly S c) y = ∑ s ∈ S.filter (fun s => low s k = ∅), c s * chi s y := by
  simpa [chi,low] using projection k S c ∅ y

lemma peak (k : ℕ) (S : Spectrum) (c : Mask → ℝ) (y : Word)
    (hn : ∀ x, agrees k x y → 0 ≤ poly S c x) :
    poly S c y ≤ S.card * mean k (poly S c) y := by
  let T := S.image (fun s => low s k)
  have h0 : 0 ≤ mean k (poly S c) y := by
    have hz (a : Word) (n : ℕ) : mean n (fun _ => 0) a = 0 := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp [mean,ih]
    exact (hz y k).symm.le.trans (meanMono k (fun _ => 0) (poly S c) y hn)
  have he : poly S c y =
      ∑ u ∈ T, ∑ s ∈ S.filter (fun s => low s k = u), c s * chi s y := by
    unfold T
    rw [sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem (fun s => low s k) hs)]
    rfl
  rw [he]
  refine le_trans (b := ∑ _u ∈ T, mean k (poly S c) y) ?_ ?_
  · apply sum_le_sum
    intro u hu
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    have hbound (x) (hx : agrees k x y) : |poly S c x * chi t x| ≤ poly S c x := by
      rw [abs_mul,chiAbs,mul_one,abs_of_nonneg (hn x hx)]
    have hi := meanMono k (fun x => poly S c x * chi t x) (poly S c) y
      (fun x hx => (le_abs_self _).trans (hbound x hx))
    have hlo := meanMono k (fun x => - (poly S c x * chi t x)) (poly S c) y
      (fun x hx => (neg_le_abs _).trans (hbound x hx))
    have hneg (f : Word → ℝ) (j : ℕ) (a : Word) :
        mean j (fun x => -f x) a = -mean j f a := by
      induction j generalizing a with
      | zero => rfl
      | succ j ih => rw [mean,mean,ih,ih]; ring
    rw [hneg,projection] at hlo
    rw [projection] at hi
    have hh := abs_le.mpr ⟨neg_le.mp hlo,hi⟩
    rw [abs_mul,chiAbs,mul_one] at hh
    exact (le_abs_self _).trans hh
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ S.card from card_image_le)) h0

def layer (S : Spectrum) (k : ℕ) :=
  S.filter (fun s => low s k = ∅ ∧ k ∈ s)

lemma diff (k : ℕ) (S : Spectrum) (c : Mask → ℝ) (y : Word) :
    mean k (poly S c) y - mean (k+1) (poly S c) y =
      ∑ s ∈ layer S k, c s * chi s y := by
  rw [meanPoly,meanPoly]
  unfold layer
  simp only [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rw [lowStep]
  by_cases h : k ∈ s <;> by_cases he : low s k = ∅ <;> simp [h,he]

def gain (S : Spectrum) (c : Mask → ℝ) (k : ℕ) :=
  if (layer S k).card = 1 then ∑ s ∈ layer S k, |c s| else 0

lemma gainEq (S : Spectrum) (c : Mask → ℝ) (k : ℕ) (y : Word)
    (hk : (layer S k).card = 1) :
    gain S c k = |mean k (poly S c) y - mean (k+1) (poly S c) y| := by
  rw [gain,if_pos hk,diff]
  obtain ⟨s,hs⟩ := card_eq_one.mp hk
  rw [hs,sum_singleton,sum_singleton,abs_mul,chiAbs,mul_one]

def W (S : Spectrum) (c : Mask → ℝ) (k : ℕ) := ∑ j ∈ range k, gain S c j

lemma extremes (S : Spectrum) (c : Mask → ℝ) (k : ℕ) (y : Word) (L U : ℝ)
    (hb : ∀ x, agrees k x y → L ≤ poly S c x ∧ poly S c x ≤ U) :
    L + W S c k ≤ mean k (poly S c) y ∧ mean k (poly S c) y + W S c k ≤ U := by
  induction k generalizing y with
  | zero => simpa [mean,W] using hb y (fun _ _ => rfl)
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih y (fun x hx => hb x ((children _ _ _).mpr (Or.inl hx)))
    obtain ⟨h3,h4⟩ := ih (turn y k) (fun x hx => hb x ((children _ _ _).mpr (Or.inr hx)))
    have he : W S c (k+1) = W S c k + gain S c k := sum_range_succ _ _
    rw [he]
    by_cases hk : (layer S k).card = 1
    · rw [gainEq S c k y hk,mean]
      rcases le_total 0 (mean k (poly S c) y -
          (mean k (poly S c) y + mean k (poly S c) (turn y k))/2) with h|h
      · rw [abs_of_nonneg h]; constructor <;> linarith
      rw [abs_of_nonpos h]; constructor <;> linarith
    rw [gain,if_neg hk,mean]
    constructor <;> linarith

def count (S : Spectrum) (k : ℕ) := ((range k).filter (fun j => (layer S j).card=1)).card

lemma countStep (S : Spectrum) (k : ℕ) :
    count S (k+1) = count S k + if (layer S k).card=1 then 1 else 0 := by
  unfold count
  rw [range_add_one,filter_insert]
  split <;> simp_all

def pivot (S : Spectrum) (k : ℕ) := decide (count S (k+1) % 2 = 0)

def ordered (n : ℕ) (y : Word) (f : Word → ℝ) :=
  1 ≤ f y ∧ ∀ k < n, ∀ x, agrees k x (turn y k) →
    0 < sign (y k)*f x

lemma signStep (S : Spectrum) (k : ℕ) :
    sign (pivot S k) = (if (layer S k).card=1 then -1 else 1) *
      sign (decide (count S k % 2 = 0)) := by
  unfold pivot sign
  rw [countStep]
  split_ifs <;> simp_all <;> omega

lemma lastPositive (S : Spectrum) (n k : ℕ) (f : Word → ℝ)
    (h : ordered n (pivot S) f) (hn : k ≤ n) (hz : count S k = 0)
    (x : Word) (hx : agrees k x (pivot S)) : 0 ≤ f x := by
  induction k with
  | zero =>
    have he : x = pivot S := funext fun j => hx j (Nat.zero_le _)
    rw [he]; linarith [h.1]
  | succ k ih =>
    rcases (children _ _ _).mp hx with h1|h2
    · exact ih (by omega) (by rw [countStep] at hz; omega) h1
    have hh := h.2 k hn x h2
    simp [pivot,hz,sign] at hh
    exact hh.le

lemma gainPos (S : Spectrum) (c : Mask → ℝ) (k : ℕ) : 0 ≤ gain S c k := by
  unfold gain
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  exact le_rfl

lemma sibling (S : Spectrum) (c : Mask → ℝ) (n k : ℕ)
    (ord : ordered n (pivot S) (poly S c)) (hk : k < n)
    (B : ℝ) (hb : ∀ x, |poly S c x| ≤ B) :
    W S c k ≤ sign (pivot S k) * mean k (poly S c) (turn (pivot S) k) := by
  have hh := ord.2 k hk
  cases he : pivot S k
  · have hh' (x) (hx : agrees k x (turn (pivot S) k)) : poly S c x ≤ 0 := by
      have := hh x hx; rw [he] at this; simp [sign] at this; linarith
    have h := extremes S c k (turn (pivot S) k) (-B) 0
      (fun x hx => ⟨(abs_le.mp (hb x)).1,hh' x hx⟩)
    simp [sign]; linarith [h.2]
  have hh' (x) (hx : agrees k x (turn (pivot S) k)) : 0 ≤ poly S c x := by
    have := hh x hx; rw [he] at this; simp [sign] at this; linarith
  have h := extremes S c k (turn (pivot S) k) 0 B
    (fun x hx => ⟨hh' x hx,(abs_le.mp (hb x)).2⟩)
  simp [sign]; linarith [h.1]

def fib : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

lemma grow (d T a b t σ : ℝ) (g : ℕ) (hd : 0 ≤ d)
    (ht : t = |a-(a+b)/2|) (hs : σ = 1 ∨ σ = -1)
    (hb : T ≤ -σ*b)
    (h1 : fib g ≤ 2*d*T) (h2 : fib (g+1) ≤ d*(σ*a+3*T)) :
    fib (g+1) ≤ 2*d*(T+t) ∧
    fib (g+2) ≤ d*((-σ)*((a+b)/2)+3*(T+t)) := by
  have ha : σ*a+3*T ≤ 2*(T+t) ∧ 2*T+2*(T+t) ≤
      (-σ)*((a+b)/2)+3*(T+t) := by
    rw [ht]
    rcases hs with rfl|rfl <;> constructor <;>
      linarith [le_abs_self (a-(a+b)/2),neg_le_abs (a-(a+b)/2)]
  have he : fib (g+1) ≤ 2*d*(T+t) := by linarith [mul_le_mul_of_nonneg_left ha.1 hd]
  refine ⟨he,?_⟩
  rw [fib]
  linarith [mul_le_mul_of_nonneg_left ha.2 hd]

lemma fibTwice (g : ℕ) : 0 ≤ fib g ∧ fib g ≤ fib (g+1) := by
  induction g with
  | zero => norm_num [fib]
  | succ k ih =>
    rw [show fib (k+2) = fib k + fib (k+1) by rw [fib]]
    constructor <;> linarith [ih.1,ih.2]

theorem obstruction (S : Spectrum) (c : Mask → ℝ) (n : ℕ)
    (ord : ordered n (pivot S) (poly S c)) (B : ℝ) (hb : ∀ x, |poly S c x| ≤ B) :
    fib (count S n) ≤ 2*S.card*B := by
  let d : ℝ := S.card
  let m := fun k => mean k (poly S c) (pivot S)
  let σ := fun k => sign (decide (count S k % 2 = 0))
  have hd : 0 ≤ d := by unfold d; positivity
  have h (k : ℕ) (hk : k ≤ n) :
      fib (count S k) ≤ 2*d*W S c k ∧
      fib (count S k+1) ≤ d*(σ k*m k+3*W S c k) := by
    induction k with
    | zero =>
      have he := peak 0 S c (pivot S) (lastPositive S n 0 _ ord (by omega) rfl)
      have hi := ord.1.trans he
      simpa [fib,W,count,σ,sign,m,d,mean] using hi
    | succ k ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      let b := mean k (poly S c) (turn (pivot S) k)
      have hm : m (k+1) = (m k+b)/2 := rfl
      have hw : W S c (k+1) = W S c k + gain S c k := sum_range_succ _ _
      have hh : W S c k ≤ σ (k+1)*b := sibling S c n k ord hk B hb
      have hs : σ (k+1) = (if (layer S k).card=1 then -1 else 1)*σ k := signStep S k
      by_cases hg : (layer S k).card=1
      · rw [if_pos hg,neg_one_mul] at hs
        rw [hs] at hh
        rw [countStep,if_pos hg,hs,hm,hw]
        exact grow d _ _ _ _ _ _ hd (gainEq S c k (pivot S) hg)
          (by unfold σ sign; split <;> simp) hh h1 h2
      have he : count S (k+1) = count S k := by rw [countStep,if_neg hg,add_zero]
      rw [if_neg hg,one_mul] at hs
      rw [hs] at hh
      have hw' : W S c (k+1) = W S c k := by rw [hw,gain,if_neg hg,add_zero]
      rw [he,hw']
      refine ⟨h1,?_⟩
      by_cases hz : count S k = 0
      · have hv := peak (k+1) S c (pivot S) (lastPositive S n (k+1) _ ord hk (he.trans hz))
        have hu : 1 ≤ d*m (k+1) := ord.1.trans hv
        have hsg : σ (k+1) = 1 := by simp [σ,he,hz,sign]
        rw [hz,hsg,zero_add,fib]
        linarith [mul_nonneg hd (show 0 ≤ W S c k from sum_nonneg fun j _ => gainPos S c j)]
      have hf : fib (count S k+1) ≤ 2*fib (count S k) := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
        rw [hj,show fib (j+2) = fib j + fib (j+1) by rw [fib]]
        linarith [(fibTwice j).2]
      rw [hm,hs]
      linarith [mul_le_mul_of_nonneg_left hh hd]
  have he := extremes S c n (pivot S) (-B) B (fun x _ => abs_le.mp (hb x))
  exact (h n le_rfl).1.trans (mul_le_mul_of_nonneg_left
    (by linarith [he.1,he.2]) (by positivity))

lemma meanPos (k : ℕ) (f : Word → ℝ) (y : Word)
    (h : ∀ x, agrees k x y → 0 < f x) : 0 < mean k f y := by
  induction k generalizing y with
  | zero => exact h y (fun _ _ => rfl)
  | succ k ih =>
    rw [mean]
    exact div_pos (add_pos
      (ih y fun x hx => h x ((children _ _ _).mpr (Or.inl hx)))
      (ih _ fun x hx => h x ((children _ _ _).mpr (Or.inr hx)))) (by norm_num)

lemma nonemptyLayer (S : Spectrum) (n k : ℕ) (hk : k < n)
    (ho : ∀ y, ∃ c, ordered n y (poly S c)) : (layer S k).Nonempty := by
  let y := fun j : ℕ => decide (j < k)
  obtain ⟨c,hc⟩ := ho y
  have pos (j : ℕ) (hj : j ≤ k) (x : Word) (hx : agrees j x y) : 0 < poly S c x := by
    induction j with
    | zero =>
      have he : x = y := funext fun l => hx l (Nat.zero_le _)
      rw [he]; linarith [hc.1]
    | succ j ih =>
      rcases (children _ _ _).mp hx with h|h
      · exact ih (by omega) h
      have hh := hc.2 j (by omega) x h
      have he : y j = true := decide_eq_true hj
      simpa [he,sign] using hh
  have neg : mean k (poly S c) (turn y k) ≤ 0 := by
    have hh := meanMono k (poly S c) (fun _ => 0) (turn y k) (fun x hx => by
      have hh := hc.2 k hk x hx
      simp [sign,y] at hh
      exact hh.le)
    have hz (a : Word) (j : ℕ) : mean j (fun _ => 0) a = 0 := by
      induction j generalizing a with
      | zero => rfl
      | succ j ih => simp [mean,ih]
    rwa [hz] at hh
  apply Classical.byContradiction; intro he
  have h := diff k S c y
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,mean] at h
  linarith [meanPos k _ y (pos k le_rfl)]

lemma countLower (S : Spectrum) (n : ℕ)
    (ho : ∀ y, ∃ c, ordered n y (poly S c)) :
    2*n ≤ count S n + (S.erase ∅).card := by
  have h : 2*n ≤ count S n + ∑ k ∈ range n, (layer S k).card := by
    have hcard : count S n = ∑ k ∈ range n, if (layer S k).card=1 then 1 else 0 := by
      rw [sum_boole]; rfl
    rw [hcard,← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range n, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        have := card_pos.mpr (nonemptyLayer S n k (mem_range.mp hk) ho)
        split <;> omega
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint (layer S) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro s hi hj
    obtain ⟨he,hm⟩ := (mem_filter.mp hi).2
    obtain ⟨he',hm'⟩ := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with h1|h1
    · have h2 : i ∈ low s j := mem_inter.mpr ⟨hm,mem_range.mpr h1⟩
      simp [he'] at h2
    have h2 : j ∈ low s i := mem_inter.mpr ⟨hm',mem_range.mpr h1⟩
    simp [he] at h2
  rw [← card_biUnion hd] at h
  refine h.trans (Nat.add_le_add_left (card_le_card ?_) _)
  intro s hs
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
  exact mem_erase.mpr ⟨ne_empty_of_mem (mem_filter.mp hi).2.2,(mem_filter.mp hi).1⟩

theorem spectralBarrier (S : Spectrum) (n : ℕ) (B : ℝ)
    (ho : ∀ y, ∃ c, ordered n y (poly S c) ∧ ∀ x, |poly S c x| ≤ B) :
    fib (2*n - (S.erase ∅).card) ≤ 2*S.card*B := by
  have h := countLower S n (fun y => (ho y).imp fun _ h => h.1)
  have mono : Monotone fib := monotone_nat_of_le_succ (fun j => (fibTwice j).2)
  obtain ⟨c,hc,hb⟩ := ho (pivot S)
  exact (mono (show 2*n-(S.erase ∅).card ≤ count S n by omega)).trans
    (obstruction S c n hc B hb)

/-- Affine parity encoders allow a constant and one signed character per output. -/
theorem parityBarrier {G : Type} [Fintype G] (masks : G → Mask) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (ho : ∀ y, ∃ (a : ℝ) (w : G → ℝ),
      let f := fun x => a + ∑ j, w j * chi (masks j) x
      ordered n y f ∧ ∀ x, |f x| ≤ B) :
    fib (2*n - Fintype.card G) ≤ 2*((Fintype.card G:ℝ)+1)*B := by
  let S := insert (∅ : Mask) (univ.image masks)
  have hc : S.card ≤ Fintype.card G + 1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans card_univ.le) 1)
  have hh : (S.erase ∅).card ≤ Fintype.card G := by
    rw [card_erase_of_mem (show (∅ : Mask) ∈ S by simp [S])]
    omega
  have hex (y : Word) : ∃ c, ordered n y (poly S c) ∧ ∀ x, |poly S c x| ≤ B := by
    obtain ⟨a,w,h⟩ := ho y
    let c := fun s : Mask => (if s=∅ then a else 0) +
      ∑ j ∈ univ.filter (fun j => masks j = s), w j
    have eq : poly S c = fun x => a + ∑ j, w j * chi (masks j) x := by
      funext x
      simp only [poly,c,add_mul,sum_add_distrib]
      congr 1
      · rw [sum_eq_single (∅ : Mask)]
        · simp [chi]
        · intro i _ hi; simp [hi]
        simp [S]
      rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=masks)
        (fun j hj => mem_insert_of_mem (mem_image_of_mem masks hj))]
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    exact ⟨c,by rw [eq]; exact h⟩
  have mono : Monotone fib := monotone_nat_of_le_succ (fun j => (fibTwice j).2)
  exact ((mono (Nat.sub_le_sub_left hh _)).trans (spectralBarrier S n B hex)).trans
    (mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast hc) hB)
