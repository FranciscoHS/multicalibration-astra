import Transition

noncomputable section
namespace MC.Critical
open Finset
variable {G I : Type} [Fintype G] [Fintype I]

def dist (q : G → ℝ) (x y : G → Bool) :=
  ∑ g, if x g = y g then 0 else q g

def flipAt [DecidableEq G] (x : G → Bool) (s : Finset G) (g : G) :=
  if g ∈ s then !(x g) else x g

lemma collision [DecidableEq G] (q : G → ℝ) (hq : ∀ g, 0 ≤ q g)
    (x y : G → Bool) (s t : Finset G) (h : flipAt x s = flipAt y t) :
    dist q x y ≤ ∑ g ∈ s, q g + ∑ g ∈ t, q g := by
  have eq (a : Finset G) : ∑ g ∈ a, q g = ∑ g, if g ∈ a then q g else 0 := by
    rw [← sum_filter]; simp
  rw [eq s, eq t, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  have he := congrFun h g
  by_cases hs : g ∈ s <;> by_cases ht : g ∈ t
  · simp [hs,ht]; split <;> linarith [hq g]
  · simp [hs,ht]; split <;> linarith [hq g]
  · simp [hs,ht]; split <;> linarith [hq g]
  · simp [flipAt,hs,ht] at he
    simp [hs,ht,he]

lemma light (q : G → ℝ) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (N : ℕ) (hn : Fintype.card G = N) (hp : 0 < N) :
    N / 2 ≤ (univ.filter fun g => q g ≤ 2/(N:ℝ)).card := by
  let s := univ.filter fun g => ¬ q g ≤ 2/(N:ℝ)
  have he : (s.card:ℝ) * (2/N : ℝ) ≤ 1 := by
    calc
      _ = ∑ _g ∈ s, (2/N : ℝ) := by simp
      _ ≤ ∑ g ∈ s, q g := sum_le_sum fun g hg =>
        (lt_of_not_ge (mem_filter.mp hg).2).le
      _ ≤ ∑ g, q g := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => hq g)
      _ = 1 := ht
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < N), one_mul] at he
  have h2 : s.card * 2 ≤ N := by exact_mod_cast he
  have hc := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset G))
    (fun g => q g ≤ 2/(N:ℝ))
  rw [card_univ,hn] at hc
  change _ + s.card = N at hc
  omega

/-- Pack disjoint sets obtained by flipping t light coordinates. -/
theorem packing (q : G → ℝ) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (N t : ℕ) (hn : Fintype.card G = N) (hp : 0 < N)
    (x : I → G → Bool)
    (sep : ∀ i j, i ≠ j → 4*(t:ℝ)/N < dist q (x i) (x j)) :
    Fintype.card I * (N/2).choose t ≤ 2^N := by
  classical
  let s := univ.filter fun g => q g ≤ 2/(N:ℝ)
  let A := s.powersetCard t
  have small (a : ↥A) : ∑ g ∈ a.val, q g ≤ (t:ℝ)*(2/N) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp a.property
    calc
      _ ≤ ∑ _g ∈ a.val, (2/N:ℝ) := sum_le_sum fun g hg => (mem_filter.mp (hs hg)).2
      _ = _ := by simp [hc]
  let f : I × ↥A → G → Bool := fun p => flipAt (x p.1) p.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change flipAt (x i) a.val = flipAt (x j) b.val at he
    have hij : i = j := by
      by_contra hne
      have hh := collision q hq _ _ _ _ he
      apply not_le.mpr (sep i j hne)
      exact hh.trans ((add_le_add (small a) (small b)).trans (by apply le_of_eq; ring))
    subst j
    have hab : a = b := by
      apply Subtype.ext
      ext g
      have hh := congrFun he g
      by_cases ha : g ∈ a.val <;> by_cases hb : g ∈ b.val <;>
        cases hx : x i g <;> simp_all only [flipAt,ha,hb,hx,if_true,if_false,Bool.not_true,
          Bool.not_false, Bool.false_eq_true, not_false_eq_true, iff_self] <;> contradiction
    rw [hab]
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,hn] at hc
  unfold A at hc
  rw [card_powersetCard] at hc
  exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose t (light q hq ht N hn hp))).trans hc

variable {V : Type} [Fintype V]
open Classical in
def atom (v : V) : Law V where
  p w := if v = w then 1 else 0
  pos _ := by split <;> norm_num
  total := by simp

lemma atAtom (v : V) (f : V → ℝ) : avg (atom v) f = f v := by
  classical
  simp [avg,atom]

/-- Minimax for one uncertain mean. Only two forecasts are needed. -/
theorem interval (v s : V → ℝ) (l u r : ℝ) (hlu : l ≤ u) (hr : 0 ≤ r)
    (cover : ∀ z ∈ Set.Icc l u, ∃ i, (v i - z)*s i ≤ r) :
    ∃ p : Law V, ∀ z ∈ Set.Icc l u, avg p (fun i => (v i-z)*s i) ≤ r := by
  classical
  by_cases pure : ∃ i, ∀ z ∈ Set.Icc l u, (v i-z)*s i ≤ r
  · obtain ⟨i,hi⟩ := pure
    exact ⟨atom i,fun z hz => by rw [atAtom]; exact hi z hz⟩
  push_neg at pure
  have nz (i) : s i ≠ 0 := by
    obtain ⟨z,_,hz⟩ := pure i
    intro he
    rw [he,mul_zero] at hz
    exact not_lt.mpr hr hz
  let d := fun i => v i - r/s i
  have eq (i) (z : ℝ) : (v i-z)*s i = r+(d i-z)*s i := by
    unfold d
    field_simp [nz i]
    ring
  have pos (i) (hp : 0 < s i) : l < d i := by
    obtain ⟨z,⟨hl,_⟩,hz⟩ := pure i
    rw [eq] at hz
    apply lt_of_not_ge; intro h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans hl)) hp.le]
  have neg (i) (hn : s i < 0) : d i < u := by
    obtain ⟨z,⟨_,hu⟩,hz⟩ := pure i
    rw [eq] at hz
    apply lt_of_not_ge; intro h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hu.trans h)) hn.le]
  have P : (univ.filter fun i => 0 < s i).Nonempty := by
    obtain ⟨i,hi⟩ := cover u ⟨hlu,le_rfl⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases lt_or_gt_of_ne (nz i) with hh|hh
    · rw [eq] at hi
      linarith [mul_pos_of_neg_of_neg (sub_neg.mpr (neg i hh)) hh]
    exact hh
  have Q : (univ.filter fun i => s i < 0).Nonempty := by
    obtain ⟨i,hi⟩ := cover l ⟨le_rfl,hlu⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases lt_or_gt_of_ne (nz i) with hh|hh
    · exact hh
    rw [eq] at hi
    linarith [mul_pos (sub_pos.mpr (pos i hh)) hh]
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ d P
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ d Q
  have hp := (mem_filter.mp hi).2
  have hn := (mem_filter.mp hj).2
  have hd : d i ≤ d j := by
    apply le_of_not_gt; intro h
    let z := (max l (d j) + min u (d i))/2
    have hu := neg j hn
    have hl := pos i hp
    have hab : max l (d j) ≤ min u (d i) :=
      max_le (le_min hlu hl.le) (le_min hu.le h.le)
    have hzl : l ≤ z := by unfold z; linarith [le_max_left l (d j)]
    have hzu : z ≤ u := by unfold z; linarith [min_le_left u (d i)]
    have hzi : z < d i := by
      have hh : max l (d j) < d i := max_lt hl h
      exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((add_lt_add_of_lt_of_le hh (min_le_right u (d i))).trans_eq (by ring))
    have hzj : d j < z := by
      have hh : d j < min u (d i) := lt_min hu h
      exact (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two]; exact add_lt_add_of_le_of_lt (le_max_right l (d j)) hh)
    obtain ⟨k,hk⟩ := cover z ⟨hzl,hzu⟩
    rw [eq] at hk
    rcases lt_or_gt_of_ne (nz k) with hkn|hkp
    · have hlt := lt_of_le_of_lt (hmax k (mem_filter.mpr ⟨mem_univ _,hkn⟩)) hzj
      linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hkn]
    have hlt := lt_of_lt_of_le hzi (hmin k (mem_filter.mpr ⟨mem_univ _,hkp⟩))
    linarith [mul_pos (sub_pos.mpr hlt) hkp]
  have ht : 0 < -s j + s i := by linarith
  refine ⟨blend (atom i) (atom j) (-s j) (s i) (by linarith) hp.le ht,fun z _ => ?_⟩
  rw [atBlend,atAtom,atAtom,div_le_iff₀ ht,eq,eq]
  nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hn.le) hp.le) (sub_nonneg.mpr hd)]

open scoped Classical
lemma net (s : Finset I) (a : I → ℝ) (r : ℝ) :
    ∃ b : Finset I, b ⊆ s ∧ (∀ i ∈ b, ∀ j ∈ b, i ≠ j → r < |a i-a j|) ∧
      ∀ i ∈ s, ∃ j ∈ b, |a i-a j| ≤ r ∨ i = j := by
  let P (b : Finset I) := ∀ i ∈ b, ∀ j ∈ b, i ≠ j → r < |a i-a j|
  have he : (s.powerset.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ card he
  obtain ⟨hs,hp⟩ := mem_filter.mp hb
  refine ⟨b,mem_powerset.mp hs,hp,?_⟩
  intro i hi
  by_cases ii : i ∈ b
  · exact ⟨i,ii,Or.inr rfl⟩
  by_contra hn
  push_neg at hn
  have ins : P (insert i b) := by
    intro x hx y hy hne
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with h|hy
    · exact (hne h.symm).elim
    · exact (hn y hy).1
    · subst y; rw [abs_sub_comm]; exact (hn x hx).1
    exact hp x hx y hy hne
  have hh := hmax (insert i b) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hs)),ins⟩)
  rw [card_insert_of_not_mem ii] at hh
  omega

omit [Fintype V] in
lemma separated (q : G → ℝ) (F : V → (G → Bool) → ℝ)
    (lip : ∀ v x y, F v x - F v y ≤ dist q x y)
    (v : V → ℝ) (x y : G → Bool) (a b h r c : ℝ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (gap : h < b-a) (hcr : c*h ≤ r)
    (hx : ∀ i, r < (v i-a)*F i x) (hy : ∀ i, r < (v i-b)*F i y)
    (grid : ∃ i, a ≤ v i ∧ v i ≤ a+h) :
    c < dist q x y := by
  obtain ⟨i,hl,hu⟩ := grid
  have hh : c < F i x := by
    apply lt_of_not_ge
    intro hn
    nlinarith [hx i,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right (show v i-a ≤ h by linarith) hc]
  have hneg : F i y < 0 := by
    apply lt_of_not_ge
    intro hn
    nlinarith [hy i,mul_nonpos_of_nonpos_of_nonneg (show v i-b ≤ 0 by linarith) hn]
  linarith [lip i x y]

def mass (P : Law I) (s : Finset I) := ∑ i ∈ s, P.p i

def ball (a : I → ℝ) (r : ℝ) (j : I) := univ.filter fun i => |a i-a j| ≤ r

lemma coverMass (P : Law I) (a : I → ℝ) (s b : Finset I) (r L : ℝ)
    (hc : ∀ i ∈ s, ∃ j ∈ b, |a i-a j| ≤ r)
    (hl : ∀ j ∈ b, mass P (ball a r j) ≤ L) :
    mass P s ≤ b.card * L := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ b, if |a i-a j| ≤ r then P.p i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hij⟩ := hc i hi
      exact (le_of_eq (if_pos hij).symm).trans
        (single_le_sum (f := fun k => if |a i-a k| ≤ r then P.p i else 0)
          (fun k _ => by dsimp; split; exact P.pos i; exact le_rfl) hj)
    _ ≤ ∑ _j ∈ b, L := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      refine le_trans ?_ (hl j hj)
      unfold mass ball
      rw [sum_filter]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      split; exact P.pos i; exact le_rfl
    _ = _ := by simp

structure Mesh (P : Law I) (a : I → ℝ) (v : V → ℝ) (h H r L : ℝ) : Prop where
  zero : ∃ k, v k = 0
  unit : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  coarse : ∀ z ∈ Set.Icc (0:ℝ) 1, ∃ k, z ≤ v k ∧ v k ≤ z+h
  fine : ∀ i, L < mass P (ball a (3*H) i) →
    ∀ z ∈ Set.Icc (0:ℝ) 1, |z-a i| ≤ H → ∃ k, z ≤ v k ∧ v k ≤ z+r

def uncertain (a H : ℝ) := Set.Icc (max 0 (a-H)) (min 1 (a+H))

lemma inside {a H z : ℝ} (hz : z ∈ uncertain a H) :
    z ∈ Set.Icc (0:ℝ) 1 ∧ |z-a| ≤ H := by
  obtain ⟨h1,h2⟩ := hz
  obtain ⟨hl,ha⟩ := max_le_iff.mp h1
  obtain ⟨hu,hb⟩ := le_min_iff.mp h2
  exact ⟨⟨hl,hu⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

omit [Fintype V] in
lemma gridCost (v s : V → ℝ) (hs : ∀ i, |s i| ≤ 1)
    (z r : ℝ) (h : ∃ k, z ≤ v k ∧ v k ≤ z+r) :
    ∃ k, (v k-z)*s k ≤ r := by
  obtain ⟨k,hl,hr⟩ := h
  refine ⟨k,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (hs k)).2 (sub_nonneg.mpr hl)]

omit [Fintype V] in
theorem hardBound (P : Law I) (a : I → ℝ) (v : V → ℝ) (h H r L : ℝ)
    (mesh : Mesh P a v h H r L) (hh : 0 ≤ h) (hH : h ≤ H) (hr : 0 ≤ r)
    (hl : 0 ≤ L) (q : G → ℝ) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (N t : ℕ) (hn : Fintype.card G = N) (hp : 0 < N)
    (scale : 4*(t:ℝ)/N * h ≤ r)
    (x : I → G → Bool) (F : V → (G → Bool) → ℝ)
    (lip : ∀ k y z, F k y - F k z ≤ dist q y z)
    (hs : ∀ k y, |F k y| ≤ 1)
    (s : Finset I) (z : I → ℝ)
    (hz : ∀ i ∈ s, z i ∈ uncertain (a i) H)
    (bad : ∀ i ∈ s, ∀ k, r < (v k-z i)*F k (x i)) :
    mass P s * ((N/2).choose t : ℝ) ≤ (2:ℝ)^N * L := by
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
  have pair (i j : ↥b) (hij : 3*H < a j-a i) :
      4*(t:ℝ)/N < dist q (x i) (x j) := by
    obtain ⟨hu,ha⟩ := inside (hz i (hb i.property))
    have hj := (inside (hz j (hb j.property))).2
    exact separated q F lip v _ _ (z i) (z j) h r _ (by positivity) hr
      (by linarith [(abs_le.mp ha).2,(abs_le.mp hj).1]) scale
      (bad i (hb i.property)) (bad j (hb j.property)) (mesh.coarse _ hu)
  have num : b.card * (N/2).choose t ≤ 2^N := by
    rw [← Fintype.card_coe]
    apply packing q hq ht N t hn hp (fun i : ↥b => x i)
    intro i j hij
    have hh' := hsep _ i.property _ j.property (fun e => hij (Subtype.ext e))
    rcases lt_or_ge (a i) (a j) with hab|hab
    · rw [abs_of_neg (sub_neg.mpr hab)] at hh'
      exact pair i j (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hh'
    have sym : dist q (x i) (x j) = dist q (x j) (x i) := by
      unfold dist; simp_rw [@eq_comm Bool (x i _) (x j _)]
    rw [sym]; exact pair j i hh'
  have nr : (b.card:ℝ) * ((N/2).choose t : ℝ) ≤ (2:ℝ)^N := by exact_mod_cast num
  calc
    _ ≤ b.card * L * ((N/2).choose t : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = b.card * ((N/2).choose t : ℝ) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right nr hl

/-- The learner chooses p and a per-cell loss cap without knowing the true means. -/
theorem robust (P : Law I) (a : I → ℝ) (v : V → ℝ) (h H r L : ℝ)
    (mesh : Mesh P a v h H r L) (hh : 0 ≤ h) (hH : h ≤ H) (hr : 0 ≤ r)
    (hl : 0 ≤ L) (q : G → ℝ) (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (N t : ℕ) (hn : Fintype.card G = N) (hp : 0 < N)
    (scale : 4*(t:ℝ)/N * h ≤ r)
    (htn : t ≤ N/2)
    (x : I → G → Bool) (F : V → (G → Bool) → ℝ)
    (lip : ∀ k y z, F k y - F k z ≤ dist q y z)
    (hs : ∀ k y, |F k y| ≤ 1)
    (limit : h * (2:ℝ)^N * L ≤ r * ((N/2).choose t : ℝ) ∨
      ∀ (s : Finset I) (z : I → ℝ), (∀ i ∈ s, z i ∈ uncertain (a i) H) →
      (∀ i ∈ s, ∀ k, r < (v k-z i)*F k (x i)) → mass P s * h ≤ r) :
    ∃ p : I → Law V, ∃ b : I → ℝ, avg P b ≤ 2*r ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ h) ∧ ∀ i, ∀ z ∈ uncertain (a i) H,
        avg (p i) (fun k => (v k-z)*F k (x i)) ≤ b i := by
  let bad (i : I) := ∃ z ∈ uncertain (a i) H, ∀ k, r < (v k-z)*F k (x i)
  let s := univ.filter bad
  have hw (i : I) : ∃ z, i ∈ s → z ∈ uncertain (a i) H ∧ ∀ k, r < (v k-z)*F k (x i) := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz,hk⟩ := (mem_filter.mp hi).2
      exact ⟨z,fun _ => ⟨hz,hk⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using hw
  have hm := hardBound P a v h H r L mesh hh hH hr hl q hq ht N t hn hp scale x F lip hs
    s z (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)
  have hc : mass P s * h ≤ r := by
    rcases limit with limit|alt
    case inr => exact alt s z (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (N/2).choose t by
      exact_mod_cast Nat.choose_pos htn)
    linarith [mul_le_mul_of_nonneg_left hm hh]
  let b := fun i => if i ∈ s then h else min h r
  have bounds (i) : 0 ≤ b i ∧ b i ≤ h := by
    unfold b
    split
    · exact ⟨hh,le_rfl⟩
    exact ⟨le_min hh hr,min_le_left _ _⟩
  have cost : avg P b ≤ 2*r := by
    calc
      _ ≤ ∑ i, (P.p i*r + if i ∈ s then P.p i*h else 0) := by
        apply sum_le_sum
        intro i _
        unfold b
        by_cases hi : i ∈ s
        · rw [if_pos hi,if_pos hi]; linarith [mul_nonneg (P.pos i) hr]
        rw [if_neg hi,if_neg hi,add_zero]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (P.pos i)
      _ = r + mass P s * h := by
        rw [sum_add_distrib,← sum_filter,← sum_mul,P.total,one_mul,← sum_mul]
        simp [mass]
      _ ≤ _ := by linarith
  have resp (i : I) : ∃ p : Law V, ∀ y ∈ uncertain (a i) H,
      avg p (fun k => (v k-y)*F k (x i)) ≤ b i := by
    have hu := mesh.unit i
    apply interval v (fun k => F k (x i)) _ _ _ _ (bounds i).1
    · intro y hy
      obtain ⟨k,hk⟩ := gridCost v (fun k => F k (x i)) (fun k => hs k _) _ _
        (mesh.coarse y (inside hy).1)
      unfold b
      split
      · exact ⟨k,hk⟩
      rename_i hi
      rcases le_total h r with he|he
      · rw [min_eq_left he]; exact ⟨k,hk⟩
      rw [min_eq_right he]
      by_contra hn'
      push_neg at hn'
      exact hi (mem_filter.mpr ⟨mem_univ _,y,hy,hn'⟩)
    exact max_le (le_min zero_le_one (by linarith [hu.1]))
      (le_min (by linarith [hu.2]) (by linarith))
  choose p hp' using resp
  exact ⟨p,b,cost,bounds,hp'⟩
