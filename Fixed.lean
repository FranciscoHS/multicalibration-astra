import Large
noncomputable section
namespace MC.Fixed
open Finset Real
open scoped Classical
variable {G : Type} [Fintype G]

abbrev Pattern (G : Type) := {x : G → Bool // x ≠ fun _ => false}
def groups (j : G) (x : Pattern G) := x.val j

theorem dimension (G : Type) [Fintype G] :
    Fintype.card (Pattern G) = 2^Fintype.card G - 1 := by
  unfold Pattern; rw [Fintype.card_subtype_compl (fun x : G → Bool => x = fun _ => false),
    Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_bool]

instance [Nonempty G] : Nonempty (Pattern G) :=
  ⟨⟨fun _ => true, by
    intro h
    obtain ⟨i⟩ := ‹Nonempty G›
    have hh : true = false := congrFun h i; contradiction⟩⟩

def ones (i : Pattern G) := univ.filter (fun j => groups j i)
def size (i : Pattern G) : ℝ := (ones i).card
def center (w : G → ℝ) (i : Pattern G) := (∑ j ∈ ones i, w j) / size i

lemma sizePos (i : Pattern G) : 1 ≤ size i := by
  have hh : (ones i).Nonempty := by
    by_contra h
    apply i.property
    funext j
    cases hj : i.val j
    · rfl
    exact False.elim (h ⟨j, by simp [ones,groups,hj]⟩)
  unfold size; exact_mod_cast (show 1 ≤ (ones i).card from card_pos.mpr hh)

lemma centerRange (w : G → ℝ) (hw : ∀ j, 1/4 ≤ w j ∧ w j < 1/2) (i : Pattern G) :
    1/4 ≤ center w i ∧ center w i ≤ 1/2 := by
  have hp : 0 < size i := by linarith [sizePos i]
  rw [center,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · simpa [size,mul_comm] using sum_le_sum (s := ones i) (fun j _ => (hw j).1)
  simpa [size,mul_comm] using sum_le_sum (s := ones i) (fun j _ => (hw j).2.le)

abbrev Pair (G : Type) := {p : Pattern G × Pattern G // p.1 ≠ p.2}

lemma generic (s : Finset (Pair G)) :
    ∃ w : G → ℝ, (∀ j, 1/4 ≤ w j ∧ w j < 1/2) ∧
      ∀ p ∈ s, center w p.val.1 ≠ center w p.val.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1/4,by intro; norm_num,by simp⟩
  | insert p s _ ih =>
    obtain ⟨w,hw,hs⟩ := ih
    obtain ⟨j,hj⟩ : ∃ j, groups j p.val.1 ≠ groups j p.val.2 := by
      by_contra! h
      exact p.property (Subtype.ext (funext h))
    let a := fun i : Pattern G => (if groups j i then (1:ℝ) else 0) / size i
    have ha : a p.val.1 ≠ a p.val.2 := by
      have h1 : 0 < size p.val.1 := by linarith [sizePos p.val.1]
      have h2 : 0 < size p.val.2 := by linarith [sizePos p.val.2]
      unfold a
      cases h : groups j p.val.1 <;> cases k : groups j p.val.2 <;>
        simp_all only [Bool.false_eq_true,if_false,if_true,zero_div,ne_eq,not_true_eq_false]
      all_goals positivity
    let bad := fun q : Pair G => (center w q.val.2 - center w q.val.1) / (a q.val.1 - a q.val.2)
    obtain ⟨r,⟨hr,hr'⟩,avoid⟩ := (Set.Ioo_infinite (show 0 < 1/2 - w j by
      linarith [hw j])).exists_not_mem_finset ((insert p s).image bad)
    let w' := fun k => w k + if j = k then r else 0
    have eq (i : Pattern G) : center w' i = center w i + r * a i := by
      simp only [center,w',sum_add_distrib, add_div,a]
      by_cases h : groups j i <;> simp [ones,h,div_eq_mul_inv]
    refine ⟨w', ?_, ?_⟩
    · intro k
      unfold w'
      split
      · subst k; constructor <;> linarith [hw j]
      simpa using hw k
    intro q hq h
    rw [eq,eq] at h
    by_cases hz : a q.val.1 = a q.val.2
    · rcases mem_insert.mp hq with rfl|hs'
      · exact ha hz
      exact hs q hs' (by rw [hz] at h; linarith)
    apply avoid
    refine mem_image.mpr ⟨q,hq,?_⟩
    unfold bad
    rw [div_eq_iff (sub_ne_zero.mpr hz)]
    linarith

lemma design (G : Type) [Fintype G] [Nonempty G] :
    ∃ (c : Pattern G → ℝ) (a B : ℝ), 0 < a ∧ a ≤ 1/8 ∧ 0 < B ∧
      (∀ i, 1/4 ≤ c i ∧ c i ≤ 1/2) ∧
      ∀ t : Pattern G → ℝ, (∀ i, |t i - c i| ≤ a) → cuts groups t B := by
  obtain ⟨w,hw,hs⟩ := generic (G := G) univ
  let c := center w
  have hc := centerRange w hw
  obtain ⟨a,ha,ha',gap⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1/8 ∧
      ∀ i j, i ≠ j → 4*a ≤ |c i - c j| := by
    let dist := fun p : Pair G => |c p.val.1 - c p.val.2| / 4
    let s := insert (1/8 : ℝ) (univ.image dist)
    obtain ⟨a,hin,hm⟩ := exists_min_image s id (by exact ⟨1/8,mem_insert_self ..⟩)
    refine ⟨a,?_,hm _ (mem_insert_self ..),?_⟩
    · rcases mem_insert.mp hin with rfl|h
      · norm_num
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hs p hp))) (by norm_num)
    intro i j h
    have hh : a ≤ |c i - c j| / 4 := hm _ (mem_insert_of_mem
      (mem_image.mpr ⟨⟨(i,j),h⟩,mem_univ _,rfl⟩))
    linarith
  refine ⟨c,a,∑ _j : G, 1/a,ha,ha',by simp; positivity,hc,?_⟩
  intro t ht
  refine ⟨fun _ => 1/a,fun _ => by positivity,le_rfl,?_⟩
  intro r
  let L := univ.filter (fun i => t i ≤ r)
  obtain ⟨z,hz,hz',hl,hr⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      (∀ i, t i ≤ r → a ≤ z - c i) ∧ (∀ i, r < t i → a ≤ c i - z) := by
    by_cases h : L.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image L c h
      have ht' := (mem_filter.mp hi).2
      have ci : 1/4 ≤ c i ∧ c i ≤ 1/2 := hc i
      refine ⟨c i + a,by linarith,by linarith,?_,?_⟩
      · intro j hj
        linarith [hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)]
      intro j hj
      have hd := gap i j (by intro h; subst j; linarith)
      rcases le_abs.mp hd with h|h
      · linarith [abs_le.mp (ht i),abs_le.mp (ht j)]
      linarith
    refine ⟨0,le_rfl,by norm_num,fun i hi => False.elim
      (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩),?_⟩
    intro i _
    have ci : 1/4 ≤ c i ∧ c i ≤ 1/2 := hc i
    linarith
  refine ⟨fun j => (z-w j)/a,?_,?_⟩
  · intro j
    rw [abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hw j])) ha.le
  intro i
  have hsize := sizePos i
  have hpos : 0 < size i := by linarith
  have id : (∑ j, if groups j i then (z-w j)/a else 0) = (z-c i)*size i/a := by
    rw [← sum_filter]
    change ∑ j ∈ ones i, (z-w j)/a = _
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (size i * z - ∑ j ∈ ones i, w j) * _ = _
    unfold c center
    field_simp
    ring
  rw [id]
  rcases le_or_gt (t i) r with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_mul_of_one_le_left (sub_nonneg.mpr h)
    rw [le_div_iff₀ ha]
    nlinarith [hl i h]
  rw [abs_of_neg (sub_neg.mpr h)]
  have hh : (z - c i) * size i / a ≤ -1 := by
    rw [div_le_iff₀ ha]
    nlinarith [hr i h]
  simpa using mul_le_mul_of_nonpos_right hh (sub_nonpos.mpr h.le)

variable [Nonempty G]

def succeeds (T : ℕ) (ε : ℝ) (L : Learner (Pattern G)) :=
  ∀ (t : Pattern G → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1),
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ wins L (uniform _) groups t ht ε n

theorem fixedLower (G : Type) [Fintype G] [Nonempty G] :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (ε : ℝ) (L : Learner (Pattern G)),
      0 < T → 0 < ε → succeeds T ε L →
      let k := 2^Fintype.card G - 1
      C ≤ (T:ℝ)^(k+2) * ε^(2*k) := by
  obtain ⟨c,a,B,ha,ha',hb,hc,hcuts⟩ := design G
  let k := Fintype.card (Pattern G)
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  let D := 3 * k * B
  have hd : 0 < D := by unfold D; positivity
  let R := 9 * exp (16*a^2)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨((4*a^k)/(R*D^k))^2,by positivity,?_⟩
  intro T ε L hT he hs
  have hp : (0:ℝ) < T := by positivity
  have ht := sqrt_pos_of_pos hp
  have ht' : 1 ≤ √(T:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hT)
  let r := a / √(T:ℝ)
  let s := D * ε
  have hsp : 0 < s := by unfold s; positivity
  have hrp : 0 < r := div_pos ha ht
  have hra : r ≤ a := div_le_self ha.le ht'
  let m := ⌊r/s⌋₊ + 1
  let u := fun (θ : Pattern G → Fin m) (i : Pattern G) => c i + (θ i).val * s
  have hu (θ : Pattern G → Fin m) (i : Pattern G) : |u θ i - c i| ≤ r := by
    have hh : ((θ i).val:ℝ) ≤ (⌊r/s⌋₊:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (θ i).isLt
    have h := hh.trans (Nat.floor_le (by positivity : 0 ≤ r/s))
    unfold u
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
    exact (le_div_iff₀ hsp).mp h
  have hv (θ : Pattern G → Fin m) (i : Pattern G) : 0 ≤ u θ i ∧ u θ i ≤ 1 := by
    constructor <;> linarith [abs_le.mp (hu θ i),hc i]
  have sep (θ φ : Pattern G → Fin m) (hne : θ ≠ φ) :
      ∃ i, 2 * (B*ε) < |(uniform _).p i * (u θ i - u φ i)| := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    refine ⟨i,?_⟩
    have hh : s ≤ |u θ i - u φ i| := by
      unfold u
      rw [le_abs]
      rcases lt_or_gt_of_ne (show (θ i).val ≠ (φ i).val from fun h => hi (Fin.ext h)) with h|h
      · right
        have h' : ((θ i).val:ℝ) + 1 ≤ (φ i).val := by exact_mod_cast h
        linarith [mul_le_mul_of_nonneg_right h' hsp.le]
      left
      have h' : ((φ i).val:ℝ) + 1 ≤ (θ i).val := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' hsp.le]
    change _ < |1/(k:ℝ) * _|
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hk),one_div, inv_mul_eq_div,lt_div_iff₀ hk]
    unfold s D at hh
    linarith [show 0 < (k:ℝ)*B*ε by positivity]
  have hh := cutPacking (uniform _) groups u c hv
    (by intro i; exact ⟨(hc i).1,by linarith [hc i]⟩) r hu ε B he.le
    (fun θ => hcuts _ fun i => (hu θ i).trans hra) sep T L (fun θ => hs _ (hv θ))
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hh
  have hid : (T:ℝ)*(16*r^2) = 16*a^2 := by
    unfold r
    rw [div_pow,sq_sqrt hp.le]
    field_simp
  rw [hid] at hh
  have hm : r/s ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hpow : 4 * (r/s)^k ≤ R*T := by
    unfold R k
    linarith [pow_le_pow_left₀ (by positivity) hm (Fintype.card (Pattern G))]
  have hh' : 4*a^k/(R*D^k) ≤ (T:ℝ) * (√(T:ℝ))^k * ε^k := by
    unfold r s at hpow
    rw [div_pow,div_pow,mul_pow] at hpow
    field_simp at hpow ⊢
    rw [div_le_iff₀ (by positivity)] at hpow ⊢
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hh' 2
  dsimp only
  rw [← dimension G]
  change _ ≤ (T:ℝ)^(k+2) * ε^(2*k)
  rw [mul_pow (_ * _) (ε^k),mul_pow (T:ℝ),← pow_mul (√(T:ℝ)), Nat.mul_comm k, pow_mul,sq_sqrt hp.le,← pow_mul] at hsq
  rw [pow_add,Nat.mul_comm 2]
  linarith
end MC.Fixed
