import Critical

noncomputable section
namespace MC.Critical
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def strip (a r w : ℝ) :=
  (range (⌈w/r⌉₊+1)).image fun k : ℕ => min (1:ℝ) (max 0 (a+k*r))

lemma stripCard (a r w : ℝ) (hr : 0 < r) (hw : 0 ≤ w) :
    ((strip a r w).card:ℝ) ≤ w/r+2 := by
  have hc : (strip a r w).card ≤ ⌈w/r⌉₊+1 :=
    card_image_le.trans (card_range _).le
  have hc' : ((strip a r w).card:ℝ) ≤ (⌈w/r⌉₊:ℝ)+1 := by exact_mod_cast hc
  linarith [Nat.ceil_lt_add_one (div_nonneg hw hr.le)]

lemma stripUnit (a r w v : ℝ) (hv : v ∈ strip a r w) : 0 ≤ v ∧ v ≤ 1 := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hv
  exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma stripCover (a r w z : ℝ) (hr : 0 < r) (hu : z ∈ Set.Icc (0:ℝ) 1)
    (hz : a ≤ z) (hw : z ≤ a+w) :
    ∃ v ∈ strip a r w, z ≤ v ∧ v ≤ z+r := by
  let k := ⌈(z-a)/r⌉₊
  have hk : k ≤ ⌈w/r⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hr.le)
  have hlo := (div_le_iff₀ hr).mp (Nat.le_ceil ((z-a)/r))
  have hhi : (k:ℝ) < (z-a)/r + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hz) hr.le)
  have hh := (lt_div_iff₀ hr).mp (show (k:ℝ)-1 < (z-a)/r by linarith)
  refine ⟨_,mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩,
    le_min hu.2 (le_max_of_le_right ?_),min_le_of_right_le (max_le ?_ ?_)⟩
  · change z ≤ a+(k:ℝ)*r
    change z-a ≤ (k:ℝ)*r at hlo
    linarith
  · linarith [hu.1]
  linarith

lemma denseCount (P : Law I) (a : I → ℝ) (H L : ℝ) (b : Finset I)
    (sep : ∀ i ∈ b, ∀ j ∈ b, i ≠ j → 6*H < |a i-a j|)
    (large : ∀ j ∈ b, L < mass P (ball a (3*H) j)) :
    b.card * L ≤ (1:ℝ) := by
  have dis : (↑b : Set I).PairwiseDisjoint (ball a (3*H)) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro k hki hkj
    have h1 := abs_le.mp (mem_filter.mp hki).2
    have h2 := abs_le.mp (mem_filter.mp hkj).2
    exact not_le.mpr (sep i hi j hj hij) (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc
    _ = ∑ _j ∈ b, L := by simp
    _ ≤ ∑ j ∈ b, ∑ i ∈ ball a (3*H) j, P.p i :=
      sum_le_sum fun j hj => (large j hj).le
    _ = ∑ i ∈ b.biUnion (ball a (3*H)), P.p i := (sum_biUnion dis).symm
    _ ≤ ∑ i, P.p i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => P.pos i)
    _ = 1 := P.total

theorem makeMesh (P : Law I) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (h H r L : ℝ) (hh : 0 < h) (hH : h ≤ H) (hr : 0 < r) (hl : 0 < L) :
    ∃ s : Finset ℝ, (∀ v ∈ s, 0 ≤ v ∧ v ≤ 1) ∧
      (s.card:ℝ) ≤ 1/h+2+(14*H/r+2)/L ∧ Mesh P a (fun v : ↥s => v.val) h H r L := by
  let d := univ.filter fun i => L < mass P (ball a (3*H) i)
  obtain ⟨b,hb,hsep,hnet⟩ := net d a (6*H)
  let f := fun j => strip (a j-7*H) r (14*H)
  let s := strip 0 h 1 ∪ b.biUnion f
  refine ⟨s,?_,?_,?_,ha,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h1|h2
    · exact stripUnit _ _ _ _ h1
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h2
    exact stripUnit _ _ _ _ hj
  · have hd := denseCount P a H L b hsep (fun j hj => (mem_filter.mp (hb hj)).2)
    have hc : s.card ≤ (strip 0 h 1).card + ∑ j ∈ b, (f j).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _)
    have hc' : (s.card:ℝ) ≤ ((strip 0 h 1).card:ℝ) + ∑ j ∈ b, ((f j).card:ℝ) := by
      exact_mod_cast hc
    apply hc'.trans
    apply add_le_add (stripCard _ _ _ hh zero_le_one)
    calc
      _ ≤ ∑ _j ∈ b, (14*H/r+2) := sum_le_sum fun j _ =>
        stripCard _ _ _ hr (by linarith)
      _ = b.card * (14*H/r+2) := by simp; ring
      _ ≤ _ := (le_div_iff₀ hl).mpr (by
        have h0 : 0 < H := lt_of_lt_of_le hh hH
        linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ 14*H/r+2 by positivity)])
  · have h0 : (0:ℝ) ∈ strip 0 h 1 := by
      exact mem_image.mpr ⟨0,by simp,by simp⟩
    exact ⟨⟨0,mem_union_left _ h0⟩,rfl⟩
  · intro z hz
    obtain ⟨v,hv,he⟩ := stripCover 0 h 1 z hh hz hz.1 (by linarith [hz.2])
    exact ⟨⟨v,mem_union_left _ hv⟩,he⟩
  intro i hi z hz hzi
  obtain ⟨j,hj,hij⟩ := hnet i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have he : |a i-a j| ≤ 6*H := hij.elim id fun e => by rw [e,sub_self,abs_zero]; linarith
  obtain ⟨v,hv,hv'⟩ := stripCover (a j-7*H) r (14*H) z hr hz
    (by linarith [(abs_le.mp he).1,(abs_le.mp hzi).1])
    (by linarith [(abs_le.mp he).2,(abs_le.mp hzi).2])
  exact ⟨⟨v,mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hv⟩)⟩,hv'⟩
