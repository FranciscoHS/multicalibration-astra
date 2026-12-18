import Adaptive
noncomputable section
namespace MC.Renewal.Tree
open Finset Critical Real
open scoped Classical

abbrev Col (n : ℕ) := Option (Fin n)
def row (n : ℕ) (u : Bits) : Col n → Bool
  | none => true
  | some j => u j.val

lemma atom {n : ℕ} (j : Col n) (c : ℝ) :
    ∃ w : Col n → ℝ, (∑ g, |w g|) ≤ |c| ∧
      ∀ u, linear w (row n u) = if row n u j then c else 0 := by
  refine ⟨fun g => if g = j then c else 0,?_,?_⟩
  · simp [apply_ite abs]
  intro u
  rw [linear,sum_eq_single j]
  · simp
  · intro k _ h; simp [h]
  · simp

lemma plus {n : ℕ} {a b : Col n → ℝ} {B C : ℝ}
    (ha : (∑ g, |a g|) ≤ B) (hb : (∑ g, |b g|) ≤ C) :
    (∑ g, |a g+b g|) ≤ B+C ∧
      ∀ x, linear (fun g => a g+b g) x = linear a x + linear b x := by
  constructor
  · exact (sum_le_sum (fun g _ => abs_add_le (a g) (b g))).trans
      (by rw [sum_add_distrib]; exact add_le_add ha hb)
  intro x
  unfold linear
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

lemma represent {m n : ℕ} {f B} (h : Aff m f B) (hn : m ≤ n) :
    ∃ w : Col n → ℝ, (∑ g, |w g|) ≤ B ∧ ∀ u, linear w (row n u) = f u := by
  induction h with
  | zero => exact ⟨fun _ => 0,by simp,by simp [linear]⟩
  | bit j h c => exact atom (some ⟨j,by omega⟩) c
  | const c => simpa [row] using atom (n := n) none c
  | add _ _ h g =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := g
    obtain ⟨hs,he⟩ := plus ha hb
    exact ⟨_,hs,fun u => by rw [he,ea,eb]⟩
  | mono _ e h =>
    obtain ⟨a,ha,ea⟩ := h
    exact ⟨a,ha.trans e,ea⟩

variable {X : Type} [Fintype X]

def rank (s : X → List ℕ) (x : X) :=
  (univ.filter (fun y => s y < s x)).card

lemma ranks {s : X → List ℕ} {x y : X} (h : s x < s y) :
    (rank s x : ℝ)+1 ≤ rank s y := by
  have hh : rank s x < rank s y := by
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 h⟩,?_⟩
    intro he
    exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ x,h⟩))).2
  exact_mod_cast Nat.succ_le_of_lt hh

def budget (n k : ℕ) : ℝ := 7*(n+1:ℝ)*2^k

theorem encode (t : Tree) (hv : t.valid) (n k : ℕ) (hn : t.cost ≤ n) :
    ∃ (x : ↥(t.small k) → Col n → Bool) (s : ↥(t.small k) → ℝ),
      Code x s (t.small k).card (budget n k) := by
  let key' : ↥(t.small k) → List ℕ := fun p => t.key p.val
  have inj : Function.Injective key' := fun _ _ h => Subtype.ext (t.injective hv h)
  let s : ↥(t.small k) → ℝ := fun p => rank key' p
  have lt {p q} (h : s p < s q) : key' p < key' q := by
    rcases lt_trichotomy (key' p) (key' q) with h'|h'|h'
    · exact h'
    · exact False.elim (ne_of_lt h (congrArg s (inj h')))
    · unfold s at h; linarith [ranks h']
  refine ⟨fun p => row n (t.bits p.val),s,?_,?_,?_⟩
  · intro p
    have e : rank key' p ≤ Fintype.card ↥(t.small k) := card_le_univ _
    rw [Fintype.card_coe] at e
    exact ⟨Nat.cast_nonneg _,by unfold s; exact_mod_cast e⟩
  · intro p q hp
    unfold s
    rw [le_abs]
    rcases lt_or_gt_of_ne (inj.ne hp) with h|h
    · right; linarith [ranks h]
    · left; linarith [ranks h]
  intro p b
  obtain ⟨f,hf,_,hg⟩ := t.comparator hv p.val (2^k) (mem_filter.mp p.property).2
  let c : ℝ := if b then 1 else -1
  obtain ⟨w,hw,he⟩ := represent (Aff.add (Aff.add hf hf) (Aff.const c)) hn
  refine ⟨w,hw.trans ?_,?_,?_⟩
  · rw [show |c| = 1 by unfold c; split <;> norm_num]
    push_cast
    have hc : (t.cost:ℝ)*2^k ≤ n*(2:ℝ)^k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    unfold budget
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  · rw [he,(hg p.val).2.2 rfl]
    cases b <;> norm_num [c]
  intro q
  rw [he]
  have hc : -1 ≤ c ∧ c ≤ 1 := by unfold c; split <;> norm_num
  constructor
  · intro h
    have hu := (hg q.val).1 (lt h)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · intro h
    have hu := (hg q.val).2.1 (lt h)
    have h1 : 1 ≤ 1+(s q-s p) := by linarith
    have h2 : f (t.bits q.val) + f (t.bits q.val) + c ≤ -1 := by linarith
    exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (by linarith)

theorem adaptiveLower {ε : ℝ} (n M T : ℕ) (hm : n+1 ≤ M)
    (hp : 0 < ε) (hs : 114688*(n+1:ℝ)^2*12^(n/4)*ε ≤ 1) (ht : 0 < T)
    (sufficient : Reciprocal.sufficient ε M T) :
    R^n / R^95 * log (8/7) ≤
      16*((↑(n/4 : ℕ):ℝ)+1) *
        (log 9 + log T + 16*T*(1792*(n+1:ℝ)^2*ε)^2) := by
  obtain ⟨t,k,hv,hc,hk,hw⟩ := select n
  have hr : 0 < R := by linarith [rp]
  have hpos : 0 < (t.small k).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hw
    simp only [Nat.cast_zero,zero_mul,mul_zero] at hw
    exact (not_le.mpr (by positivity)) hw
  haveI : Nonempty ↥(t.small k) := Finset.card_pos.mp hpos |>.to_subtype
  obtain ⟨x,s,hcode⟩ := t.encode hv n k hc
  have hsize : ((t.small k).card:ℝ)*2^k ≤ 12^(n/4) := by
    exact_mod_cast t.spacing hv n k hc hk
  have hpow := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  have hb : 1 ≤ budget n k := by
    unfold budget
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpow
  have he : 16384*((t.small k).card:ℝ)*↑(n+1 : ℕ)*budget n k*ε ≤ 1 := by
    apply le_trans _ hs
    unfold budget
    push_cast
    convert mul_le_mul_of_nonneg_left hsize
      (by positivity : 0 ≤ 114688*(n+1:ℝ)^2*ε) using 1 <;> ring
  have hu := codeLower hcode (by exact_mod_cast hpos) hb (n+1) M T
    (by simp [Col]) (by omega) hm hp he ht sufficient
  rw [Fintype.card_coe] at hu
  push_cast at hu
  unfold budget at hu
  have hz : 0 ≤ log 9 + log T :=
    add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by exact_mod_cast ht))
  have hk2 : 1 ≤ ((2:ℝ)^k)^2 := one_le_pow₀ hpow
  have hbound : ((t.small k).card:ℝ) * log (8/7) ≤
      (log 9 + log T + 16*T*(1792*(n+1:ℝ)^2*ε)^2)*((2:ℝ)^k)^2 := by
    apply hu.trans
    linarith only [le_mul_of_one_le_right hz hk2]
  apply (mul_le_mul_of_nonneg_right hw (log_nonneg (by norm_num : (1:ℝ) ≤ 8/7))).trans
  have hu' := mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ 16*((↑(n/4 : ℕ):ℝ)+1))
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu']

theorem slope : 18697/100000 < log R / log 2 := by
  have hr : 0 < R := by linarith [rp]
  have h : (2:ℝ)^18697 < R^100000 := by
    unfold R
    rw [div_pow,lt_div_iff₀ (by have : 0 < radix := (by decide); positivity),mul_comm]
    exact_mod_cast checkRate
  have u := Real.log_lt_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at u
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  push_cast at u
  linarith

end MC.Renewal.Tree
