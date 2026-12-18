import Renewal
noncomputable section
namespace MC.Renewal.Tree
open Finset

def Path : Tree → Type
  | leaf => Unit
  | fork d l r i => Path l ⊕ Path r ⊕ (Fin (d-1) × Path i)

instance paths : (t : Tree) → Fintype t.Path
  | leaf => inferInstanceAs (Fintype Unit)
  | fork d l r i =>
    letI := paths l
    letI := paths r
    letI := paths i
    inferInstanceAs (Fintype (Path l ⊕ Path r ⊕ (Fin (d-1) × Path i)))

def bounds : (t : Tree) → t.Path → ℕ × ℕ
  | leaf, _ => (1,1)
  | fork _ l r i, p =>
    Sum.elim (fun x => ((l.bounds x).1,(l.bounds x).1+(l.bounds x).2))
      (Sum.elim (fun y => ((r.bounds y).1+(r.bounds y).2,(r.bounds y).2))
        (fun z => let h := (i.bounds z.2).1+(i.bounds z.2).2; (h,h))) p

def term (t : Tree) (a b : ℕ) (p : t.Path) : ℝ :=
  4 / ((↑(a*(t.bounds p).1 + b*(t.bounds p).2 : ℕ) : ℝ))^2

theorem partition (t : Tree) (a b : ℕ) :
    t.W a b = ∑ p : t.Path, t.term a b p := by
  induction t generalizing a b with
  | leaf =>
    change _ = ∑ p : Unit, leaf.term a b p
    simp [W,term,bounds]
  | fork d l r i hl hr hi =>
    change _ = ∑ p : Path l ⊕ Path r ⊕ (Fin (d-1) × Path i), (fork d l r i).term a b p
    rw [W,hl,hr,hi,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,add_assoc]
    simp only [term,bounds,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring_nf

def height (t : Tree) (p : t.Path) := max (t.bounds p).1 (t.bounds p).2

lemma size (t : Tree) (hv : t.valid) (p : t.Path) :
    0 < (t.bounds p).1 ∧ 0 < (t.bounds p).2 ∧ t.height p ≤ 2^(t.cost/4) := by
  induction t with
  | leaf => simp [height,bounds,cost]
  | fork d l r i hl hr hi =>
    obtain ⟨hd,vl,vr,vi⟩ := hv
    have e (k : ℕ) (hk : k ≤ max (max l.cost r.cost) i.cost) :
        2^(k/4) * 2 ≤ 2^((fork d l r i).cost/4) := by
      rw [← pow_succ,cost]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at p
    rcases p with x|y|z
    · have h := hl vl x
      have u := e l.cost (by omega)
      simp only [height,bounds,Sum.elim_inl] at *
      omega
    · have h := hr vr y
      have u := e r.cost (by omega)
      simp only [height,bounds,Sum.elim_inl,Sum.elim_inr] at *
      omega
    · have h := hi vi z.2
      have u := e i.cost (by omega)
      simp only [height,bounds,Sum.elim_inr] at *
      omega

def small (t : Tree) (k : ℕ) := univ.filter (fun p : t.Path => t.height p ≤ 2^k)

lemma cover (t : Tree) (hv : t.valid) (n : ℕ) (hn : t.cost/4 ≤ n) (p : t.Path) :
    t.term 1 1 p ≤ ∑ k ∈ range (n+1),
      if t.height p ≤ 2^k then 16 / ((2:ℝ)^k)^2 else 0 := by
  obtain ⟨ha,hb,hc⟩ := t.size hv p
  have hh : ∃ k : ℕ, t.height p ≤ 2^k := ⟨_,hc⟩
  let k := Nat.find hh
  have hk : k ≤ n := (Nat.find_min' hh hc).trans hn
  have h2 : 2^k ≤ 2*((t.bounds p).1+(t.bounds p).2) := by
    cases e : k with
    | zero => simp; omega
    | succ j =>
      have hj := Nat.find_min hh (show j < k by omega)
      rw [pow_succ]
      unfold height at hj
      omega
  apply le_trans _ (single_le_sum (f := fun j => if t.height p ≤ 2^j then
    16 / ((2:ℝ)^j)^2 else 0) (fun j _ => by dsimp only; split <;> positivity)
    (mem_range.mpr (Nat.lt_succ.mpr hk)))
  dsimp only
  rw [if_pos (show t.height p ≤ 2^k from Nat.find_spec hh)]
  simp only [term,one_mul,Nat.cast_add]
  have h : (2:ℝ)^k ≤ 2*((↑(t.bounds p).1:ℝ)+(t.bounds p).2) := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

lemma count (t : Tree) (hv : t.valid) :
    Fintype.card t.Path ≤ 6^(t.cost/4) := by
  induction t with
  | leaf => change Fintype.card Unit ≤ _; simp [cost]
  | fork d l r i hl hr hi =>
    obtain ⟨hd,vl,vr,vi⟩ := hv
    let m := max (max l.cost r.cost) i.cost
    have e (k : ℕ) (hk : k ≤ m) : 6^(k/4) ≤ 6^(m/4) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have el := (hl vl).trans (e l.cost (by unfold m; omega))
    have er := (hr vr).trans (e r.cost (by unfold m; omega))
    have ei := (hi vi).trans (e i.cost (by unfold m; omega))
    change Fintype.card (Path l ⊕ Path r ⊕ (Fin (d-1) × Path i)) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cost]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 6)
      (show m/4+1 ≤ (d + max (max l.cost r.cost) i.cost)/4 by unfold m; omega))
    rw [pow_succ]
    rcases hd with rfl|rfl <;> norm_num <;> omega

lemma spacing (t : Tree) (hv : t.valid) (n k : ℕ) (hc : t.cost ≤ n) (hk : k ≤ n/4) :
    (t.small k).card * 2^k ≤ 12^(n/4) := by
  have hh := (card_le_univ (t.small k)).trans (t.count hv)
  rw [show 12 = 6 * 2 by decide,mul_pow]
  exact Nat.mul_le_mul (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.pow_le_pow_right (by decide) hk)

theorem select (n : ℕ) :
    ∃ (t : Tree) (k : ℕ), t.valid ∧ t.cost ≤ n ∧ k ≤ n/4 ∧
      R^n / R^95 ≤ ((↑(n/4 : ℕ):ℝ)+1) * ((t.small k).card * (16 / ((2:ℝ)^k)^2)) := by
  obtain ⟨t,hv,hc,hw⟩ := growth n 1 1 (by decide) (by decide)
  norm_num at hw
  rw [partition] at hw
  have hh := hw.trans (sum_le_sum (fun p _ => t.cover hv (n/4) (by omega) p))
  rw [sum_comm] at hh
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at hh
  let f := fun k => ((t.small k).card:ℝ) * (16 / ((2:ℝ)^k)^2)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (n/4+1)) f (by simp)
  refine ⟨t,k,hv,hc,Nat.le_of_lt_succ (mem_range.mp hk),hh.trans ?_⟩
  have he := sum_le_sum (s := range (n/4+1)) hmax
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at he
  exact he

end MC.Renewal.Tree
