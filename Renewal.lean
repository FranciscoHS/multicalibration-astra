import Bellman
noncomputable section
namespace MC.Renewal

/-- Left and right endpoints and a shared subtree for all interior digits. -/
inductive Tree where
  | leaf
  | fork (d : ℕ) (l r i : Tree)

namespace Tree

def cost : Tree → ℕ
  | leaf => 0
  | fork d l r i => d + max (max l.cost r.cost) i.cost

def valid : Tree → Prop
  | leaf => True
  | fork d l r i => (d = 4 ∨ d = 5) ∧ l.valid ∧ r.valid ∧ i.valid

def W : Tree → ℕ → ℕ → ℝ
  | leaf, a, b => 4 / ((a:ℝ)+b)^2
  | fork d l r i, a, b =>
    l.W (a+b) b + r.W a (a+b) + (↑(d-1 : ℕ):ℝ)*i.W (a+b) (a+b)

lemma scaling (t : Tree) (a b k : ℕ) :
    t.W (k*a) (k*b) = t.W a b / (k:ℝ)^2 := by
  induction t generalizing a b with
  | leaf => simp only [W,Nat.cast_mul]; rw [← mul_add,mul_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  | fork d l r i hl hr hi =>
    rw [W,W,← Nat.mul_add,hl,hr,hi]
    ring

lemma midpoint (t : Tree) (a b c e : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    8*t.W (a+c) (b+e) ≤ t.W a b + t.W c e := by
  induction t generalizing a b c e with
  | leaf =>
    have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        8*(4/(x+y)^2) ≤ 4/x^2 + 4/y^2 := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x^2+4*x*y+y^2 by positivity)]
    simp only [W,Nat.cast_add]
    rw [add_add_add_comm (a:ℝ) (c:ℝ)]
    exact aux _ _ (by positivity) (by positivity)
  | fork d l r i hl hr hi =>
    rw [W,W,W,add_add_add_comm a c b e]
    have h := mul_le_mul_of_nonneg_left
      (hi (a+b) (a+b) (c+e) (c+e) (by omega) (by omega) (by omega) (by omega))
      (Nat.cast_nonneg (α := ℝ) (d-1))
    linarith [hl (a+b) b (c+e) e (by omega) hb (by omega) he,
      hr a (a+b) c (c+e) ha (by omega) hc (by omega)]

def flip : Tree → Tree
  | leaf => leaf
  | fork d l r i => fork d r.flip l.flip i.flip

lemma reflect (t : Tree) :
    t.flip.cost = t.cost ∧ (t.valid → t.flip.valid) ∧ ∀ a b, t.flip.W a b = t.W b a := by
  induction t with
  | leaf => simp [flip,cost,valid,W,add_comm]
  | fork d l r i hl hr hi =>
    refine ⟨by simp [flip,cost,hl.1,hr.1,hi.1,max_comm l.cost r.cost],?_,?_⟩
    · exact fun h => ⟨h.1,hr.2.1 h.2.2.1,hl.2.1 h.2.1,hi.2.1 h.2.2.2⟩
    · intro a b
      simp only [flip,W,hl.2.2,hr.2.2,hi.2.2,add_comm b a]
      ring
end Tree

def Can (n a b : ℕ) (z : ℝ) :=
  ∃ t : Tree, t.valid ∧ t.cost ≤ n ∧ z ≤ t.W a b

def Growth (n : ℕ) := ∀ a b : ℕ, 0 < a → 0 < b →
  Can n a b (4 / ((a:ℝ)+b)^2 * (R^n / R^95))

lemma extend (n : ℕ) (h : Can n 1 1 (R^n / R^95)) : Growth n := by
  obtain ⟨t,hv,ht,hw⟩ := h
  intro a b ha hb
  have hm := t.midpoint a b b a ha hb hb ha
  have hs := t.scaling 1 1 (a+b)
  simp only [mul_one] at hs
  rw [Nat.add_comm b a,hs] at hm
  have hl := div_le_div_of_nonneg_right hw (sq_nonneg ((a:ℝ)+b))
  rw [Nat.cast_add] at hm
  rcases le_total (t.W b a) (t.W a b) with hba|hab
  · exact ⟨t,hv,ht,by rw [div_mul_eq_mul_div,mul_div_assoc]; linarith⟩
  refine ⟨t.flip,t.reflect.2.1 hv,t.reflect.1.trans_le ht,?_⟩
  rw [t.reflect.2.2,div_mul_eq_mul_div,mul_div_assoc]
  linarith

lemma step (k n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 5*k ≤ n)
    (ih : ∀ m < n, Growth m)
    (fallback : k = 0 ∨ 100000000 < (a+b)^2*2^(19-k) → Growth n) :
    Can n a b (value k a b * (R^n / R^95)) := by
  induction k generalizing n a b with
  | zero => exact fallback (.inl rfl) a b ha hb
  | succ k h =>
    rw [value]
    split
    · exact fallback (.inr (by rwa [show 19-(k+1)=18-k by omega])) a b ha hb
    let d := arity a b
    have dd : d = 4 ∨ d = 5 := by unfold d arity; split <;> simp
    have p : 0 < a+b := by omega
    have hn : d ≤ n := by omega
    have hi : ∀ m ≤ n-d, Growth m := fun m hm => ih m (by omega)
    obtain ⟨l,lv,lc,lw⟩ := h (n-d) (a+b) b p hb (by omega) (fun m hm => hi m hm.le) (fun _ => hi _ le_rfl)
    obtain ⟨r,rv,rc,rw'⟩ := h (n-d) a (a+b) ha p (by omega) (fun m hm => hi m hm.le) (fun _ => hi _ le_rfl)
    obtain ⟨i,iv,ic,iw⟩ := hi _ le_rfl (a+b) (a+b) p p
    refine ⟨.fork d l r i,⟨dd,lv,rv,iv⟩,by simp only [Tree.cost]; omega,?_⟩
    have eq (x : ℝ) : x / R^d * (R^n / R^95) = x * (R^(n-d) / R^95) := by
      rw [pow_sub₀ _ (by linarith [rp] : R ≠ 0) hn]
      ring
    rw [Tree.W,eq]
    rw [show 4/((↑(a+b : ℕ):ℝ)+↑(a+b : ℕ))^2 = 1/((a:ℝ)+b)^2 by
      push_cast; field_simp; ring] at iw
    have hu := mul_le_mul_of_nonneg_left iw (Nat.cast_nonneg (α := ℝ) (d-1))
    change (_ + _ + _) * (R^(n-d) / R^95) ≤ _
    simp only [div_eq_mul_inv] at hu lw rw' ⊢
    unfold d at hu
    linarith


theorem growth (n : ℕ) : Growth n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply extend
    by_cases hn : n < 95
    · refine ⟨.leaf,trivial,Nat.zero_le _,?_⟩
      have h := pow_le_pow_right₀ rp.le hn.le
      have hr := rp
      rw [show Tree.leaf.W 1 1 = 1 by norm_num [Tree.W]]
      exact div_le_one_of_le₀ h (pow_nonneg (by linarith) 95)
    obtain ⟨t,hv,hc,hw⟩ := step 19 n 1 1 (by decide) (by decide) (by omega) ih
      (by norm_num)
    refine ⟨t,hv,hc,le_trans ?_ hw⟩
    have hr : 0 < R := by linarith [rp]
    exact le_mul_of_one_le_left (by positivity) surplus.le

end MC.Renewal
