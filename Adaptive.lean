import Leaves
noncomputable section
namespace MC.Renewal.Tree
open Finset

abbrev Bits := ℕ → Bool
def prepend (d j : ℕ) (u : Bits) : Bits :=
  fun k => if k < d then decide (j ≤ k) else u (k-d)

def key : (t : Tree) → t.Path → List ℕ
  | leaf, _ => []
  | fork d l r i, p =>
    Sum.elim (fun x => 0 :: l.key x)
      (Sum.elim (fun y => d :: r.key y)
        (fun z => (z.1.val+1) :: i.key z.2)) p

def bits : (t : Tree) → t.Path → Bits
  | leaf, _ => fun _ => false
  | fork d l r i, p =>
    Sum.elim (fun x => prepend d 0 (l.bits x))
      (Sum.elim (fun y => prepend d d (r.bits y))
        (fun z => prepend d (z.1.val+1) (i.bits z.2))) p

theorem injective (t : Tree) (hv : t.valid) : Function.Injective t.key := by
  induction t with
  | leaf => exact fun (p q : Unit) _ => Subsingleton.elim p q
  | fork d l r i hl hr hi =>
    obtain ⟨hd,vl,vr,vi⟩ := hv
    intro p q
    change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at p q
    rcases p with x|y|⟨j,z⟩ <;> rcases q with u|v|⟨k,w⟩ <;>
      simp only [key,Sum.elim_inl,Sum.elim_inr,List.cons.injEq,Sum.inl.injEq,
        Sum.inr.injEq,Prod.mk.injEq] <;> rintro ⟨h,g⟩
    · rw [hl vl g]
    · omega
    · omega
    · omega
    · rw [hr vr g]
    · omega
    · omega
    · omega
    · rw [show j = k from Fin.ext (by omega),hi vi g]

/-- Each increment reads one bit. The last argument bounds the sum of absolute weights. -/
inductive Aff (n : ℕ) : (Bits → ℝ) → ℝ → Prop where
  | zero : Aff n (fun _ => 0) 0
  | bit (j : ℕ) (h : j < n) (c : ℝ) : Aff n (fun u => if u j then c else 0) |c|
  | const (c : ℝ) : Aff n (fun _ => c) |c|
  | add {f g B C} : Aff n f B → Aff n g C → Aff n (fun u => f u + g u) (B+C)
  | mono {f B C} : Aff n f B → B ≤ C → Aff n f C

def drop (d : ℕ) (u : Bits) : Bits := fun k => u (d+k)

lemma shift {m n d : ℕ} {f B} (h : Aff m f B) (hn : d+m ≤ n) :
    Aff n (fun u => f (drop d u)) B := by
  induction h with
  | zero => exact .zero
  | bit j h c => exact .bit (d+j) (by omega) c
  | const c => exact .const c
  | add _ _ h g => exact .add h g
  | mono _ e h => exact .mono h e

@[simp] lemma drop_prepend (d j : ℕ) (u : Bits) :
    drop d (prepend d j u) = u := by ext k; simp [drop,prepend]

def bump (d j : ℕ) (a b : ℝ) (u : Bits) : ℝ :=
  (if j = 0 then 0 else if u (j-1) then b else 0) +
  (if j = d then 0 else (if u j then a else 0) + -a)

lemma bump_aff (n d j : ℕ) (hn : d ≤ n) (hj : j ≤ d) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Aff n (bump d j a b) (b + (a+a)) := by
  unfold bump
  apply Aff.add
  · by_cases h : j = 0
    · simp only [h,if_true]; exact .mono .zero hb
    simp only [if_neg h]
    simpa [abs_of_nonneg hb] using Aff.bit (n := n) (j-1) (by omega) b
  · by_cases h : j = d
    · simp only [h,if_true]; exact .mono .zero (by positivity)
    simp only [if_neg h]
    simpa [abs_of_nonneg ha] using
      Aff.add (Aff.bit (n := n) j (by omega) a) (Aff.const (-a))

lemma bump_eval (d j k : ℕ) (hj : j ≤ d) (hk : k ≤ d) (a b : ℝ) (u : Bits) :
    bump d j a b (prepend d k u) = if k < j then b else if j < k then -a else 0 := by
  simp only [bump,prepend]
  split_ifs <;> (try simp_all only [decide_eq_true_eq]) <;> first | omega | ring

def Good (x y : List ℕ) (z : ℝ) :=
  (x < y → 1 ≤ z) ∧ (y < x → z ≤ -1) ∧ (x = y → z = 0)

def Limits (a b : ℕ) (f : Bits → ℝ) :=
  ∀ u, 1-(b:ℝ) ≤ f u ∧ f u ≤ (a:ℝ)-1

def liftScore (d j a b : ℕ) (f : Bits → ℝ) (u : Bits) :=
  bump d j a b u + f (drop d u)

lemma lift_good {a b d j k : ℕ} {f : Bits → ℝ} (hf : Limits a b f)
    (hj : j ≤ d) (hk : k ≤ d) (x y : List ℕ) (u : Bits)
    (h : k = j → Good x y (f u)) :
    Good (k :: x) (j :: y) (liftScore d j a b f (prepend d k u)) := by
  rw [liftScore,bump_eval d j k hj hk,drop_prepend]
  rcases lt_trichotomy k j with he|he|he
  · simp [Good,List.cons_lt_cons_iff,he,he.ne,he.ne',not_lt.mpr he.le]
    linarith [(hf u).1]
  · subst k; simpa [Good,List.cons_lt_cons_iff] using h rfl
  · simp [Good,List.cons_lt_cons_iff,he,he.ne,he.ne',not_lt.mpr he.le]
    linarith [(hf u).2]

lemma lift_limits {a b d j : ℕ} {f : Bits → ℝ} (hf : Limits a b f) :
    Limits (if j = 0 then a else a+b) (if j = d then b else a+b)
      (liftScore d j a b f) := by
  intro u
  obtain ⟨hl,hr⟩ := hf (drop d u)
  unfold liftScore bump
  split_ifs <;> push_cast <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a,
    Nat.cast_nonneg (α := ℝ) b]

lemma lift_aff {m n d j a b H : ℕ} {f : Bits → ℝ}
    (hn : d+m ≤ n) (hd : 0 < d) (hj : j ≤ d) (ha : a ≤ H) (hb : b ≤ H)
    (hf : Aff m f (3*m*H)) : Aff n (liftScore d j a b f) (3*n*H) := by
  apply Aff.mono (Aff.add (bump_aff n d j (by omega) hj a b (by positivity)
    (by positivity)) (shift hf hn))
  have h : ((m:ℝ)+1)*H ≤ (n:ℝ)*H := by
    exact_mod_cast Nat.mul_le_mul_right H (show m+1 ≤ n by omega)
  linarith [show (a:ℝ) ≤ H by exact_mod_cast ha,show (b:ℝ) ≤ H by exact_mod_cast hb]

theorem comparator (t : Tree) (hv : t.valid) (p : t.Path) (H : ℕ) (hp : t.height p ≤ H) :
    ∃ f : Bits → ℝ, Aff t.cost f (3*t.cost*H) ∧
      Limits (t.bounds p).1 (t.bounds p).2 f ∧
      ∀ q : t.Path, Good (t.key q) (t.key p) (f (t.bits q)) := by
  induction t with
  | leaf =>
    refine ⟨fun _ => 0,?_,?_,?_⟩
    · simpa [cost] using Aff.zero (n := 0)
    · simp [Limits,bounds]
    · simp [Good,key]
  | fork d l r i hl hr hi =>
    obtain ⟨hd,vl,vr,vi⟩ := hv
    have d0 : 0 < d := by omega
    change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at p
    rcases p with x|y|⟨j,z⟩
    · simp only [height,bounds,Sum.elim_inl] at hp
      obtain ⟨f,hf,hs,hg⟩ := hl vl x (by unfold height; omega)
      refine ⟨liftScore d 0 (l.bounds x).1 (l.bounds x).2 f,
        lift_aff (by rw [cost]; omega) d0 (by omega) (by omega) (by omega) hf,?_,?_⟩
      · simpa [bounds,d0.ne] using lift_limits (d := d) (j := 0) hs
      intro q
      change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at q
      rcases q with u|v|⟨k,w⟩ <;> simp only [key,bits,Sum.elim_inl,Sum.elim_inr] <;>
        apply lift_good hs (by omega) (by omega) <;> intro e
      · exact hg u
      · omega
      · omega
    · simp only [height,bounds,Sum.elim_inl,Sum.elim_inr] at hp
      obtain ⟨f,hf,hs,hg⟩ := hr vr y (by unfold height; omega)
      refine ⟨liftScore d d (r.bounds y).1 (r.bounds y).2 f,
        lift_aff (by rw [cost]; omega) d0 (by omega) (by omega) (by omega) hf,?_,?_⟩
      · simpa [bounds,d0.ne'] using lift_limits (d := d) (j := d) hs
      intro q
      change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at q
      rcases q with u|v|⟨k,w⟩ <;> simp only [key,bits,Sum.elim_inl,Sum.elim_inr] <;>
        apply lift_good hs (by omega) (by omega) <;> intro e
      · omega
      · exact hg v
      · omega
    · simp only [height,bounds,Sum.elim_inr] at hp
      obtain ⟨f,hf,hs,hg⟩ := hi vi z (by unfold height; omega)
      refine ⟨liftScore d (j.val+1) (i.bounds z).1 (i.bounds z).2 f,
        lift_aff (by rw [cost]; omega) d0 (by omega) (by omega) (by omega) hf,?_,?_⟩
      · simpa [bounds,show j.val+1 ≠ d by omega] using lift_limits (d := d) (j := j.val+1) hs
      intro q
      change Path l ⊕ Path r ⊕ (Fin (d-1) × Path i) at q
      rcases q with u|v|⟨k,w⟩ <;> simp only [key,bits,Sum.elim_inl,Sum.elim_inr] <;>
        apply lift_good hs (by omega) (by omega) <;> intro e
      · omega
      · omega
      · exact hg w

end MC.Renewal.Tree
