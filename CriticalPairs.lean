import CriticalParity
import Digits

noncomputable section
namespace MC.Parity
open Real Finset
open scoped Classical

variable {G J : Type} [Fintype G] [Fintype J]

/-- At each pivot we test the last selected point in its block.
The two points of each block may individually be arbitrarily nonlinear. -/
theorem pairBarrier (n : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (x : Word → Bool → G → ℝ)
    (a : G → ℝ) (b : G → J → ℝ) (mask : J → Mask)
    (mid : ∀ y g, x y false g + x y true g = a g + ∑ j, b g j * chi (mask j) y)
    (tests : ∀ y : Word, ∃ (q : ℝ) (w : G → ℝ),
      let f := fun z i => q + ∑ g, w g*x z i g
      0 ≤ f y false ∧ 1 ≤ f y true ∧
      (∀ k < n, ∀ z, agrees k z (turn y k) → ∀ i, 0 < sign (y k)*f z i) ∧
      (∀ z i, |f z i| ≤ B)) :
    fib (2*n - Fintype.card J) ≤ 4*((Fintype.card J:ℝ)+1)*B := by
  have hh : fib (2*n - Fintype.card J) ≤ 2*((Fintype.card J:ℝ)+1)*(2*B) := by
    apply parityBarrier mask n (2*B) (by positivity)
    intro y
    obtain ⟨q,w,hw⟩ := tests y
    let f := fun z i => q + ∑ g, w g*x z i g
    let v := fun j => ∑ g, w g * b g j
    let c := 2*q + ∑ g, w g*a g
    have eq (z) : c + ∑ j, v j * chi (mask j) z = f z false + f z true := by
      unfold v f c
      simp only [sum_mul]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun j g => w g * b g j * chi (mask j) z)]
      have he : ∑ g, w g*x z false g + ∑ g, w g*x z true g =
          ∑ g, w g*a g + ∑ g, ∑ j, w g*b g j*chi (mask j) z := by
        rw [← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro g _
        rw [← mul_add,mid,mul_add,mul_sum]
        simp only [mul_assoc]
      linarith
    refine ⟨c,v,?_⟩
    change 0 ≤ f y false ∧ 1 ≤ f y true ∧ _ at hw
    dsimp only
    constructor
    · constructor
      · simp only [eq]; linarith [hw.1,hw.2.1]
      intro k hk z hz
      simp only [eq,mul_add]
      exact add_pos (hw.2.2.1 k hk z hz false) (hw.2.2.1 k hk z hz true)
    intro z
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add (hw.2.2.2 z false) (hw.2.2.2 z true)).trans
      (by linarith))
  linarith

variable {A : Type} [Fintype A]

def noHit (R : ℕ) (p : A → Prop) (x : Fin R → A) : ℝ :=
  if ∀ i, ¬p (x i) then 1 else 0

lemma miss (d : Law A) (p : A → Prop) (R : ℕ) :
    avg (Digit.copies d R) (noHit R p) =
      (avg d (fun a => if p a then 0 else 1))^R := by
  have eq (x : Fin R → A) : noHit R p x = ∏ i, if p (x i) then (0:ℝ) else 1 := by
    unfold noHit
    split
    · rename_i h; simp [h]
    rename_i h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  simp only [avg,Digit.copies,eq,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin R => fun a => d.p a * if p a then 0 else 1)]
  simp

/-- R independent candidate pairs in each of m independent blocks. -/
theorem someBlockMiss (d : Law A) (p : A → Prop) (R m : ℕ) (s : ℝ)
    (hs : avg d (fun a => if p a then 0 else 1) ≤ 1-s) :
    avg (Digit.copies (Digit.copies d R) m) (fun x =>
      if ∃ j, ∀ i, ¬p (x j i) then 1 else 0) ≤ m*exp (-R*s) := by
  let D := Digit.copies (Digit.copies d R) m
  have aux (j : Fin m) : avg D (fun x => noHit R p (x j)) ≤ exp (-R*s) := by
    let f := fun (k : Fin m) (a : Fin R → A) => if k=j then noHit R p a else (1:ℝ)
    have he (x : Fin m → Fin R → A) : noHit R p (x j) = ∏ k, f k (x k) := by
      rw [prod_eq_single j]
      · simp [f]
      · intro k _ h; simp [f,h]
      simp
    have ht : avg D (fun x => noHit R p (x j)) = avg (Digit.copies d R) (noHit R p) := by
      simp only [avg,D,Digit.copies,he,← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun k a => (∏ i, d.p (a i))*f k a)]
      rw [prod_eq_single j]
      · simp [f,Digit.copies]
      · intro k _ h; simp only [f,if_neg h,mul_one]; exact (Digit.copies d R).total
      simp
    rw [ht,miss,show -(R:ℝ)*s = R*(-s) by ring,exp_nat_mul]
    apply pow_le_pow_left₀ _ (hs.trans (by linarith [add_one_le_exp (-s)]))
    exact sum_nonneg fun a _ => mul_nonneg (d.pos a) (by dsimp; split <;> norm_num)
  calc
    _ ≤ avg D (fun x => ∑ j, noHit R p (x j)) := by
      apply mono
      intro x
      have hn (j) (_ : j ∈ univ) : 0 ≤ noHit R p (x j) := by unfold noHit; split <;> norm_num
      split
      · rename_i h; obtain ⟨j,hj⟩ := h
        exact (le_of_eq (show (1:ℝ) = noHit R p (x j) by simp [noHit,hj])).trans
          (single_le_sum hn (mem_univ j))
      exact sum_nonneg hn
    _ = ∑ j, avg D (fun x => noHit R p (x j)) := by simp only [avg,mul_sum]; rw [sum_comm]
    _ ≤ ∑ _j : Fin m, exp (-R*s) := sum_le_sum fun j _ => aux j
    _ = _ := by simp

abbrev Hash (r : ℕ) := Fin r → Bool
def complementary {r : ℕ} (a : Hash r × Hash r) := a.2 = fun i => !(a.1 i)

theorem randomRedundancy (r R m : ℕ) :
    avg (Digit.copies (Digit.copies (uniform (Hash r × Hash r)) R) m) (fun x =>
      if ∃ j, ∀ i, ¬complementary (x j i) then 1 else 0) ≤ m*exp (-R*(1/(2:ℝ)^r)) := by
  apply someBlockMiss
  let d := uniform (Hash r × Hash r)
  have he : avg d (fun a => if complementary a then 1 else 0) = 1/(2:ℝ)^r := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp [complementary,d,uniform,Fintype.card_fun]
  have hh : avg d (fun a => if complementary a then 0 else 1) +
      avg d (fun a => if complementary a then 1 else 0) = 1 := by
    rw [← avgAdd]
    have eq : (fun a : Hash r × Hash r =>
        (if complementary a then (0:ℝ) else 1) + (if complementary a then 1 else 0)) =
        fun _ => 1 := by funext a; split <;> norm_num
    rw [eq,const]
  rw [← he]
  exact le_of_eq (eq_sub_of_add_eq hh)

def retain (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  p i := if i then p else 1-p
  pos i := by cases i <;> simp <;> linarith
  total := by rw [Fintype.sum_bool]; simp

def kept (a : Fin 2 → Bool) := ∀ k, a k = true

theorem randomPruning (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (R m : ℕ) :
    avg (Digit.copies (Digit.copies (Digit.copies (retain p hp hu) 2) R) m) (fun x =>
      if ∃ j, ∀ i, ¬ kept (x j i) then 1 else 0) ≤ m*exp (-R*p^2) := by
  refine someBlockMiss (Digit.copies (retain p hp hu) 2) kept R m (p^2) ?_
  let d := Digit.copies (retain p hp hu) 2
  have eq (a : Fin 2 → Bool) : kept a ↔ a = fun _ => true :=
    ⟨fun h => funext h,fun h => by simp [kept,h]⟩
  have he : avg d (fun a => if kept a then 1 else 0) = p^2 := by
    simp [avg,d,Digit.copies,retain,eq,pow_two]
  rw [← he]
  have hh : avg d (fun a => if kept a then 0 else 1) +
      avg d (fun a => if kept a then 1 else 0) = 1 := by
    rw [← avgAdd]
    have heq : (fun a : Fin 2 → Bool =>
        (if kept a then (0:ℝ) else 1) + (if kept a then 1 else 0)) =
        fun _ => 1 := by funext a; split <;> norm_num
    rw [heq,const]
  exact le_of_eq (eq_sub_of_add_eq hh)
