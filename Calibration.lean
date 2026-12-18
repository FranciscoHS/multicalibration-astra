import Std
/- Lean 4.19.0. Finite algebraic lemmas only. Integer units permit
   arbitrary common denominators for rational data. -/
namespace Calibration
def scores : List Int → List Int
  | [] => [0]
  | x :: xs => (scores xs).map (fun s => x+s) ++ (scores xs).map (fun s => s-x)

def norm : List Int → Int
  | [] => 0
  | x :: xs => x.natAbs + norm xs

theorem dual (xs : List Int) :
    norm xs ∈ scores xs ∧ ∀ z ∈ scores xs, z ≤ norm xs := by
  induction xs with
  | nil => simp [norm,scores]
  | cons x xs ih =>
    constructor
    · simp only [scores, List.mem_append, List.mem_map, norm]
      by_cases h : x ≥ 0
      · exact Or.inl ⟨_, ih.1, by omega⟩
      · exact Or.inr ⟨_, ih.1, by omega⟩
    · intro z hz
      simp only [scores, List.mem_append, List.mem_map] at hz
      simp only [norm]
      rcases hz with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩ <;> have := ih.2 s hs <;> omega

theorem count (xs : List Int) : (scores xs).length = 2^xs.length := by
  induction xs with
  | nil => simp [scores]
  | cons x xs ih => simp [scores,ih,Nat.pow_succ,Nat.mul_two]

theorem crossing (a : Nat → Int) (k : Nat) (hl : a 0 < 0) (hr : 0 ≤ a k) :
    ∃ i < k, a i < 0 ∧ 0 ≤ a (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 0 ≤ a k
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,by omega,ha,hb⟩
    · exact ⟨k,by omega,by omega,hr⟩

-- At adjacent grid scores -a,b choose masses b,a. r is the
-- lower grid point minus outcome, measured in grid steps.
theorem mix (a b W r : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a ≤ W) :
    b * ((-a) * r) + a * (b * (r+1)) ≤ (a+b)*W := by
  have h := Int.mul_le_mul_of_nonneg_right hw hb
  have p := Int.mul_nonneg ha (show 0 ≤ W by omega)
  rw [Int.neg_mul, Int.mul_neg, Int.mul_add b r, Int.mul_one,
      Int.mul_add, Int.mul_left_comm b a r, Int.add_mul, Int.mul_comm b W]
  omega

-- Concatenation of digits. Each nonzero signed digit has
-- magnitude between 1 and 2 in units of D. Earlier digits
-- have four times the weight of the next digit.
def radix : List Int → Int
  | [] => 0
  | x :: xs => x * 4^xs.length + radix xs

theorem tailBound (D : Int) (xs : List Int)
    (h : ∀ x ∈ xs, -2*D ≤ x ∧ x ≤ 2*D) :
    -2*(D * 4^xs.length - D) ≤ 3 * radix xs ∧
    3 * radix xs ≤ 2*(D * 4^xs.length - D) := by
  induction xs with
  | nil => simp [radix]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨lo,hi⟩ := h x (by simp)
    have hp : (0:Int) ≤ 4^xs.length := Int.pow_nonneg (by decide)
    have l := Int.mul_le_mul_of_nonneg_right lo hp
    have u := Int.mul_le_mul_of_nonneg_right hi hp
    rw [Int.mul_assoc] at l u
    simp only [radix,List.length_cons,Int.pow_succ,← Int.mul_assoc D]
    omega

theorem positive (D x : Int) (hD : 0 < D) (hx : D ≤ x) (xs : List Int)
    (h : ∀ y ∈ xs, -2*D ≤ y ∧ y ≤ 2*D) :
    D ≤ radix (x :: xs) := by
  have ht := tailBound D xs h
  have hp : (1:Int) ≤ 4^xs.length := by
    have hpos : (0:Int) < 4^xs.length := Int.pow_pos (by decide)
    omega
  have l := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ (4:Int)^xs.length by omega)
  have u := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ D by omega)
  simp only [radix]
  omega

theorem negative (D x : Int) (hD : 0 < D) (hx : x ≤ -D) (xs : List Int)
    (h : ∀ y ∈ xs, -2*D ≤ y ∧ y ≤ 2*D) :
    radix (x :: xs) ≤ -D := by
  have ht := tailBound D xs h
  have hp : (1:Int) ≤ 4^xs.length := by
    have hpos : (0:Int) < 4^xs.length := Int.pow_pos (by decide)
    omega
  have l := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ (4:Int)^xs.length by omega)
  rw [Int.neg_mul] at l
  have u := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ D by omega)
  simp only [radix]
  omega
end Calibration
