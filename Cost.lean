import Factor
noncomputable section
namespace MC.Fast
open Finset Real
variable {K : ℕ} {G X A I : Type} [Fintype G] [Fintype I]

/-- A scalar and its straight-line evaluation cost. Inputs are registers. -/
structure Meter where
  val : ℝ
  ops : ℕ

def reg (x : ℝ) : Meter := ⟨x,0⟩
def unary (f : ℝ → ℝ) (x : Meter) : Meter := ⟨f x.val,x.ops+1⟩
def binary (f : ℝ → ℝ → ℝ) (x y : Meter) : Meter :=
  ⟨f x.val y.val,x.ops+y.ops+1⟩
def add := binary (· + ·)
def sub := binary (· - ·)
def mul := binary (· * ·)
def divide := binary (· / ·)
def summed (f : I → Meter) : Meter :=
  ⟨∑ i, (f i).val, ∑ i, ((f i).ops+1)⟩
def multiplied (f : I → Meter) : Meter :=
  ⟨∏ i, (f i).val, ∑ i, ((f i).ops+1)⟩
def gate (b : Bool) (x : Meter) : Meter := ⟨if b then x.val else 0,x.ops+1⟩
def pos (z : Meter) := unary exp z
def neg (z : Meter) := unary exp (unary Neg.neg z)
def norm (z : Meter) := add (pos z) (neg z)
def signed (z : Meter) := divide (sub (pos z) (neg z)) (norm z)

variable (group : G → X → Bool) (x : A → X) (y : A → ℝ) (η : ℝ)

def coordinate (H : Table G K) (u : X) (i : Grid K) :=
  let z := fun j v => mul (reg η) (reg (H j v))
  summed fun j => gate (group j u)
    (mul (multiplied fun v => norm (z j v)) (signed (z j i)))

theorem coordinate_eq (H : Table G K) (u : X) (i : Grid K) :
    (coordinate group η H u i).val = compressedScore group η H u i ∧
    (coordinate group η H u i).ops = Fintype.card G * ((K+1)*7+16) := by
  constructor
  · rfl
  simp [coordinate,Grid,summed,gate,multiplied,signed,norm,pos,neg,
    add,sub,mul,divide,unary,binary,reg]

/-- Component arithmetic for materializing an update or a mixture. -/
def cell (old p v label : ℝ) (b : Bool) :=
  add (reg old) (gate b (mul (reg p) (sub (reg v) (reg label))))

def mix (p q a b : ℝ) := divide (add (mul (reg a) (reg p))
  (mul (reg b) (reg q))) (add (reg a) (reg b))

theorem mix_eq (p q : Law (Grid K)) (a b : ℝ) (ha hb ht) (i : Grid K) :
    (mix (p.p i) (q.p i) a b).val = (blend p q a b ha hb ht).p i ∧
    (mix (p.p i) (q.p i) a b).ops = 5 := ⟨rfl,rfl⟩

omit [Fintype G] in
theorem cell_eq (H : Table G K) (q : Law (Grid K)) (a : A) (j : G) (i : Grid K) :
    let e := cell (H j i) (q.p i) (value i) (y a) (group j (x a))
    e.val = update group x y H q a j i ∧ e.ops = 4 := ⟨rfl,rfl⟩

def rowCost (K : ℕ) := (K+1)*(Fintype.card G * ((K+1)*7+16)) + (K+2) + 1 + (K+1)*5
def stageCost (G : Type) [Fintype G] (K : ℕ) :=
  2*rowCost (G := G) K + Fintype.card G*(K+1)*4 + (K+1)*5

/-- Tabulate scores before scanning. Reserve one negation and at most
one dense blend for the response, even on the endpoint branches. -/
def predict (H : Table G K) (u : X) :=
  let z := coordinate group η H u
  let r := respond (fun i => (z i).val)
  (r.1,(∑ i, (z i).ops) + r.2 + 1 + (K+1)*5)

theorem predict_eq (H : Table G K) (u : X) :
    (predict group η H u).1 = play group η H u ∧
    (predict group η H u).2 ≤ rowCost (G := G) K := by
  refine ⟨rfl,?_⟩
  simp only [predict,rowCost,(coordinate_eq group η H u _).2,sum_const,card_univ,
    Grid,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (responseCost _) _) _) _

def evaluate (K : ℕ) (u : X) : List A → (Table G K × Law (Grid K)) × ℕ
  | [] => ((fun _ _ => 0,point 0),0)
  | a :: l =>
    let prev := evaluate K u l
    let H := prev.1.1
    let p := prev.1.2
    let s := predict group η H (x a)
    let r := predict group η H u
    let cells := ∑ j, ∑ i, (cell (H j i) (s.1.p i) (value i) (y a) (group j (x a))).ops
    let mixes := ∑ i, (mix (p.p i) (r.1.p i) l.length 1).ops
    ((update group x y H s.1 a,blend p r.1 l.length 1 (by positivity)
      (by norm_num) (by positivity)),prev.2 + (s.2+r.2+cells+mixes))

theorem evaluated (K : ℕ) (u : X) (l : List A) :
    (evaluate group x y η K u l).1 = run group x y η K u l ∧
    (evaluate group x y η K u l).2 ≤ l.length * stageCost G K := by
  induction l with
  | nil => simp [evaluate,run]
  | cons a l ih =>
    rw [evaluate,run]
    dsimp only
    constructor
    · rw [ih.1]; rfl
    let H := (evaluate group x y η K u l).1.1
    rw [List.length_cons,Nat.succ_mul]
    apply Nat.add_le_add ih.2
    have hs := (predict_eq group η H (x a)).2
    have hr := (predict_eq group η H u).2
    simp only [cell,mix,reg,add,sub,mul,divide,gate,binary,sum_const,card_univ,
      Grid,Fintype.card_fin,smul_eq_mul,stageCost]
    unfold H at hs hr
    rw [Nat.mul_assoc (Fintype.card G) (K+1) 4]
    exact Nat.add_le_add_right (Nat.add_le_add_right ((Nat.add_le_add hs hr).trans_eq (two_mul _).symm) _) _

theorem optimized (hk : 0 < K) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (u : X) (l : List A) :
    (evaluate group x y η K u l).1.2 = train (game group x y hk hy) η l u ∧
    (evaluate group x y η K u l).2 ≤ l.length * stageCost G K := by
  obtain ⟨he,hc⟩ := evaluated group x y η K u l
  exact ⟨by rw [he]; exact (invariant group x y η hk hy u l).2,hc⟩

theorem guaranteeFast [Fintype A] [Nonempty G] (d : Law A)
    (hk : 0 < K) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)
    (ε : ℝ) (hp : 0 < η) (hs : 2*η ≤ 1)
    (he : 1 / (K:ℝ) + 6*η ≤ ε) (n : ℕ) (hn : 0 < n)
    (hsize : 2 * log (3 * (Fintype.card G : ℝ) * 2^(K+1)) ≤ n * η^2) :
    failure d n (fun l =>
      calibrated d group x y (fun u => (evaluate group x y η K u l).1.2) ε) ≤ 1/3 := by
  simp_rw [fun l u => (optimized group x y η hk hy u l).1]
  exact sampleBound η d group x y hk hy ε hp hs he n hn hsize

#print axioms coordinate_eq
#print axioms predict_eq
#print axioms mix_eq
#print axioms cell_eq
#print axioms evaluated
#print axioms optimized
#print axioms guaranteeFast
end MC.Fast
