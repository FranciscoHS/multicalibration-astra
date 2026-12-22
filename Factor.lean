import Multicalibration
noncomputable section
namespace MC.Fast
open Finset Real
variable {K : ℕ} {G X A : Type} [Fintype G]

abbrev Table (G : Type) (K : ℕ) := G → Grid K → ℝ
def weight (h : Grid K → ℝ) (s : Grid K → Bool) :=
  exp (∑ i, h i * sign (s i))
def mass (z : ℝ) := exp z + exp (-z)
def meanSign (z : ℝ) := (exp z - exp (-z)) / mass z

lemma positive (z : ℝ) : 0 < mass z := add_pos (exp_pos _) (exp_pos _)

theorem hyperbolic (z : ℝ) : mass z = 2 * cosh z ∧ meanSign z = tanh z := by
  rw [tanh_eq_sinh_div_cosh,cosh_eq,sinh_eq]
  unfold meanSign mass
  constructor
  · ring
  field_simp

lemma localSum (z : ℝ) : ∑ b : Bool, exp (z * sign b) = mass z := by
  simp [Fintype.sum_bool,sign,mass]

theorem partition (h : Grid K → ℝ) :
    ∑ s, weight h s = ∏ i, mass (h i) := by
  simp_rw [weight,exp_sum,← localSum]
  exact (Fintype.prod_sum (κ := fun _ : Grid K => Bool)
    (fun i b => exp (h i * sign b))).symm

theorem marginal (h : Grid K → ℝ) (i : Grid K) :
    ∑ s, weight h s * sign (s i) = (∏ j, mass (h j)) * meanSign (h i) := by
  let f := fun (j : Grid K) b => exp (h j * sign b) * (if i = j then sign b else 1)
  have he (j) : ∑ b, f j b = mass (h j) * (if i = j then meanSign (h j) else 1) := by
    by_cases hj : i = j
    · simp [f,hj,Fintype.sum_bool,sign,meanSign,mul_div_cancel₀ _ (positive _).ne',mass]
      have hp := positive (h j)
      unfold mass at hp
      field_simp
      ring
    simp [f,hj,sign,mass]
  have hu (s : Grid K → Bool) : weight h s * sign (s i) = ∏ j, f j (s j) := by
    simp only [weight,exp_sum,f,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]
  simp_rw [hu]
  rw [← Fintype.prod_sum (κ := fun _ : Grid K => Bool) f]
  simp only [he,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]

variable (group : G → X → Bool) (x : A → X) (y : A → ℝ) (η : ℝ)

def compressedScore (H : Table G K) (u : X) (i : Grid K) :=
  ∑ j, if group j u then
    (∏ v, mass (η * H j v)) * meanSign (η * H j i) else 0

def play (H : Table G K) : Policy X K :=
  fun u => (respond (compressedScore group η H u)).1

def update (H : Table G K) (q : Law (Grid K)) (a : A) : Table G K :=
  fun j i => H j i + if group j (x a) then q.p i * (value i - y a) else 0

/-- State plus the running mixture at one requested context. -/
def run (K : ℕ) (u : X) : List A → Table G K × Law (Grid K)
  | [] => (fun _ _ => 0,point 0)
  | a :: l =>
    let prev := run K u l
    let q := play group η prev.1
    (update group x y prev.1 (q (x a)) a,
      blend prev.2 (q u) l.length 1 (by positivity) (by norm_num) (by positivity))

def linear (H : Table G K) (e : Expert G K) := ∑ i, H e.1 i * sign (e.2 i)

theorem score_eq (H : Table G K) (u : X) (i : Grid K) :
    score group (fun e => exp (η * linear H e)) u i = compressedScore group η H u i := by
  rw [score,Fintype.sum_prod_type,compressedScore]
  apply sum_congr rfl
  intro j _
  by_cases hj : group j u = true
  · simp only [coeff,hj,if_true,linear,mul_sum,← mul_assoc]
    exact marginal (fun v => η * H j v) i
  simp [coeff,hj]

omit [Fintype G] in
lemma step (H : Table G K) (q : Policy X K) (a : A) (e : Expert G K) :
    linear (update group x y H (q (x a)) a) e = linear H e + payoff group x y q a e := by
  simp only [linear,update,add_mul,sum_add_distrib,payoff,avg,coeff]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> ring

variable (hk : 0 < K) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)

theorem invariant (u : X) (l : List A) :
    (∀ e, emp (game group x y hk hy) η l e = linear (run group x y η K u l).1 e) ∧
    (run group x y η K u l).2 = train (game group x y hk hy) η l u := by
  induction l with
  | nil => simp [emp,linear,run,train]
  | cons a l ih =>
    have he : nextPlay (game group x y hk hy) η l =
        play group η (run group x y η K u l).1 := by
      funext v
      simp only [nextPlay,ih.1]
      change (respond (score group _ v)).1 = _
      rw [funext (score_eq group η _ v)]
      rfl
    constructor
    · intro e
      rw [emp]; dsimp only; rw [ih.1 e]
      change _ + payoff group x y (nextPlay (game group x y hk hy) η l) a e = _
      rw [he,run]
      exact (step group x y _ _ _ _).symm
    rw [run,train,he]
    simp only [ih.2]

#print axioms hyperbolic
#print axioms partition
#print axioms marginal
#print axioms score_eq
#print axioms invariant
end MC.Fast
