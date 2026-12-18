import Fixed
import Population

noncomputable section
namespace MC.Fixed
open Finset Real
open scoped Classical

structure Cell where
  p : ℝ
  v : ℝ
  hp : 0 ≤ p
  hv : 0 ≤ v ∧ v ≤ 1

abbrev Code (m : ℕ) := Fin 4 × Fin (8*m)

def level (R : ℝ) (x : Cell) := ⌊x.p/R⌋₊
def index (R : ℝ) (m : ℕ) (x : Cell) := ⌊(level R x + (1:ℝ))*x.v*m⌋₊

def encode (R : ℝ) (m : ℕ) (hm : 0 < m) (x : Cell) : Code m :=
  (⟨level R x % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨index R m x % (8*m), Nat.mod_lt _ (by omega)⟩)

lemma nearby {a b k : ℕ} (h : a % k = b % k) (h1 : a < b+k) (h2 : b < a+k) :
    a = b := by
  have ha := Nat.mod_add_div a k
  have hb := Nat.mod_add_div b k
  rcases lt_trichotomy (a/k) (b/k) with hh|hh|hh
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at this
    omega
  · rw [hh] at ha; omega
  have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hh)
  rw [Nat.mul_succ] at this
  omega

lemma sameFloor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ}
    (h : ⌊x⌋₊ % k = ⌊y⌋₊ % k) (hd : |x-y| + 1 ≤ k) :
    ⌊x⌋₊ = ⌊y⌋₊ := by
  have hh := abs_le.mp (show |x-y| ≤ (k:ℝ)-1 by linarith)
  apply nearby h
  · rw [Nat.floor_lt hx,Nat.cast_add]
    linarith [Nat.lt_floor_add_one y]
  rw [Nat.floor_lt hy,Nat.cast_add]
  linarith [Nat.lt_floor_add_one x]

def fits (R P Y : ℝ) (x : Cell) := |x.p - P| ≤ R ∧ |x.p*x.v - Y| ≤ R

lemma decodeBound (R P Y : ℝ) (hr : 0 < R) (m : ℕ) (hm : 0 < m)
    (x z : Cell) (hx : fits R P Y x) (hz : fits R P Y z)
    (he : encode R m hm x = encode R m hm z) :
    |x.p*z.v - x.p*x.v| ≤ R/m := by
  have hp := abs_le.mp hx.1
  have hq := abs_le.mp hz.1
  have h1 := abs_le.mp hx.2
  have h2 := abs_le.mp hz.2
  have hl : level R x = level R z := by
    refine sameFloor (div_nonneg x.hp hr.le) (div_nonneg z.hp hr.le)
      (congrArg (fun c => c.1.val) he) ?_
    rw [← sub_div,abs_div,abs_of_pos hr]
    norm_num
    have hh : |x.p-z.p|/R ≤ 2 := (div_le_iff₀ hr).mpr (abs_le.mpr (by constructor <;> linarith))
    linarith
  have hu : |x.p*z.v - x.p*x.v| ≤ 4*R := by
    have hh := mul_le_mul_of_nonneg_right (show x.p-z.p ≤ 2*R by linarith) z.hv.1
    have hh' := mul_le_mul_of_nonneg_right (show z.p-x.p ≤ 2*R by linarith) z.hv.1
    rw [abs_le]
    constructor <;> nlinarith [z.hv.2]
  let L : ℝ := level R x
  have hlo : L * R ≤ x.p := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg x.hp hr.le))
  have hhi : x.p ≤ (L+1)*R := ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)).le
  have hv : |z.v-x.v| ≤ 1 := abs_le.mpr (by constructor <;> linarith [x.hv,z.hv])
  have hd : (L+1) * |z.v-x.v| ≤ 5 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg x.hp] at hu
    have hh := mul_le_mul_of_nonneg_right hlo (abs_nonneg (z.v-x.v))
    have ht : L * |z.v-x.v| ≤ 4 := by apply le_of_mul_le_mul_left _ hr; linarith
    linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ L+1 := by unfold L; positivity
  have hidx : ⌊(L+1)*z.v*m⌋₊ = ⌊(L+1)*x.v*m⌋₊ := by
    have hi : index R m z % (8*m) = index R m x % (8*m) :=
      congrArg (fun c => c.2.val) he.symm
    unfold index at hi
    rw [← hl] at hi
    refine sameFloor (mul_nonneg (mul_nonneg hL z.hv.1) (by positivity))
      (mul_nonneg (mul_nonneg hL x.hv.1) (by positivity)) hi ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hL,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ m)]
  have hb : (L+1)*|z.v-x.v| *m ≤ 1 := by
    have h₁ := Nat.floor_le (mul_nonneg (mul_nonneg hL z.hv.1) (by positivity : (0:ℝ) ≤ m))
    have h₂ := Nat.floor_le (mul_nonneg (mul_nonneg hL x.hv.1) (by positivity : (0:ℝ) ≤ m))
    have h₃ := Nat.lt_floor_add_one ((L+1)*z.v*m)
    have h₄ := Nat.lt_floor_add_one ((L+1)*x.v*m)
    rw [hidx] at h₁ h₃
    rw [← abs_of_nonneg hL,← abs_mul,← abs_of_nonneg (by positivity : (0:ℝ) ≤ m),← abs_mul,abs_le]
    constructor <;> linarith
  rw [← mul_sub,abs_mul,abs_of_nonneg x.hp,le_div_iff₀ (by positivity : (0:ℝ) < m)]
  linarith [mul_le_mul_of_nonneg_left hb hr.le,
    mul_le_mul_of_nonneg_right hhi (mul_nonneg (abs_nonneg (z.v-x.v)) (by positivity : (0:ℝ) ≤ m))]

def decode (R : ℝ) (m : ℕ) (hm : 0 < m) (b : Code m) (P Y : ℝ) :=
  if h : ∃ z, fits R P Y z ∧ encode R m hm z = b then h.choose.v else 0

lemma decodeUnit (R : ℝ) (m : ℕ) (hm : 0 < m) (b : Code m) (P Y : ℝ) :
    0 ≤ decode R m hm b P Y ∧ decode R m hm b P Y ≤ 1 := by
  unfold decode
  split
  · rename_i h; exact h.choose.hv
  norm_num

lemma correct (R : ℝ) (hr : 0 < R) (m : ℕ) (hm : 0 < m) (P Y : ℝ) (x : Cell)
    (hx : fits R P Y x) :
    |x.p * decode R m hm (encode R m hm x) P Y - x.p*x.v| ≤ R/m := by
  unfold decode
  split
  · rename_i h
    exact decodeBound R P Y hr m hm x h.choose hx h.choose_spec.1 h.choose_spec.2.symm
  rename_i h
  exact False.elim (h ⟨x,hx,rfl⟩)

variable {G : Type} [Fintype G]
abbrev Data (G : Type) := List (Record G)
abbrev Cells (G : Type) := G → Bool

def P (l : Data G) (i : Cells G) := total (mass Prod.fst i) l / l.length
def Y (l : Data G) (i : Cells G) := total (part Prod.fst label i) l / l.length

variable (d : Law (Record G))
def p (i : Cells G) := avg d (mass Prod.fst i)
def y (i : Cells G) := avg d (part Prod.fst label i)

lemma stats (i : Cells G) : 0 ≤ y d i ∧ y d i ≤ p d i := by
  constructor
  · apply sum_nonneg
    intro z _
    apply mul_nonneg (d.pos _)
    unfold part
    split
    · exact (labelUnit _).1
    exact le_rfl
  apply mono
  intro z
  unfold mass part
  split
  · exact (labelUnit _).2
  exact le_rfl

def truth (i : Cells G) : Cell where
  p := p d i
  v := y d i / p d i
  hp := (stats d i).1.trans (stats d i).2
  hv := by
    obtain ⟨h,h'⟩ := stats d i
    rcases (h.trans h').eq_or_lt with he|he
    · simp [← he]
    exact ⟨div_nonneg h he.le,(div_le_one he).mpr h'⟩

lemma product (i : Cells G) : (truth d i).p * (truth d i).v = y d i := by
  obtain ⟨h,h'⟩ := stats d i
  rcases (h.trans h').eq_or_lt with he|he
  · simp [truth,← he,show y d i = 0 by linarith]
  exact mul_div_cancel₀ _ he.ne'

def radius (G : Type) [Fintype G] (N : ℕ) :=
  3*(1 + Fintype.card (Cells G) : ℝ) / √(N:ℝ)

def typical (N : ℕ) (l : Data G) :=
  ∀ i, fits (radius G N) (P l i) (Y l i) (truth d i)

lemma concentration (N n : ℕ) (hN : 0 < N) (hn : N ≤ n) :
    failure d n (typical d N) ≤ 1/3 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (hN.trans_le hn)
  have ht := sqrt_pos_of_pos (by positivity : 0 < (N:ℝ))
  have hr : 0 < radius G N := by unfold radius; positivity
  let c : Record G → Cells G := Prod.fst
  let f := deviation d c (fun _ => 1)
  let g := deviation d c label
  apply le_of_mul_le_mul_left _ (mul_pos hp hr)
  unfold failure
  rw [← iidMul]
  refine le_trans (b := iid d n fun l => f l + g l) ?_ ?_
  · apply iidMono
    intro l hl
    split
    · rw [mul_zero]
      exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    rename_i h
    rw [mul_one]
    by_contra! hlt
    apply h
    intro i
    have hu : |err d (mass c i) l| + |err d (part c label i) l| ≤ f l + g l :=
      add_le_add (single_le_sum (f := fun j => |err d (mass c j) l|)
        (fun _ _ => abs_nonneg _) (mem_univ i))
        (single_le_sum (f := fun j => |err d (part c label j) l|)
        (fun _ _ => abs_nonneg _) (mem_univ i))
    have aux (b : Record G → ℝ) (hb : |err d b l| ≤ n * radius G N) :
        |avg d b - total b l / l.length| ≤ radius G N := by
      rw [abs_sub_comm,hl,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
      unfold err at hb
      rw [hl] at hb
      simpa [mul_comm] using hb
    constructor
    · exact aux (mass c i) (by linarith [abs_nonneg (err d (part c label i) l)])
    rw [product]
    exact aux (part c label i) (by linarith [abs_nonneg (err d (mass c i) l)])
  rw [iidAdd]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) ht)
  have h1 := deviationBound d c (fun _ => 1) (fun _ => by norm_num) n _ ht
  have h2 := deviationBound d c label labelUnit n _ ht
  rw [sq_sqrt (by positivity)] at h1 h2
  have eq : 2*√(N:ℝ)*(n * radius G N * (1/3)) =
      2*n*(1 + Fintype.card (Cells G) : ℝ) := by unfold radius; field_simp; ring
  rw [eq]
  unfold f g
  linarith [mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ n by exact_mod_cast hn)
    (by positivity : 0 ≤ (Fintype.card (Cells G):ℝ))]

lemma sufficient (q : Cells G → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i : Pattern G, |p d i.val * q i.val - y d i.val| ≤ r) :
    groupGood d label Prod.fst q (Fintype.card (Pattern G) * r) := by
  intro j s hs
  let f := fun i : Cells G => if i j then s (q i) * (p d i * q i - y d i) else 0
  have eq : avg d (fun z => if z.1 j then s (q z.1) * (q z.1 - label z) else 0) =
      ∑ i, f i := by
    have hh : ∀ i, f i = avg d (fun z => if z.1 = i then
        (if i j then s (q i) * (q i - label z) else 0) else 0) := by
      intro i
      unfold f p y
      rw [mul_comm (avg _ _), ← avgMul, ← avgSub, ← avgMul]
      cases hi : i j
      · simp [const]
      simp only [if_true]
      apply congrArg (avg d)
      funext z
      unfold mass part
      split <;> ring
    simp_rw [hh]
    unfold avg
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum]
    simp
  rw [eq,← Fintype.sum_subtype_add_sum_subtype (fun i : Cells G => i ≠ fun _ => false)]
  have hz : ∀ i : {i : Cells G // ¬i ≠ fun _ => false}, f i.val = 0 := by
    intro i
    simp [f,not_not.mp i.property]
  simp_rw [hz,sum_const_zero,add_zero]
  calc
    _ ≤ ∑ _i : Pattern G, r := by
      apply sum_le_sum
      intro i _
      unfold f
      split
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (h i)
      exact hr
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

abbrev Book (G : Type) (m : ℕ) := Pattern G → Code m

def budget (G : Type) [Fintype G] (m : ℕ) := Fintype.card (Book G m)

lemma budgetEq (G : Type) [Fintype G] (m : ℕ) :
    budget G m = (32*m)^(2^Fintype.card G - 1) := by
  unfold budget Book Code
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,dimension]
  congr 1
  ring

def readBook (m : ℕ) (hm : 0 < m) (l : Data G) : Book G m :=
  if h : l.length - budget G m < budget G m then
    (Fintype.equivFin (Book G m)).symm ⟨_,h⟩
  else fun _ => (⟨0,by decide⟩,⟨0,by omega⟩)

def predict (m : ℕ) (hm : 0 < m) (l : Data G) (i : Cells G) :=
  if h : i ≠ fun _ => false then
    decode (radius G (budget G m)) m hm (readBook m hm l ⟨i,h⟩) (P l i) (Y l i) else 0

def accuracy (G : Type) [Fintype G] (m : ℕ) :=
  Fintype.card (Pattern G) * (radius G (budget G m) / m)

theorem menu (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, budget G m ≤ n ∧ n ≤ 2 * budget G m ∧
      failure d n (fun l => groupGood d label Prod.fst (predict m hm l) (accuracy G m)) ≤ 1/3 := by
  let N := budget G m
  have hN : 0 < N := by unfold N; rw [budgetEq]; positivity
  let b : Book G m := fun i => encode (radius G N) m hm (truth d i.val)
  let a := Fintype.equivFin (Book G m) b
  have ha : a.val < N := a.isLt
  let n := N + a.val
  refine ⟨n,by omega,by omega,?_⟩
  refine le_trans ?_ (concentration d N n hN (by omega))
  unfold failure
  apply iidMono
  intro l hl
  split
  · split <;> norm_num
  rename_i h
  split
  · rename_i hgood
    exfalso
    apply h
    have hread : readBook m hm l = b := by
      have hh : l.length - budget G m = a.val := by change l.length - N = _; omega
      unfold readBook
      rw [dif_pos (by rw [hh]; exact ha)]
      exact (congrArg (Fintype.equivFin (Book G m)).symm (Fin.ext hh)).trans
        ((Fintype.equivFin (Book G m)).symm_apply_apply b)
    have hr : 0 < radius G N := by unfold radius; positivity
    apply sufficient d _ (radius G N / m) (by positivity)
    intro i
    unfold predict
    rw [dif_pos i.property,hread,← product]
    exact correct _ hr m hm _ _ _ (hgood i.val)
  exact le_rfl

lemma chooseScale (k : ℕ) (D ε : ℝ) (hd : 1 ≤ D) (hp : 0 < ε) (hs : ε ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ D ≤ (m:ℝ)^(k+2)*ε^2 ∧
      (m:ℝ)^(k+2)*ε^2 ≤ 2^(k+2)*D := by
  let ok := fun m : ℕ => 0 < m ∧ D ≤ (m:ℝ)^(k+2)*ε^2
  have hex : ∃ m, ok m := by
    obtain ⟨m,hm⟩ := exists_nat_gt (D/ε^2)
    have h : (0:ℝ) < m := lt_trans (div_pos (by linarith : 0 < D) (by positivity)) hm
    have hh : 0 < m := by exact_mod_cast h
    refine ⟨m,hh,(div_le_iff₀ (by positivity : 0 < ε^2)).mp (hm.le.trans ?_)⟩
    exact le_self_pow₀ (by exact_mod_cast hh) (by omega)
  let m := Nat.find hex
  have h : ok m := Nat.find_spec hex
  refine ⟨m,h.1,h.2,?_⟩
  have hm := h.1
  by_cases he : m = 1
  · rw [he,Nat.cast_one,one_pow,one_mul]
    exact (show ε^2 ≤ D by nlinarith).trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by norm_num)))
  have ht : ((m-1:ℕ):ℝ)^(k+2)*ε^2 ≤ D :=
    le_of_not_ge (fun hh => Nat.find_min hex (show m-1 < m by omega) ⟨by omega,hh⟩)
  have hv : (m:ℝ) ≤ 2*((m-1:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m-1) by omega)
  have hv' := pow_le_pow_left₀ (by positivity) hv (k+2)
  rw [mul_pow] at hv'
  exact (mul_le_mul_of_nonneg_right hv' (sq_nonneg ε)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by positivity))

def factor (G : Type) [Fintype G] :=
  1 + (Fintype.card (Pattern G) : ℝ) * (3*(1 + Fintype.card (Cells G)))

lemma scaleAccuracy (m : ℕ) (hm : 0 < m) (ε : ℝ) (hp : 0 < ε)
    (h : factor G ^ 2 ≤ (m:ℝ)^(Fintype.card (Pattern G)+2)*ε^2) :
    accuracy G m ≤ ε := by
  have hn : 0 < budget G m := by rw [budgetEq]; positivity
  have hh : (m:ℝ) ^ Fintype.card (Pattern G) ≤ budget G m := by
    rw [budgetEq,dimension,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ) < m by positivity]) _
  rw [pow_add] at h
  have ht : factor G ≤ √(budget G m : ℝ) * m * ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    exact h.trans (by gcongr)
  unfold accuracy radius
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < m),← mul_div_assoc,
      div_le_iff₀ (by positivity : 0 < √(budget G m : ℝ))]
  unfold factor at ht
  linarith

theorem fixedUpper (G : Type) [Fintype G] :
    let k := 2^Fintype.card G - 1
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (T : ℕ) (learn : Data G → Cells G → ℝ),
        (T:ℝ)^(k+2)*ε^(2*k) ≤ C ∧
        (∀ l i, 0 ≤ learn l i ∧ learn l i ≤ 1) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (u : Ω → G → Bool) (y : Ω → ℝ),
          (∀ i, MeasurableSet {w | u w = i}) → Measurable y → (∀ w, 0 ≤ y w ∧ y w ≤ 1) →
          ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
          draws μ u y n (fun l => if cellPopulation μ u y (learn l) ε then 0 else 1) ≤ 1/3 := by
  rw [← dimension G]
  let k := Fintype.card (Pattern G)
  have hd : 1 ≤ factor G := by unfold factor; exact le_add_of_nonneg_right (by positivity)
  have hd' : 1 ≤ factor G ^ 2 := one_le_pow₀ hd
  refine ⟨(2*32^k : ℝ)^(k+2)*(2^(k+2)*factor G ^ 2)^k,by positivity,?_⟩
  intro ε hp hs
  obtain ⟨m,hm,hlo,hhi⟩ := chooseScale k _ ε hd' hp hs
  refine ⟨2*budget G m,predict m hm,?_,?_,?_⟩
  · have eq : ((2*budget G m : ℕ):ℝ) = 2*32^k * (m:ℝ)^k := by
      rw [budgetEq,← dimension G]
      push_cast
      rw [mul_pow,mul_assoc]
    rw [eq,mul_pow, mul_assoc,← pow_mul (m:ℝ), Nat.mul_comm k (k+2),pow_mul,
        pow_mul ε,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi k) (by positivity)
  · intro l i
    unfold predict
    split
    · exact decodeUnit ..
    norm_num
  intro Ω _ μ _ u y hu hy hb
  obtain ⟨n,hn,ht,h⟩ := menu (compressed μ u y hu hy hb) m hm
  have hn' : 0 < budget G m := by rw [budgetEq]; positivity
  refine ⟨n,hn'.trans_le hn,ht,?_⟩
  rw [drawLaw μ u y hu hy hb]
  simp_rw [preserveCell μ u y hu hy hb]
  refine le_trans ?_ h
  unfold failure
  apply iidMono
  intro l _
  split
  · split <;> norm_num
  rename_i hbad
  split
  · rename_i hgood
    exact False.elim (hbad fun j s h => (hgood j s h).trans (scaleAccuracy m hm ε hp hlo))
  exact le_rfl
end MC.Fixed
