import CriticalCode
noncomputable section
namespace MC.Critical
open Finset Real
open scoped Classical
variable {A I G : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]

structure Fit (I : Type) where
  grid : Finset ℝ
  unit : ∀ v ∈ grid, 0 ≤ v ∧ v ≤ 1
  rule : Rule I ↥grid

def success (d : Law A) (c : A → I) (y : A → ℝ) (x : I → G → Bool)
    (ε : ℝ) (p : Fit I) := good d c y x (fun v : ↥p.grid => v.val) p.rule ε

structure Budget (N D t n : ℕ) (h H r L η ε : ℝ) : Prop where
  dim : 0 < N
  count : 0 < n
  radius : 0 < h
  width : h ≤ H
  margin : 0 < r
  density : 0 < L
  step : 0 < η
  small : 2*η ≤ 1
  target : 3*r+12*η ≤ ε
  flips : t ≤ N/2
  scale : 4*(t:ℝ)/N * h ≤ r
  limit : h * (2:ℝ)^N * L ≤ r * ((N/2).choose t : ℝ) ∨ ¬ largeCode N h r L
  pilot : (D:ℝ)*(2/(n*H))+H^3 ≤ r*(1/6)
  train : 2*(6*N+(1/h+2+(14*H/r+2)/L)) ≤ n*η^2

variable {N D t n : ℕ} {h H r L η ε : ℝ}

omit [Nonempty G] in
lemma expertSize {V : Type} [Fintype V] (b : Budget N D t n h H r L η ε)
    (ng : Fintype.card G = N) (hc : (Fintype.card V:ℝ) ≤ 1/h+2+(14*H/r+2)/L) :
    2*log (6*(Fintype.card (Test G V):ℝ)) ≤ n*η^2 := by
  have hn := b.dim
  simp only [Test,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,ng]
  push_cast
  rw [← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hg := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<6*N)
  linarith [b.train,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

lemma failMono (d : Law A) (f g : List A → Prop) (hi : ∀ l, f l → g l) :
    failure d n g ≤ failure d n f := by
  apply iidMono
  intro l _
  by_cases hf : f l
  · rw [if_pos hf,if_pos (hi l hf)]
  rw [if_neg hf]
  split <;> norm_num

lemma onGrid {V : Type} [Fintype V] [Nonempty V] (b : Budget N D t n h H r L η ε)
    (ng : Fintype.card G = N) (c : A → I) (y : A → ℝ) (x : I → G → Bool)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (l : List A) (hl : 0 < l.length)
    (v : V → ℝ) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (mesh : Mesh (freq c l hl) (estimate c y l) v h H r L)
    (hc : (Fintype.card V:ℝ) ≤ 1/h+2+(14*H/r+2)/L) :
    ∃ fit : List A → Rule I V, ∀ d : Law A, (∑ i, pilotCost d c y H i l) ≤ r →
      failure d n (fun m => good d c y x v (fit m) ε) ≤ 1/6 := by
  let P := freq c l hl
  let a := estimate c y l
  have sol (w : Law (Test G V)) := robust P a v h H r L mesh b.radius.le b.width
    b.margin.le b.density.le (marginal w)
    (fun g => sum_nonneg fun e _ => w.pos e)
    ((sum_fiberwise univ (fun e : Test G V => e.1) w.p).trans w.total)
    N t ng b.dim b.scale b.flips x (score w)
    (scoreLipschitz w) (fun k z => bounded _ _ (coeffBound z k)) (b.limit.imp_right fun hno s z hz hb => le_of_not_gt fun hbig => hno (codeOfHard P a v h H r L mesh b.radius b.width b.margin N ng x w s z hz hb hbig))
  choose resp safe using sol
  let hb := payBound c y x v hy hv
  let g := centered (pay c y x v) resp hb
  refine ⟨run g η,?_⟩
  intro d hd
  have hw (w) : avg d (fun u => avg w (pay c y x v (resp w) u)) ≤ 3*r := by
    obtain ⟨cap,hcap,hbd,hr⟩ := safe w
    exact mixBound d c y x v hy l hl h H r b.width hd w (resp w) cap hcap hbd hr
  have done := learn d c y x v resp hb r η hw b.step b.small n b.count (expertSize b ng hc)
  refine le_trans (failMono d _ _ ?_) done
  intro m hs j
  exact (hs j).trans b.target

set_option maxHeartbeats 400000 in
lemma secondStage (b : Budget N D t n h H r L η ε)
    (ng : Fintype.card G = N) (c : A → I) (y : A → ℝ) (x : I → G → Bool)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (l : List A) (hl : 0 < l.length) :
    ∃ fit : List A → Fit I, ∀ d : Law A, (∑ i, pilotCost d c y H i l) ≤ r →
      failure d n (fun m => success d c y x ε (fit m)) ≤ 1/6 := by
  let P := freq c l hl
  let a := estimate c y l
  obtain ⟨s,hu,hc,mesh⟩ := makeMesh P a (fun i =>
    ⟨(estimateSpec c y hy l i).1,(estimateSpec c y hy l i).2.1⟩)
    h H r L b.radius b.width b.margin b.density
  let v := fun z : ↥s => z.val
  have hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1 := fun k => hu k.val k.property
  haveI : Nonempty ↥s := by
    obtain ⟨k,_⟩ := mesh.coarse 0 ⟨le_rfl,zero_le_one⟩
    exact ⟨k⟩
  obtain ⟨fit,hfit⟩ := onGrid b ng c y x hy l hl v hv mesh (by rw [Fintype.card_coe]; exact hc)
  exact ⟨fun m => ⟨s,hu,fit m⟩,hfit⟩

/-- Two independent batches. The same fitted rule works for every law. -/
def achievable (c : A → I) (y : A → ℝ) (x : I → G → Bool) (ε : ℝ) (n : ℕ) :=
  ∃ fit : List A → List A → Fit I, ∀ d : Law A,
    iid d n (fun l => failure d n (fun m => success d c y x ε (fit l m))) ≤ 1/3

theorem twoStage (b : Budget N D t n h H r L η ε)
    (ng : Fintype.card G = N) (ni : Fintype.card I = D)
    (c : A → I) (y : A → ℝ) (x : I → G → Bool)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) : achievable c y x ε n := by
  let defFit : Fit I := ⟨{0},by simp,fun _ => atom ⟨0,by simp⟩⟩
  have ex (l : List A) : ∃ f : List A → Fit I, ∀ d : Law A, l.length = n →
      (∑ i, pilotCost d c y H i l) ≤ r →
      failure d n (fun m => success d c y x ε (f m)) ≤ 1/6 := by
    by_cases hl : l.length = n
    · obtain ⟨f,hf⟩ := secondStage b ng c y x hy l (hl.symm ▸ b.count)
      exact ⟨f,fun d _ => hf d⟩
    exact ⟨fun _ => defFit,fun _ he => (hl he).elim⟩
  choose fit hf using ex
  refine ⟨fit,fun d => ?_⟩
  let goodPilot := fun l => ∑ i, pilotCost d c y H i l ≤ r
  have hp : failure d n goodPilot ≤ 1/6 := pilot d c y H r
    (lt_of_lt_of_le b.radius b.width) b.margin n b.count hy (ni.symm ▸ b.pilot)
  calc
    _ ≤ iid d n (fun l => (if goodPilot l then (0:ℝ) else 1) + 1/6) := by
      apply iidMono
      intro l hl
      split
      · rename_i hgood; rw [zero_add]; exact hf l d hl hgood
      apply le_trans (b := iid d n (fun _ => (1:ℝ)))
      · apply iidMono; intro m _; split <;> norm_num
      rw [iidConst]; norm_num
    _ ≤ 1/3 := by
      rw [iidAdd,iidConst]
      change failure d n goodPilot + _ ≤ _
      linarith
