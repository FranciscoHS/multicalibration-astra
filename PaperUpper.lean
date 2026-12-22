import Paper
noncomputable section
namespace MC.Paper
open Finset MeasureTheory Real
open scoped Classical
variable {G X : Type} [Fintype G] {K : ℕ}

def bits (p : Instance G) (w : p.Ω) := fun j => p.g j (p.x w)
def record (g : G → X → Bool) (z : Obs X) : Record G := (fun j => g j z.1,z.2.2)

lemma regularDraw (p : Instance G) (n : ℕ) (f : List (Record G) → ℝ) :
    regular p n (fun l => f (l.map (record p.g))) ∧
    trials p n (fun l => f (l.map (record p.g))) = draws p.μ (bits p) p.y n f := by
  induction n generalizing f with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    let F := fun l => ∫ w, toss (bits p) p.y (fun z => f (z::l)) w ∂p.μ
    obtain ⟨hr,ht⟩ := ih F
    refine ⟨⟨?_,hr⟩,ht⟩
    intro l
    let h := fun z => f (z :: l.map (record p.g))
    have hi := integrable_finset_sum univ fun z _ =>
      (kernelInt p.μ (bits p) p.y p.cells p.meas p.unit z).mul_const (h z)
    apply hi.congr
    apply Filter.Eventually.of_forall
    intro w
    dsimp only
    rw [Fintype.sum_prod_type,sum_eq_single (bits p w)]
    · change _ = toss (bits p) p.y h w
      simp [kernel,toss,Fintype.sum_bool]
    · intro i _ hne
      simp [kernel,Ne.symm hne]
    simp

def lift (learn : ∀ X : Type, (G → X → Bool) → List (Record G) → Q X) : Algorithm G where
  Seed := Unit
  space := ⊤
  μ := Measure.dirac ()
  prob := by infer_instance
  run X g l _ := learn X g (l.map (record g))

theorem through_cells (p : Instance G) (f : (G → Bool) → ℝ) :
    Measurable (fun w => f (bits p w)) := by
  letI : MeasurableSpace (G → Bool) := ⊤
  letI : MeasurableSingletonClass (G → Bool) := ⟨fun _ => trivial⟩
  exact (measurable_of_finite f).comp (measurable_to_countable' (f := bits p) p.cells)

theorem lifted (learn : ∀ X : Type, (G → X → Bool) → List (Record G) → Q X)
    (ε : ℝ) (p : Instance G) (n : ℕ) (ho : observable (lift learn) p) :
    success ε (lift learn) p n ↔ draws p.μ (bits p) p.y n (fun l =>
      if good (expect p) p.g (learn _ p.g l) ε then 0 else 1) ≤ 1/3 := by
  let f := fun l => if good (expect p) p.g (learn _ p.g l) ε then (0:ℝ) else 1
  obtain ⟨hr,ht⟩ := regularDraw p n f
  have he (l) : (∫ s, loss ε (lift learn) p l s ∂(lift learn).μ) = f (l.map (record p.g)) := by
    change (∫ _s, f (l.map (record p.g)) ∂(lift learn).μ) = _
    simp [integral_const,Measure.real]
  unfold success
  simp only [ho,true_and,he,hr,ht]
  have hi (l) : Integrable (loss ε (lift learn) p l) (lift learn).μ :=
    integrable_const (f (l.map (record p.g)))
  simp only [hi,implies_true,true_and]
  change 1 - draws p.μ (bits p) p.y n f ≥ _ ↔ draws p.μ (bits p) p.y n f ≤ _
  constructor <;> intro h <;> linarith

def deterministic (g : G → X → Bool) (q : (G → Bool) → ℝ)
    (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : Q X where
  support := univ.image q
  unit v hv := by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact h i
  atom x v := if q (fun j => g j x) = v then 1 else 0
  nonneg _ _ := by split <;> norm_num
  outside x v hv := if_neg (fun e => hv (mem_image.mpr ⟨_,mem_univ _,e⟩))
  total x := by simp

theorem deterministic_iff (p : Instance G) (q : (G → Bool) → ℝ)
    (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ε : ℝ) :
    good (expect p) p.g (deterministic p.g q h) ε ↔
      cellPopulation p.μ (bits p) p.y q ε := by
  rw [cellECE p.μ (bits p) p.y p.cells p.meas p.unit]
  have he (j v) : biasAt (expect p) (deterministic p.g q h) (binary (p.g j)) v =
      cellBias p.μ (bits p) p.y q j v := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp only [binary,deterministic,bits]
    change (if p.g j (p.x w) then (1:ℝ) else 0) * (if q (bits p w) = v then 1 else 0) * (v-p.y w) = _
    split_ifs <;> simp_all
  simp only [good,err,he]
  rfl

theorem fixed_upper (G : Type) [Fintype G] :
    let k := 2^Fintype.card G - 1
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, SC G ε ≤ (T : WithTop ℕ) ∧ (T:ℝ)^(k+2)*ε^(2*k) ≤ C := by
  obtain ⟨C,hC,h⟩ := Fixed.fixedUpper G
  refine ⟨C,hC,fun ε hp hs => ?_⟩
  obtain ⟨T,learn,ht,hu,hv⟩ := h ε hp hs
  refine ⟨T,(literal_iff _ _).mpr ⟨lift (fun _ g l => deterministic g (learn l) (hu l)),?_⟩,ht⟩
  intro p
  obtain ⟨n,hn,hle,he⟩ := hv _ p.μ (bits p) p.y p.cells p.meas p.unit
  have hobs : observable (lift (fun _ g l => deterministic g (learn l) (hu l))) p := by
    intro l s v
    exact through_cells p (fun i => if learn (l.map (record p.g)) i = v then 1 else 0)
  refine ⟨n,hn,hle,(lifted _ _ _ _ hobs).mpr ?_⟩
  simp_rw [deterministic_iff]
  exact he

#print axioms regularDraw
#print axioms lifted
#print axioms deterministic_iff
#print axioms fixed_upper

lemma grid_inj (hk : 0 < K) : Function.Injective (value (K := K)) := by
  intro i j h
  have he := (div_left_inj' (by positivity : (K:ℝ) ≠ 0)).mp h
  exact Fin.ext (by exact_mod_cast he)

def grid (hk : 0 < K) (g : G → X → Bool) (q : Policy (G → Bool) K) : Q X where
  support := univ.image (value (K := K))
  unit v hv := by obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact unitValue hk _
  atom x v := ∑ i, if value i = v then (q (fun j => g j x)).p i else 0
  nonneg x v := sum_nonneg fun i _ => by split; exact (q _).pos _; exact le_rfl
  outside x v hv := by
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro hi
    exact hv (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  total x := by
    rw [sum_comm]
    simpa using (q (fun j => g j x)).total

omit [Fintype G] in
theorem grid_iff (hk : 0 < K) (p : Instance G) (q : Policy (G → Bool) K) (ε : ℝ) :
    good (expect p) p.g (grid hk p.g q) ε ↔ population p.μ (bits p) p.y q ε := by
  have he (j : G) (i : Grid K) : biasAt (expect p) (grid hk p.g q) (binary (p.g j)) (value i) =
      ∫ w, if bits p w j then (q (bits p w)).p i * (value i-p.y w) else 0 ∂p.μ := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp [grid,(grid_inj hk).eq_iff,bits,binary]
    rfl
  unfold good err population
  apply forall_congr'
  intro j
  change (∑ v ∈ univ.image (value (K := K)), |biasAt _ _ _ v|) ≤ ε ↔ _
  rw [sum_image (grid_inj hk).injOn]
  simp_rw [he]

theorem additive_upper [Nonempty G] (ε : ℝ) (hp : 0 < ε) (hs : ε ≤ 1) (n : ℕ)
    (hn : 0 < n)
    (hsize : 288 * (log (3 * (Fintype.card G : ℝ)) + (2/ε + 2)*log 2) / ε^2 ≤ n) :
    commonSC G ε ≤ (n : WithTop ℕ) := by
  obtain ⟨learn,h⟩ := additive (bitGroup (G := G)) Prod.fst label labelUnit ε hp hs n hn hsize
  have hk : 0 < ⌈2/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine (common_iff _ _).mpr ⟨lift (fun _ g l => grid hk g (learn l)),n,hn,le_rfl,?_⟩
  intro p
  have hobs : observable (lift (fun _ g l => grid hk g (learn l))) p := by
    intro l s v
    exact through_cells p fun i => ∑ j, if value j = v then (learn (l.map (record p.g)) i).p j else 0
  apply (lifted _ _ _ _ hobs).mpr
  simp_rw [grid_iff]
  rw [drawLaw p.μ (bits p) p.y p.cells p.meas p.unit]
  simp_rw [preserve p.μ (bits p) p.y p.cells p.meas p.unit]
  exact h _

#print axioms grid_iff
#print axioms additive_upper
end MC.Paper
