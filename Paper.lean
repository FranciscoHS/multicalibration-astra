import Fixed
import Common
import Equivalence
import Menus
noncomputable section
namespace MC.Paper
open Finset MeasureTheory
open scoped Classical
variable {X G : Type}

/-- CLNR Definition 1. The shared support can depend on the trained predictor. -/
structure Q (X : Type) where
  support : Finset ℝ
  unit : ∀ v ∈ support, v ∈ Set.Icc (0:ℝ) 1
  atom : X → ℝ → ℝ
  nonneg : ∀ x v, 0 ≤ atom x v
  outside : ∀ x v, v ∉ support → atom x v = 0
  total : ∀ x, ∑ v ∈ support, atom x v = 1

def Q.index (q : Q X) := (Fintype.equivFin ↥q.support).symm

def Q.encode (q : Q X) : Forecast X where
  n := Fintype.card ↥q.support
  out i := (q.index i).val
  q x := {
    p := fun i => q.atom x (q.index i).val
    pos := fun i => q.nonneg _ _
    total := by
      rw [Equiv.sum_comp q.index (fun i => q.atom x i.val)]
      simpa [Finset.sum_attach] using q.total x }

theorem encoded (q : Q X) :
    Function.Injective q.encode.out ∧
    (∀ i, q.encode.out i ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ x v, (∑ i, if q.encode.out i = v then (q.encode.q x).p i else 0) = q.atom x v := by
  refine ⟨fun _ _ h => q.index.injective (Subtype.ext h),
    fun i => q.unit _ (q.index i).property,fun x v => ?_⟩
  change (∑ i : Fin (Fintype.card ↥q.support), if (q.index i).val = v then q.atom x (q.index i).val else 0) = _
  by_cases hv : v ∈ q.support
  · obtain ⟨i,hi⟩ := q.index.surjective ⟨v,hv⟩
    rw [sum_eq_single i]
    · simp [Q.encode,hi]
    · intro j _ hj
      exact if_neg (fun h => hj (q.index.injective ((Subtype.ext h : q.index j = (⟨v,hv⟩ : ↥q.support)).trans hi.symm)))
    simp
  rw [q.outside x v hv]
  apply sum_eq_zero
  intro i _
  apply if_neg
  intro he
  exact hv (he ▸ (q.index i).property)

/-- Definition 2, using the expectation with the actual label. -/
abbrev Expect (X : Type) := (X → ℝ → ℝ) → ℝ
def biasAt (P : Expect X) (q : Q X) (w : X → ℝ) (v : ℝ) :=
  P fun x y => w x * q.atom x v * (v-y)
def err (P : Expect X) (q : Q X) (w : X → ℝ) :=
  ∑ v ∈ q.support, |biasAt P q w v|
def binary (g : X → Bool) (x : X) : ℝ := if g x then 1 else 0
def good (P : Expect X) (g : G → X → Bool) (q : Q X) (ε : ℝ) :=
  ∀ j, err P q (binary (g j)) ≤ ε

def mc [Fintype G] [Nonempty G] (P : Expect X) (g : G → X → Bool) (q : Q X) :=
  univ.sup' univ_nonempty (fun j => err P q (binary (g j)))

theorem max_iff [Fintype G] [Nonempty G] (P : Expect X) (g : G → X → Bool)
    (q : Q X) (ε : ℝ) : mc P g q ≤ ε ↔ good P g q ε := by
  simp [mc,sup'_le_iff,good]

section Finite
variable [Fintype X] (d : Law X) (t : X → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)

def bern : Expect X := fun f =>
  avg (experiment d t ht) (fun z => f z.1 (if z.2 then 1 else 0))

theorem regress (q : Q X) (w : X → ℝ) (v : ℝ) :
    biasAt (bern d t ht) q w v =
      ∑ i, d.p i * w i * q.atom i v * (v-t i) := by
  rw [biasAt,bern,avg,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [experiment,Fintype.sum_bool,coin]
  ring

theorem finite_iff (g : G → X → Bool) (q : Q X) (ε : ℝ) :
    good (bern d t ht) g q ε ↔ accurate d g t q.encode.q q.encode.out ε := by
  unfold good accurate
  apply forall_congr'
  intro j
  have he : err (bern d t ht) q (binary (g j)) =
      ∑ v, |bucket d g t q.encode.q q.encode.out j v| := by
    unfold err
    rw [← sum_attach]
    change (∑ x : ↥q.support, |biasAt (bern d t ht) q (binary (g j)) x.val|) = _
    rw [← Equiv.sum_comp q.index (fun x => |biasAt (bern d t ht) q (binary (g j)) x.val|)]
    apply sum_congr rfl
    intro v _
    rw [regress]
    congr 1
    apply sum_congr rfl
    intro i _
    cases h : g j i <;> simp [binary,h,residual,Q.encode]
  rw [he]
end Finite

/-- Definition 6. Empty feasible sets have cost infinity. -/
def first (p : ℕ → Prop) : WithTop ℕ := ⨅ n : {n : ℕ // 1 ≤ n ∧ p n}, (n.val : WithTop ℕ)

theorem inf_le {I : Type*} (f : I → WithTop ℕ) (T : ℕ) :
    (⨅ i, f i) ≤ (T : WithTop ℕ) ↔ ∃ i, f i ≤ (T : WithTop ℕ) := by
  constructor
  · intro h
    by_contra! hn
    have hh : ((T+1 : ℕ) : WithTop ℕ) ≤ ⨅ i, f i := by
      apply le_iInf
      intro i
      specialize hn i
      by_cases he : f i = ⊤
      · rw [he]; exact le_top
      obtain ⟨n,hf⟩ := WithTop.ne_top_iff_exists.mp he
      rw [← hf] at hn ⊢
      exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hn)
    exact (Nat.not_succ_le_self T) (WithTop.coe_le_coe.mp (hh.trans h))
  rintro ⟨i,h⟩
  exact (iInf_le f i).trans h

theorem first_iff (p : ℕ → Prop) (T : ℕ) :
    first p ≤ (T : WithTop ℕ) ↔ ∃ n, 1 ≤ n ∧ n ≤ T ∧ p n := by
  rw [first,inf_le]
  constructor
  · rintro ⟨⟨n,h,hp⟩,ht⟩
    exact ⟨n,h,WithTop.coe_le_coe.mp ht,hp⟩
  rintro ⟨n,h,ht,hp⟩
  exact ⟨⟨n,h,hp⟩,WithTop.coe_le_coe.mpr ht⟩

section Order
variable {L I : Type*} (win : L → I → ℕ → Prop)
def literal := ⨅ a, ⨆ i, first (win a i)
def common := ⨅ a, first (fun n => ∀ i, win a i n)

theorem literal_iff (T : ℕ) :
    literal win ≤ (T : WithTop ℕ) ↔ ∃ a, ∀ i, ∃ n, 1 ≤ n ∧ n ≤ T ∧ win a i n := by
  simp only [literal,inf_le,iSup_le_iff,first_iff]

theorem common_iff (T : ℕ) :
    common win ≤ (T : WithTop ℕ) ↔ ∃ a n, 1 ≤ n ∧ n ≤ T ∧ ∀ i, win a i n := by
  simp only [common,inf_le,first_iff]

theorem order : literal win ≤ common win := by
  apply le_iInf
  intro a
  apply le_trans (iInf_le _ a)
  apply iSup_le
  intro i
  apply le_iInf
  intro n
  exact iInf_le (fun z : {z : ℕ // 1 ≤ z ∧ win a i z} => (z.val : WithTop ℕ))
    ⟨n.val,n.property.1,n.property.2 i⟩
end Order

theorem strict_example : literal (fun (_ : Unit) (i : Bool) n =>
    n = if i then 1 else 2) ≤ ((2:ℕ) : WithTop ℕ) ∧
    ¬common (fun (_ : Unit) (i : Bool) n =>
    n = if i then 1 else 2) ≤ ((2:ℕ) : WithTop ℕ) := by
  rw [literal_iff,common_iff]
  constructor
  · exact ⟨(),fun i => by cases i; exact ⟨2,by decide,le_rfl,rfl⟩; exact ⟨1,le_rfl,by decide,rfl⟩⟩
  rintro ⟨_,n,_,_,h⟩
  have h1 : n = 1 := h true
  have h2 : n = 2 := h false
  omega

/-- Raw observations, augmented with independent Bernoulli(label) coins.
The learner may ignore the coins. For binary labels they are deterministic. -/
abbrev Obs (X : Type) := X × ℝ × Bool
structure Algorithm (G : Type) where
  Seed : Type
  space : MeasurableSpace Seed
  μ : @Measure Seed space
  prob : @IsProbabilityMeasure Seed space μ
  run : ∀ X : Type, (G → X → Bool) → List (Obs X) → Seed → Q X

attribute [instance] Algorithm.space Algorithm.prob

structure Instance (G : Type) where
  X : Type
  g : G → X → Bool
  Ω : Type
  space : MeasurableSpace Ω
  μ : @Measure Ω space
  prob : @IsProbabilityMeasure Ω space μ
  x : Ω → X
  y : Ω → ℝ
  cells : ∀ i : G → Bool, @MeasurableSet Ω space {w | (fun j => g j (x w)) = i}
  meas : @Measurable Ω ℝ space _ y
  unit : ∀ w, 0 ≤ y w ∧ y w ≤ 1

attribute [instance] Instance.space Instance.prob

def expect (p : Instance G) : Expect p.X :=
  fun f => ∫ w, f (p.x w) (p.y w) ∂p.μ

def addObs (p : Instance G) (f : List (Obs p.X) → ℝ) (l : List (Obs p.X)) (w : p.Ω) :=
  p.y w * f ((p.x w,p.y w,true)::l) + (1-p.y w) * f ((p.x w,p.y w,false)::l)

def trials (p : Instance G) : ℕ → (List (Obs p.X) → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => trials p n fun l => ∫ w, addObs p f l w ∂p.μ

def regular (p : Instance G) : ℕ → (List (Obs p.X) → ℝ) → Prop
  | 0, _ => True
  | n+1, f => (∀ l, Integrable (addObs p f l) p.μ) ∧
      regular p n (fun l => ∫ w, addObs p f l w ∂p.μ)

def loss (ε : ℝ) (a : Algorithm G) (p : Instance G) (l : List (Obs p.X)) (s : a.Seed) :=
  if good (expect p) p.g (a.run _ p.g l s) ε then (0:ℝ) else 1

def observable (a : Algorithm G) (p : Instance G) :=
  ∀ l s v, Measurable (fun w => (a.run _ p.g l s).atom (p.x w) v)

def success (ε : ℝ) (a : Algorithm G) (p : Instance G) (n : ℕ) :=
  let f := fun l => ∫ s, loss ε a p l s ∂a.μ
  observable a p ∧ (∀ l, Integrable (loss ε a p l) a.μ) ∧ regular p n f ∧ 1 - trials p n f ≥ 2/3

def SC (G : Type) (ε : ℝ) := literal (success (G := G) ε)
def commonSC (G : Type) (ε : ℝ) := common (success (G := G) ε)

#print axioms encoded
#print axioms max_iff
#print axioms regress
#print axioms finite_iff
#print axioms literal_iff
#print axioms common_iff
#print axioms order
#print axioms strict_example
end MC.Paper
