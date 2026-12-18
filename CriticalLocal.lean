import CriticalParity
noncomputable section
namespace MC.Parity
open Finset
open scoped Classical

variable {G : Type} [Fintype G]

def touch (s : G → Mask) (i : ℕ) := univ.filter (fun g => i ∈ s g)
def near (s : G → Mask) (i : ℕ) := insert i ((touch s i).biUnion s)

lemma nearSize (s : G → Mask) (k : ℕ) (hk : ∀ g, (s g).card ≤ k) (i : ℕ) :
    (near s i).card ≤ (touch s i).card*k+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=touch s i) (fun g _ => hk g)

lemma symmNear (s : G → Mask) (i j : ℕ) (h : i ∉ near s j) : j ∉ near s i := by
  intro he
  apply h
  rcases mem_insert.mp he with hi|hh
  · exact mem_insert.mpr (Or.inl hi.symm)
  obtain ⟨g,hg,hj⟩ := mem_biUnion.mp hh
  exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
    ⟨g,mem_filter.mpr ⟨mem_univ _,hj⟩,(mem_filter.mp hg).2⟩))

theorem sparsePositions (s : G → Mask) (n k C : ℕ)
    (hk : ∀ g, (s g).card ≤ k) (hc : Fintype.card G ≤ C*n) :
    ∃ b : Mask, b ⊆ range n ∧ n ≤ 2*b.card*(2*C*k*k+1) ∧
      ∀ g, (b ∩ s g).card ≤ 1 := by
  let L := (range n).filter (fun i => (touch s i).card ≤ 2*C*k)
  have he : ∑ i ∈ range n, (touch s i).card ≤ C*n*k := by
    calc
      _ = ∑ i ∈ range n, ∑ g, if i ∈ s g then 1 else 0 := by
        simp [touch,sum_boole]
      _ = ∑ g, ((range n).filter (fun i => i ∈ s g)).card := by
        rw [sum_comm]; simp [sum_boole]; rfl
      _ ≤ ∑ _g : G, k := by
        apply sum_le_sum
        intro g _
        exact (card_le_card (show (range n).filter (fun i => i ∈ s g) ⊆ s g from
          fun i hi => (mem_filter.mp hi).2)).trans (hk g)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right k hc
  have half : n ≤ 2*L.card := by
    let H := (range n).filter (fun i => ¬(touch s i).card ≤ 2*C*k)
    have hcard : L.card + H.card = n := by
      unfold L H; rw [filter_card_add_filter_neg_card_eq_card,card_range]
    have hsum : H.card*(2*C*k+1) ≤ C*n*k := by
      calc
        _ = ∑ _i ∈ H, (2*C*k+1) := by simp
        _ ≤ ∑ i ∈ H, (touch s i).card := sum_le_sum fun i hi =>
          Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
        _ ≤ _ := (sum_le_sum_of_subset (filter_subset _ _)).trans he
    apply le_of_not_gt; intro hh
    have hh' : n < 2*H.card := by omega
    nlinarith [Nat.mul_le_mul_right (C*k) hh'.le]
  let P := fun b : Mask => ∀ i ∈ b, ∀ j ∈ b, i ≠ j → j ∉ near s i
  have h0 : (L.powerset.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ card h0
  have hsub := mem_powerset.mp (mem_filter.mp hb).1
  have hsep := (mem_filter.mp hb).2
  have cover : L ⊆ b.biUnion (near s) := by
    intro i hi
    apply Classical.byContradiction
    intro hh
    have he (j) (hj : j ∈ b) : i ∉ near s j := fun h =>
      hh (mem_biUnion.mpr ⟨j,hj,h⟩)
    have hn : i ∉ b := fun h => he i h (mem_insert_self _ _)
    have hp : P (insert i b) := by
      intro j hj l hl hne
      rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hl with h|hl
      · exact (hne h.symm).elim
      · exact symmNear _ _ _ (he l hl)
      · subst l; exact he j hj
      exact hsep j hj l hl hne
    have hv := hmax (insert i b) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hsub),hp⟩)
    rw [card_insert_of_not_mem hn] at hv; omega
  refine ⟨b,hsub.trans (filter_subset _ _),?_,?_⟩
  · have hbnd : L.card ≤ b.card*(2*C*k*k+1) := by
      calc
        _ ≤ _ := card_le_card cover
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _i ∈ b, (2*C*k*k+1) := sum_le_sum fun i hi =>
          (nearSize s k hk i).trans (Nat.add_le_add_right
            (Nat.mul_le_mul_right k (mem_filter.mp (hsub hi)).2) _)
        _ = _ := by simp
    rw [mul_assoc]; omega
  intro g
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hgi⟩ := mem_inter.mp hi
  obtain ⟨hj,hgj⟩ := mem_inter.mp hj
  apply Classical.byContradiction
  intro hne
  exact hsep i hi j hj hne (mem_insert_of_mem (mem_biUnion.mpr
    ⟨g,mem_filter.mpr ⟨mem_univ _,hgi⟩,hgj⟩))

def put (b : Mask) (x : Word) (i : ℕ) :=
  decide (∃ j : Fin b.card, b.orderEmbOfFin rfl j = i ∧ x j = true)

lemma get (b : Mask) (x : Word) (j : Fin b.card) :
    put b x (b.orderEmbOfFin rfl j) = x j := by
  simp [put]

lemma outside (b : Mask) (x : Word) (i : ℕ) (h : i ∉ b) :
    put b x i = false := by
  unfold put
  apply decide_eq_false
  rintro ⟨j,rfl,_⟩
  exact h (orderEmbOfFin_mem _ _ _)

lemma restrictOrdered (b : Mask) (n : ℕ) (hb : b ⊆ range n)
    (y : Word) (f : Word → ℝ) (ho : ordered n (put b y) f) :
    ordered b.card y (fun x => f (put b x)) := by
  refine ⟨ho.1,?_⟩
  intro k hk x hx
  let j : Fin b.card := ⟨k,hk⟩
  let e := b.orderEmbOfFin rfl
  have ha : agrees (e j) (put b x) (turn (put b y) (e j)) := by
    intro i hi
    by_cases h : i ∈ b
    · obtain ⟨l,rfl⟩ : ∃ l, e l = i := by
        change i ∈ Set.range (b.orderEmbOfFin rfl)
        rw [range_orderEmbOfFin]; exact h
      have hj : k ≤ l.val := (e.le_iff_le).mp hi
      have he : e l = e j ↔ l.val = k :=
        ⟨fun h => congrArg Fin.val (e.injective h),fun h => congrArg e (Fin.ext h)⟩
      change put b x (b.orderEmbOfFin rfl l) = _
      rw [get,hx l hj]
      simp only [turn,he,e,get]
    have hn : i ≠ e j := fun he => h (he.symm ▸ orderEmbOfFin_mem _ _ j)
    simp [outside b x i h,turn,hn,outside b y i h]
  have hh := ho.2 (e j) (mem_range.mp (hb (orderEmbOfFin_mem _ _ j))) (put b x) ha
  simpa only [e,get,j] using hh

def localOn (s : Mask) (f : Word → ℝ) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

lemma oneBit (s b : Mask) (f : Word → ℝ) (hf : localOn s f)
    (hc : (b ∩ s).card ≤ 1) (hp : 0 < b.card) :
    ∃ (j : Fin b.card) (a t : ℝ), ∀ x, f (put b x) = a + t * chi {j.val} x := by
  have h : ∃ j : Fin b.card, ∀ i ∈ b ∩ s, b.orderEmbOfFin rfl j = i := by
    by_cases hn : (b ∩ s).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨j,hj⟩ : ∃ j, b.orderEmbOfFin rfl j = i := by
        change i ∈ Set.range (b.orderEmbOfFin rfl)
        rw [range_orderEmbOfFin]; exact (mem_inter.mp hi).1
      exact ⟨j,fun k hk => hj.trans (card_le_one.mp hc i hi k hk)⟩
    exact ⟨⟨0,hp⟩,fun i hi => (hn ⟨i,hi⟩).elim⟩
  obtain ⟨j,hj⟩ := h
  let v := fun q : Bool => f (put b (fun _ => q))
  refine ⟨j,(v true+v false)/2,(v true-v false)/2,?_⟩
  intro x
  have he : f (put b x) = v (x j) := by
    apply hf
    intro i hi
    by_cases hb : i ∈ b
    · rw [← hj i (mem_inter.mpr ⟨hb,hi⟩),get,get]
    rw [outside _ _ _ hb,outside _ _ _ hb]
  rw [he]
  simp only [chi,prod_singleton,sign]
  cases x j <;> simp <;> ring

theorem localityBarrier (s : G → Mask) (f : G → Word → ℝ)
    (n k C : ℕ) (B : ℝ) (hb : 0 ≤ B) (hn : 0 < n)
    (hk : ∀ g, (s g).card ≤ k) (hc : Fintype.card G ≤ C*n)
    (locality : ∀ g, localOn (s g) (f g))
    (ho : ∀ y, ∃ (a : ℝ) (w : G → ℝ),
      let score := fun x => a + ∑ g, w g*f g x
      ordered n y score ∧ ∀ x, |score x| ≤ B) :
    ∃ m : ℕ, n ≤ 2*m*(2*C*k*k+1) ∧ fib m ≤ 2*(m+1:ℝ)*B := by
  obtain ⟨b,hs,hsize,hinter⟩ := sparsePositions s n k C hk hc
  have hp : 0 < b.card := Nat.pos_of_ne_zero fun hz => by
    rw [hz] at hsize; simp at hsize; omega
  choose j a t he using fun g => oneBit (s g) b (f g) (locality g) (hinter g) hp
  refine ⟨b.card,hsize,?_⟩
  let mask : Fin b.card → Mask := fun l => {l.val}
  suffices hh : fib (2*b.card - Fintype.card (Fin b.card)) ≤
      2*((Fintype.card (Fin b.card):ℝ)+1)*B by
    rw [Fintype.card_fin,show 2*b.card-b.card=b.card by omega] at hh
    exact hh
  apply parityBarrier mask _ _ hb
  intro y
  obtain ⟨q,w,hw⟩ := ho (put b y)
  let v := fun l => ∑ g ∈ univ.filter (fun g => j g = l), w g*t g
  let c := q + ∑ g, w g*a g
  have eq : (fun x => c + ∑ l, v l*chi (mask l) x) =
      fun x => q + ∑ g, w g*f g (put b x) := by
    funext x
    unfold c
    simp_rw [he,mul_add,sum_add_distrib]
    rw [add_assoc]
    congr 2
    rw [← sum_fiberwise univ j (fun g => w g * (t g * chi {(j g).val} x))]
    apply sum_congr rfl
    intro l _
    unfold v
    rw [sum_mul]
    exact sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2,mul_assoc]
  refine ⟨c,v,?_⟩
  dsimp only
  rw [eq]
  refine ⟨restrictOrdered b n hs y _ hw.1,fun x => ?_⟩
  exact (congrArg (fun z : ℝ => |z|) (congrFun eq x)).le.trans (hw.2 (put b x))
