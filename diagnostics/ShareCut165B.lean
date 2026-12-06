import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

def fails (s : V → Bool) (C : Clause V) := ∀ l ∈ C, s l.1 ≠ l.2

structure Book (V : Type) [DecidableEq V] (F : Set (Clause V)) where
  term : Nat → Clause V
  leaf : Set Nat
  pivot : Nat → V
  left : Nat → Nat
  right : Nat → Nat
  axiomAt : ∀ i ∈ leaf, term i ∈ F
  leftLt : ∀ i ∉ leaf, left i < i
  rightLt : ∀ i ∉ leaf, right i < i
  stepAt : ∀ i ∉ leaf, term i =
    (term (left i)).erase (pivot i,true) ∪ (term (right i)).erase (pivot i,false)

theorem leftFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = false) :
    fails s (B.term (B.left i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,true)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,mem⟩)

theorem rightFails (B : Book V F) {i : Nat} (h : i ∉ B.leaf)
    {s : V → Bool} (bad : fails s (B.term i)) (sel : s (B.pivot i) = true) :
    fails s (B.term (B.right i)) := by
  intro l mem
  by_cases e : l = (B.pivot i,false)
  · subst l
    simpa using sel
  · apply bad
    rw [B.stepAt i h]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,mem⟩)

end PEqualNP.Outside.L_pcx_166.CrossQuery

namespace PEqualNP.Outside.L_pcx_166.Unrolling
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_166.CrossQuery
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

inductive Query (V : Type)
  | terminal : Nat → Query V
  | branch : Nat → V → Query V → Query V → Query V

def stop : Query V → (V→Bool) → Nat
  | .terminal i,_ => i
  | .branch _ v l r,s => if s v then stop r s else stop l s

def sites : Query V → List Nat
  | .terminal _ => []
  | .branch i _ l r => i::(sites l++sites r)

inductive Expansion (B : Book V F) : Nat→Query V→Prop
  | leaf {i} : i∈B.leaf → Expansion B i (.terminal i)
  | join {i l r} : i∉B.leaf → Expansion B (B.left i) l → Expansion B (B.right i) r →
      Expansion B i (.branch i (B.pivot i) l r)

theorem expand (B : Book V F) (i : Nat) : ∃T, Expansion B i T := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases leaf : i∈B.leaf
    · exact ⟨_,.leaf leaf⟩
    obtain ⟨l,hl⟩ := ih _ (B.leftLt i leaf)
    obtain ⟨r,hr⟩ := ih _ (B.rightLt i leaf)
    exact ⟨_,.join leaf hl hr⟩

theorem answers {B : Book V F} {i : Nat} {T : Query V} (ex : Expansion B i T) (s : V→Bool)
    (wrong : fails s (B.term i)) : B.term (stop T s)∈F ∧ fails s (B.term (stop T s)) := by
  induction ex with
  | leaf m => exact ⟨B.axiomAt _ m,wrong⟩
  | @join j l r jt hl hr il ir =>
    cases eq : s (B.pivot j) with
    | false => simpa [stop,eq] using il (leftFails B jt wrong eq)
    | true => simpa [stop,eq] using ir (rightFails B jt wrong eq)

def compatible (a : V→Option Bool) (s : V→Bool) : Prop :=
  ∀ z b, a z=some b → s z=b

theorem lower (price : (V→Option Bool)→Nat) (B : Book V F)
    (base : ∀ a c, c∈F → (∀s,compatible a s → fails s c) → price a=0)
    (split : ∀ a v, a v=none →
      price a≤1+price (Function.update a v (some false))+price (Function.update a v (some true)))
    (T : Query V) (a : V→Option Bool)
    (spec : ∀s, compatible a s → B.term (stop T s)∈F ∧ fails s (B.term (stop T s))) :
    price a≤(sites T).length := by
  classical
  induction T generalizing a with
  | terminal j =>
    let s : V→Bool := fun z=>(a z).getD false
    have ok : compatible a s := by intro z b h; simp [s,h]
    have raw := (spec s ok).1
    have zero := base a (B.term j) raw (fun t ht=>(spec t ht).2)
    simp [sites,zero]
  | branch j v L R il ir =>
    cases av : a v with
    | some b =>
      cases b with
      | false =>
        have bound := il a (by
          intro s hs
          have e := hs v false av
          simpa [stop,e] using spec s hs)
        simp only [sites,List.length_cons,List.length_append]
        omega
      | true =>
        have bound := ir a (by
          intro s hs
          have e := hs v true av
          simpa [stop,e] using spec s hs)
        simp only [sites,List.length_cons,List.length_append]
        omega
    | none =>
      have transfer (b : Bool) (s : V→Bool) (hs : compatible (Function.update a v (some b)) s) :
          compatible a s ∧ s v=b := by
        constructor
        · intro z c hz
          by_cases e : z=v
          · subst z
            simp [av] at hz
          · apply hs z c
            simpa [Function.update_of_ne e] using hz
        · apply hs v b
          simp
      have lb := il (Function.update a v (some false)) (by
        intro s hs
        obtain ⟨old,bit⟩ := transfer false s hs
        simpa [stop,bit] using spec s old)
      have rb := ir (Function.update a v (some true)) (by
        intro s hs
        obtain ⟨old,bit⟩ := transfer true s hs
        simpa [stop,bit] using spec s old)
      have initial := split a v av
      simp only [sites,List.length_cons,List.length_append]
      omega

theorem physical {B : Book V F} {root : Nat} (empty : B.term root=∅)
    (price : (V→Option Bool)→Nat)
    (base : ∀ a c, c∈F → (∀s,compatible a s → fails s c) → price a=0)
    (split : ∀ a v, a v=none → price a≤1+price (Function.update a v (some false))+
      price (Function.update a v (some true))) :
    ∃T, Expansion B root T ∧ price (fun _=>none)≤(sites T).length := by
  obtain ⟨T,ex⟩ := expand B root
  refine ⟨T,ex,lower price B base split T _ ?_⟩
  intro s _
  exact answers ex s (by simp [fails,empty])

end PEqualNP.Outside.L_pcx_166.Unrolling

namespace PEqualNP.Outside.Share165
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_166.CrossQuery
open PEqualNP.Outside.L_pcx_166.Unrolling
variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

/-- Promote selected physical clauses to leaves, keeping all other physical data. -/
def prune (B : Book V F) (H : Set (Clause V)) : Book V (F∪H) where
  term := B.term
  leaf := {i | i ∈ B.leaf ∨ B.term i ∈ H}
  pivot := B.pivot
  left := B.left
  right := B.right
  axiomAt := by
    rintro i (h|h)
    · exact Or.inl (B.axiomAt i h)
    · exact Or.inr h
  leftLt := fun i h=>B.leftLt i (fun a=>h (Or.inl a))
  rightLt := fun i h=>B.rightLt i (fun a=>h (Or.inl a))
  stepAt := fun i h=>B.stepAt i (fun a=>h (Or.inl a))

noncomputable def weight (B : Book V F) (j : Nat) : Nat := by
  classical
  exact if h : j∈ B.leaf then 0 else
    1+weight B (B.left j)+weight B (B.right j)
termination_by j
decreasing_by
  · exact B.leftLt _ h
  · exact B.rightLt _ h

theorem weight_size {B : Book V F} {i t} (ex : Expansion B i t) :
    weight B i=(sites t).length := by
  induction ex with
  | leaf m => rw [weight, dif_pos m];rfl
  | @join j l r jt hl hr il ir =>
    rw [weight,dif_neg jt,il,ir]
    simp only [sites,List.length_cons,List.length_append];omega

theorem priceCut (B : Book V F) (K : Clause V) (root : Nat) (endcl : B.term root=∅)
    (a : V → Option Bool) (price : (V → Option Bool) → Nat)
    (base : ∀ p c, c ∈ F ∪ ({K} : Set (Clause V)) →
      (∀x,compatible p x → fails x c) → price p=0)
    (split : ∀ p i,p i=none → price p≤1+price (Function.update p i (some false))+
      price (Function.update p i (some true))) :
    price a ≤ weight (prune B {c | K⊆c}) root := by
  let D := prune B {c | K⊆c}
  obtain ⟨t,ex⟩ := expand D root
  rw [weight_size ex]
  refine lower price D ?_ split t a ?_
  · intro p c hc allFalse
    rcases hc with hf|hk
    · exact base p c (Or.inl hf) allFalse
    · apply base p K (Or.inr rfl)
      exact fun x hx l hl=>allFalse x hx l (hk hl)
  · intro x _
    exact answers ex x (by change fails x (B.term root);simp [endcl,fails])

noncomputable def active (B : Book V F) (r : Nat) : Finset Nat := by
  classical
  exact (Finset.range (r+1)).filter (fun j=>j∉B.leaf)
def parent (B : Book V F) (e : Nat × Bool) : Nat :=
  if e.2 then B.right e.1 else B.left e.1
noncomputable def liveReads (B : Book V F) (r : Nat) : Finset (Nat × Bool) := by
  classical
  exact ((active B r).product Finset.univ).filter (fun e => parent B e∉B.leaf)
theorem treeCost (B : Book V F) (r : Nat)
    (unique : ∀ a∈liveReads B r, ∀ b∈liveReads B r,parent B a=parent B b → a=b) :
    weight B r ≤ (active B r).card := by
  classical
  let G := active B r
  let J := G.product (Finset.univ : Finset Bool)
  let w := weight B
  have lz (j) (h : j∈B.leaf) : w j=0 := by rw [show w j=weight B j from rfl,weight,dif_pos h]
  have wz (j) (h : j∉B.leaf) : w j=1+w (B.left j)+w (B.right j) := by
    change weight B j=1+_+_
    rw [weight,dif_neg h]
  have step : (∑j∈Finset.range (r+1),w j) = ∑j∈G,w j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj h
    by_contra n
    have nj : j∉B.leaf := fun e => n (lz j e)
    exact h (Finset.mem_filter.mpr ⟨hj,nj⟩)
  have bygate : (∑j∈G,w j)=G.card+∑e∈J,w (parent B e) := by
    have h : (∑j∈G,w j)=∑j∈G,(1+(w (B.left j)+w (B.right j))) :=
      Finset.sum_congr rfl (fun j hj=>by rw [wz j (Finset.mem_filter.mp hj).2];omega)
    rw [h,Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul,Nat.mul_one]
    congr 1
    change _ = ∑ e∈G ×ˢ (Finset.univ : Finset Bool),w (parent B e)
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    have both : (Finset.univ : Finset Bool)={false,true} := by decide
    simp [parent,both,Nat.add_comm]
  have live : (∑e∈J,w (parent B e))=∑e∈liveReads B r,w (parent B e) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e hj notin
    apply lz
    by_contra miss
    exact notin (Finset.mem_filter.mpr ⟨hj,miss⟩)
  have incl : (liveReads B r).image (parent B) ⊆ Finset.range r := by
    intro p hp
    obtain ⟨⟨i,b⟩,hm,rfl⟩ := Finset.mem_image.mp hp
    have gi := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
    obtain ⟨ir,notleaf⟩ := Finset.mem_filter.mp gi
    have le := Finset.mem_range.mp ir
    apply Finset.mem_range.mpr
    cases b with
    | false => exact (B.leftLt i notleaf).trans_le (by omega)
    | true => exact (B.rightLt i notleaf).trans_le (by omega)
  have bounded : (∑ e∈liveReads B r,w (parent B e)) ≤ ∑ i∈Finset.range r,w i := by
    rw [←Finset.sum_image (f:=w) unique]
    exact Finset.sum_le_sum_of_subset_of_nonneg incl (by simp)
  rw [Finset.sum_range_succ,bygate,live] at step
  change weight B r ≤ G.card
  change w r ≤ G.card
  omega
theorem physicalPressure (B : Book V F) (K : Clause V) (r : Nat) (finish : B.term r=∅)
    (a : V → Option Bool) (val : (V → Option Bool) → Nat)
    (base : ∀ p c, c ∈ F ∪ ({K} : Set (Clause V)) →
      (∀x,compatible p x → fails x c) → val p=0)
    (split : ∀ p i,p i=none → val p≤1+val (Function.update p i (some false))+
      val (Function.update p i (some true)))
    (high : (active (prune B {c | K⊆c}) r).card < val a) :
    let D := prune B {c | K⊆c}
    ∃ u∈liveReads D r, ∃ v∈liveReads D r, parent D u=parent D v ∧ u≠v := by
  classical
  let D := prune B {c | K⊆c}
  by_contra missing
  have inj : ∀ u∈liveReads D r,∀ v∈liveReads D r,parent D u=parent D v → u=v := by
    intro u hu v hv eq
    by_contra ne
    exact missing ⟨u,hu,v,hv,eq,ne⟩
  exact (Nat.not_le_of_lt high) ((priceCut B K r finish a val base split).trans (treeCost D r inj))
end PEqualNP.Outside.Share165
