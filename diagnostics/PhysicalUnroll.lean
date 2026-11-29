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
