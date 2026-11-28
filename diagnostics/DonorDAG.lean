import PEqualNP.Defs
namespace PEqualNP.Outside.Bank9743
def a (r : Nat) := r % 2048
def b (r : Nat) := (r / 2048) % 2048
def out (r : Nat) := r / 4194304
def prices (word i : Nat) := (word >>> (8*i)) % 256
def obeys (p : Nat → Nat) (r : Nat) := p (out r) ≤ p (a r) + p (b r) + 1
inductive Expr (valid : Nat → Prop) (free : Nat → Prop) : Nat → Type
 | raw {i} : free i → Expr valid free i
 | node {r} : valid r → Expr valid free (a r) → Expr valid free (b r) → Expr valid free (out r)
def count {v f i} : Expr v f i → Nat
 | .raw _ => 0
 | .node _ x y => count x + count y + 1
theorem price {v f p} (zero : ∀ i,f i → p i=0) (ok : ∀ r,v r → obeys p r)
   {i} (t : Expr v f i) : p i ≤ count t := by
 induction t with
 | raw e => simpa only [count,zero _ e] using Nat.le_refl 0
 | node mem u v hu hv =>
   have step := ok _ mem
   unfold obeys at step
   simp only [count]
   omega
end PEqualNP.Outside.Bank9743
namespace PEqualNP.Outside.Bank9743
open Finset
def internals {v f i} (color : Nat → Nat) : Expr v f i → Finset Nat
 | .raw _ => ∅
 | @Expr.node _ _ r _ x y => insert (color (out r)) (internals color x ∪ internals color y)

structure Safe (live : Nat → Prop) (mask color : Nat → Nat) (r : Nat) : Prop where
  left : live (a r)
  right : live (b r)
  upL : mask (a r) &&& mask (out r) = mask (a r)
  upR : mask (b r) &&& mask (out r) = mask (b r)
  apart : mask (a r) &&& mask (b r) = 0
  marked : (mask (out r)).testBit (color (out r)) = true
  freshL : (mask (a r)).testBit (color (out r)) = false
  freshR : (mask (b r)).testBit (color (out r)) = false

theorem bitSub {x y c : Nat} (h : x &&& y = x) (one : x.testBit c=true) :
    y.testBit c=true := by
  have z := congrArg (fun t : Nat => t.testBit c) h
  simpa [Nat.testBit_and,one] using z
theorem bitApart {x y c : Nat} (h : x &&& y = 0) (l : x.testBit c=true) (r : y.testBit c=true) :
    False := by
  have z := congrArg (fun t : Nat => t.testBit c) h
  simp [Nat.testBit_and,l,r] at z

theorem treeSpan {v f live mask color} (s : ∀ r,v r → live (out r) → Safe live mask color r)
    {i} (t : Expr v f i) (active : live i) :
    (∀ j∈internals color t,(mask i).testBit j=true) ∧ (internals color t).card=count t := by
  induction t with
  | raw e => simp [internals,count]
  | @node r ok u v ih iv =>
    have law := s r ok active
    obtain ⟨lu,cu⟩ := ih law.left
    obtain ⟨lv,cv⟩ := iv law.right
    have dis : Disjoint (internals color u) (internals color v) :=
      disjoint_left.mpr (fun _ hu hv => bitApart law.apart (lu _ hu) (lv _ hv))
    have nf : color (out r) ∉ internals color u ∪ internals color v := by
      intro member
      rcases mem_union.mp member with h|h
      · exact Bool.noConfusion ((lu _ h).symm.trans law.freshL)
      · exact Bool.noConfusion ((lv _ h).symm.trans law.freshR)
    constructor
    · intro j hj
      rcases mem_insert.mp hj with eq|hl
      · exact eq.symm ▸ law.marked
      · rcases mem_union.mp hl with l|r
        · exact bitSub law.upL (lu _ l)
        · exact bitSub law.upR (lv _ r)
    · simp only [internals,count,card_insert_of_notMem nf,card_union_of_disjoint dis,cu,cv]

inductive Build (v f : Nat → Prop) : List Nat → Prop
 | start : Build v f []
 | add {bank r} (prev : Build v f bank) (ok : v r) (l : f (a r) ∨ a r∈bank)
      (q : f (b r) ∨ b r∈bank) : Build v f (out r::bank)

theorem unfolds {v f bank} (prog : Build v f bank) (color : Nat → Nat) :
    ∀ i, f i ∨ i∈bank → ∃ t : Expr v f i, internals color t ⊆ bank.toFinset.image color := by
  induction prog with
  | start =>
    intro i avail
    have z : f i := by simpa using avail
    exact ⟨.raw z,empty_subset _⟩
  | @add bank r old ok l q ih =>
    intro i avail
    have grow : bank.toFinset.image color ⊆ (out r::bank).toFinset.image color := by
      simp only [List.toFinset_cons,image_insert]
      exact subset_insert _ _
    rcases avail with free|mem
    · exact ⟨.raw free,empty_subset _⟩
    · rcases List.mem_cons.mp mem with eq|earlier
      · subst i
        obtain ⟨x,hx⟩ := ih _ l
        obtain ⟨y,hy⟩ := ih _ q
        refine ⟨.node ok x y,?_⟩
        intro j hj
        rcases mem_insert.mp hj with atTop|atParent
        · simp only [List.toFinset_cons,image_insert]
          exact mem_insert.mpr (Or.inl atTop)
        · exact (mem_union.mp atParent).elim (fun u => grow (hx u)) (fun w => grow (hy w))
      · obtain ⟨t,sub⟩ := ih _ (Or.inr earlier)
        exact ⟨t,sub.trans grow⟩

theorem physicalFloor {v f live mask color p bank k} (s : ∀ r,v r → live (out r) → Safe live mask color r)
    (zero : ∀ i,f i → p i=0) (ok : ∀ r,v r → obeys p r)
    (prog : Build v f bank) (mem : k∈bank) (hk : live k) : p k ≤ bank.length := by
  obtain ⟨t,sub⟩ := unfolds prog color k (Or.inr mem)
  have h := (treeSpan s t hk).2
  have bill := price zero ok t
  have small := (card_le_card sub).trans card_image_le
  have len := bank.toFinset_card_le
  omega
end PEqualNP.Outside.Bank9743
