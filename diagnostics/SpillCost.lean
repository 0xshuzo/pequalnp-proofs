import PEqualNP.Outside.L_meta_5670

namespace PEqualNP.Outside.L_meta_9838.MaskEar
abbrev V := Fin 40
abbrev X := V → Bool
variable (E : V → V → Bool)
def edgeOn (s : Finset V) (x : X) :=
  ∃ a ∈ s, ∃ b ∈ s, E a b = true ∧ x a=true ∧ x b=true
instance instEdgeOnDec (s : Finset V) (x : X) : Decidable (edgeOn E s x) := by
  unfold edgeOn; infer_instance
def hit (s : Finset V) (x : X) : Bool := decide (edgeOn E s x)
def talks (s : Finset V) (p : V) (x : X) : Bool := decide (∃ b∈s,E p b=true ∧ x b=true)
variable (sym : ∀ a b, E a b = E b a) (irr : ∀ a, E a a=false)
include sym irr in
theorem grow (s : Finset V) (p : V) (x : X) :
    hit E (insert p s) x = (hit E s x || (x p && talks E s p x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,edgeOn,talks,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨a,ha,b,hb,e,xa,xb⟩
    rcases Finset.mem_insert.mp ha with ap|oldA <;> rcases Finset.mem_insert.mp hb with bp|oldB
    · subst a; subst b; simp [irr] at e
    · subst a; exact Or.inr ⟨xa,b,oldB,e,xb⟩
    · subst b; exact Or.inr ⟨xb,a,oldA,(sym p a).trans e,xa⟩
    · exact Or.inl ⟨a,oldA,b,oldB,e,xa,xb⟩
  · rintro (⟨a,ha,b,hb,e,xa,xb⟩|⟨xp,b,hb,e,xb⟩)
    · exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,e,xa,xb⟩
    · exact ⟨p,Finset.mem_insert_self _ _,b,Finset.mem_insert_of_mem hb,e,xp,xb⟩

theorem hit_congr {s : Finset V} {x y : X} (eq : ∀ v∈s, x v=y v) : hit E s x = hit E s y := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,edgeOn,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,b,hb,e,xa,xb⟩
    exact ⟨a,ha,b,hb,e,(eq a ha).symm.trans xa,(eq b hb).symm.trans xb⟩
  · rintro ⟨a,ha,b,hb,e,ya,yb⟩
    exact ⟨a,ha,b,hb,e,(eq a ha).trans ya,(eq b hb).trans yb⟩

include sym irr in
theorem isolated (s : Finset V) (p : V) (away : ∀ b∈s,E p b=false) (x : X) :
    hit E (insert p s) x = hit E s x := by
  have silent : talks E s p x = false := by
    apply decide_eq_false
    rintro ⟨b,hb,e,_⟩
    rw [away b hb] at e
    contradiction
  simp [grow E sym irr s p x,silent]

include sym irr in
theorem earRestriction (s : Finset V) (p u : V) (pn : p∉s) (un : u∉s) (ne : p≠u)
    (away : ∀ b∈s,E p b=false) (b : Bool) (x : X) :
    hit E (insert u (insert p s)) (Function.update (Function.update x u false) p b) = hit E s x := by
  let z := Function.update (Function.update x u false) p b
  have uz : z u = false := by simp [z,Function.update_of_ne (Ne.symm ne)]
  change hit E (insert u (insert p s)) z = _
  rw [grow E sym irr,uz]
  simp only [Bool.false_and,Bool.or_false]
  rw [isolated E sym irr s p away]
  apply hit_congr
  intro v hv
  have vp : v≠p := fun e => pn (e ▸ hv)
  have vu : v≠u := fun e => un (e ▸ hv)
  simp [z,Function.update_of_ne vp,Function.update_of_ne vu]

end PEqualNP.Outside.L_meta_9838.MaskEar
namespace PEqualNP.Outside.L_meta_9838.MaskEar
open PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_5670
def pin (f : X → Bool) (p : V) (b : Bool) : X → Bool := fun x => f (Function.update x p b)
def vary (f : X → Bool) := ∃ x y, f x ≠ f y
def flip (f : X → Bool) (p : V) := ∃ x, f (Function.update x p (!(x p))) ≠ f x
variable (E : V → V → Bool)
theorem onPair {s : Finset V} {a b : V} (ha : a∈s) (hb : b∈s) (e : E a b=true)
    {x : X} (xa : x a=true) (xb : x b=true) : hit E s x=true :=
  decide_eq_true ⟨a,ha,b,hb,e,xa,xb⟩
theorem onAtMost (irr : ∀ v,E v v=false) (s : Finset V) (q : V) (x : X)
    (small : ∀ v, x v=true → v=q) : hit E s x=false := by
  apply decide_eq_false
  rintro ⟨a,_,b,_,inc,xa,xb⟩
  rw [small a xa,small b xb,irr] at inc
  contradiction

def fan (t : Finset V) (x : X) : Bool := decide (∃ i∈t,x i=true)
def mixed (s t : Finset V) (x : X) := hit E s x || fan t x

theorem singleSpill {s t : Finset V} {u : V} (outside : u∉s) (un : u∉t) :
    pin (mixed E s (insert u t)) u false = mixed E s t := by
  funext x
  change (hit E s (Function.update x u false) || fan (insert u t) (Function.update x u false)) = _
  have same : hit E s (Function.update x u false) = hit E s x := by
    apply hit_congr E
    intro v hv
    exact Function.update_of_ne (fun e => outside (e ▸ hv)) false x
  rw [same]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [fan,decide_eq_true_eq,Finset.mem_insert]
  constructor
  · rintro ⟨v,h,xv⟩
    rcases h with rfl|h
    · simp at xv
    · exact ⟨v,h,by simpa only [Function.update_of_ne (fun eq => un (eq ▸ h))] using xv⟩
  · rintro ⟨v,h,xv⟩
    exact ⟨v,Or.inr h,by simpa only [Function.update_of_ne (fun eq => un (eq ▸ h))] using xv⟩

theorem mixVary (irr : ∀ a,E a a=false) {s : Finset V} (t : Finset V) {a b : V}
    (ha : a∈s) (hb : b∈s) (e : E a b=true) : vary (mixed E s t) := by
  have low := onAtMost E irr s a (fun _=>false) (by simp)
  have high := onPair E ha hb e (x:=fun _=>true) rfl rfl
  refine ⟨fun _=>false,fun _=>true,?_⟩
  simp [mixed,low,high,fan]

theorem spillCost (irr : ∀ a,E a a=false) {s : Finset V} (t : Finset V) (dis : Disjoint t s)
    {a b : V} (ha : a∈s) (hb : b∈s) (e : E a b=true)
    {k : Nat} (low : ¬HasCircuitSize 40 (hit E s) k) :
    ¬HasCircuitSize 40 (mixed E s t) (k+t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    have eq : mixed E s ∅ = hit E s := by funext x; simp [mixed,fan]
    simpa [eq] using low
  | @insert u t un ih =>
    have ut : u∈insert u t := Finset.mem_insert_self _ _
    have us : u∉s := fun h => Finset.disjoint_left.mp dis ut h
    have small : Disjoint t s := Finset.disjoint_left.mpr
      (fun v hv hs => Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem hv) hs)
    have eq := singleSpill E us un
    have dep : flip (mixed E s (insert u t)) u := by
      let z : X := fun _=>false
      have lowZ := onAtMost E irr s a z (by simp [z])
      have hi : fan (insert u t) (Function.update z u (!(z u)))=true := by
        apply decide_eq_true
        exact ⟨u,ut,by simp [z]⟩
      refine ⟨z,?_⟩
      simp [mixed,hi,lowZ,fan,z]
    have live : vary (pin (mixed E s (insert u t)) u false) :=
      eq.symm ▸ mixVary E irr t ha hb e
    intro h
    have cap : HasCircuitSize 40 (mixed E s (insert u t)) ((k+t.card)+1) := by
      simpa only [Finset.card_insert_of_notMem un,Nat.add_assoc] using h
    have next := Base.Forest.one_gate_at 39 _ u false (k+t.card) dep live cap
    exact ih small (eq ▸ next)

end PEqualNP.Outside.L_meta_9838.MaskEar
