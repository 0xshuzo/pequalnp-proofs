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

theorem pin_fixed (f : X → Bool) (u : V) (x : X) (a : Bool)
    (h : Function.update x u a = x) : f x = pin f u a x := congrArg f h.symm

theorem pricedPair (f base : X → Bool) (p u : V) (k : Nat)
    (same : ∀ z, pin (pin f p z) u false = base)
    (one : flip f p) (two : ∀ z, flip (pin f p z) u)
    (nz : vary base) (lo : ¬HasCircuitSize 40 base k) : ¬HasCircuitSize 40 f (k+3) := by
  have live (z : Bool) : vary (pin f p z) := by
    obtain ⟨x,y,h⟩ := nz
    refine ⟨Function.update x u false, Function.update y u false,?_⟩
    change pin (pin f p z) u false x ≠ pin (pin f p z) u false y
    rwa [same]
  intro claim
  obtain ⟨z,c,price,C,legal,size,sem⟩ := Base.PermInputs.gate_elim_at 39 f p (k+3) one live claim
  have head : HasCircuitSize 40 (pin f p z) (k+1) := ⟨C,legal,size.trans (by omega),sem⟩
  have nz' : vary (pin (pin f p z) u false) := (same z).symm ▸ nz
  have fin := Base.Forest.one_gate_at 39 (pin f p z) u false k (two z) nz' head
  exact lo ((same z) ▸ fin)

set_option maxHeartbeats 1000000 in
theorem earBudget (sym : ∀ a b, E a b = E b a) (irr : ∀ a, E a a=false)
    (s : Finset V) (p u q a b : V) (pn : p∉s) (un : u∉s) (ne : p≠u)
    (away : ∀ v∈s,E p v=false) (pu : E p u=true)
    (qin : q∈s) (uq : E u q=true) (ain : a∈s) (bin : b∈s) (ab : E a b=true)
    (k : Nat) (core : ¬HasCircuitSize 40 (hit E s) k) :
    ¬HasCircuitSize 40 (hit E (insert u (insert p s))) (k+3) := by
  let S := insert u (insert p s)
  let target := hit E S
  have pinEq (z : Bool) : pin (pin target p z) u false = hit E s := by
    funext x
    exact earRestriction E sym irr s p u pn un ne away z x
  have inc (v : V) (h : v∈s) : v∈S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have pinS : p∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have uinS : u∈S := Finset.mem_insert_self _ _
  have priceP : flip target p := by
    let xx : X := fun i => decide (i=u)
    refine ⟨xx,?_⟩
    have before : target xx = false := onAtMost E irr S u xx (by simp [xx])
    have uhit : xx u=true := by simp [xx]
    have pmiss : xx p=false := by simp [xx,ne]
    have after : target (Function.update xx p (!(xx p)))=true := by
      apply onPair E pinS uinS pu <;> simp [pmiss,Function.update_of_ne (Ne.symm ne),uhit]
    simp [before,after]
  have variesCore : vary (hit E s) := by
    refine ⟨fun _=>false,fun _=>true,?_⟩
    have off := onAtMost E irr s p (fun _=>false) (by simp)
    have on := onPair E ain bin ab (x:=fun _=>true) rfl rfl
    rw [off,on]; decide
  have priceU (z : Bool) : flip (pin target p z) u := by
    let xx : X := fun i => decide (i=q)
    have qu : q≠u := fun e => un (e ▸ qin)
    have qp : q≠p := fun e => pn (e ▸ qin)
    have atU : xx u=false := by simp [xx,Ne.symm qu]
    have init : Function.update xx u false = xx := by
      funext v
      by_cases eq : v=u
      · subst v; simp [atU]
      · simp [Function.update_of_ne eq]
    have orig : (pin target p z) xx = false := by
      calc
        (pin target p z) xx = pin (pin target p z) u false xx := pin_fixed (pin target p z) u xx false init
        _ = hit E s xx := congrFun (pinEq z) _
        _ = false := onAtMost E irr s q xx (by simp [xx])
    refine ⟨xx,?_⟩
    have pos : (pin target p z) (Function.update xx u (!(xx u)))=true := by
      change hit E S (Function.update (Function.update xx u (!(xx u))) p z) = true
      apply onPair E (s:=S) (a:=u) (b:=q) uinS (inc q qin) uq
      · simp [atU,Function.update_of_ne (Ne.symm ne)]
      · simp [xx,Function.update_of_ne qp,Function.update_of_ne qu]
    rw [pos,orig]; decide
  exact pricedPair target (hit E s) p u k pinEq priceP priceU variesCore core
end PEqualNP.Outside.L_meta_9838.MaskEar
