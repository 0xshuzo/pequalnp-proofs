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
theorem pinOff (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false) (s : Finset V) (p : V)
    (fresh : p ∉ s) : pin (hit E (insert p s)) p false = hit E s := by
  funext x
  change hit E (insert p s) (Function.update x p false) = hit E s x
  rw [grow E sym irr]
  simp only [Function.update_self,Bool.false_and,Bool.or_false]
  apply hit_congr E
  intro v hv
  exact Function.update_of_ne (fun e => fresh (e ▸ hv)) false x

theorem activeEdge (irr : ∀ a,E a a=false) (s : Finset V) (p q : V)
    (ps : p∈s) (qs : q∈s) (off : p≠q) (edge : E p q=true) : flip (hit E s) p := by
  let x : X := fun i => decide (i=q)
  have low := onAtMost E irr s q x (by simp [x])
  have pq : x p=false := by simp [x,off]
  have hi : hit E s (Function.update x p (!(x p)))=true := by
    apply onPair E ps qs edge
    · simp [pq]
    · simp [x,Function.update_of_ne (Ne.symm off)]
  exact ⟨x,by simp [hi,low]⟩

theorem activeGraph (irr : ∀ a,E a a=false) {s : Finset V} {a b : V}
    (ain : a∈s) (bin : b∈s) (edge : E a b=true) : vary (hit E s) := by
  have off := onAtMost E irr s a (fun _=>false) (by simp)
  have on := onPair E ain bin edge (x:=fun _=>true) rfl rfl
  exact ⟨_,_,by rw [off,on]; decide⟩

theorem soloBudget (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    (s : Finset V) (p q a b : V) (pn : p∉s) (qin : q∈s) (pq : E p q=true)
    (ain : a∈s) (bin : b∈s) (ab : E a b=true)
    (k : Nat) (base : ¬HasCircuitSize 40 (hit E s) k) :
    ¬HasCircuitSize 40 (hit E (insert p s)) (k+1) := by
  have fresh : p≠q := fun e => pn (e ▸ qin)
  have dep := activeEdge E irr (insert p s) p q (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem qin) fresh pq
  have eq := pinOff E sym irr s p pn
  have live : vary (pin (hit E (insert p s)) p false) := eq.symm ▸ activeGraph E irr ain bin ab
  intro circuit
  have next := Base.Forest.one_gate_at 39 (hit E (insert p s)) p false k dep live circuit
  exact base (eq ▸ next)

structure Step where
  p : V
  u : Option V
  q : V
  a : V
  b : V

def Step.next (t : Step) (s : Finset V) : Finset V :=
  match t.u with | none => insert t.p s | some u => insert u (insert t.p s)
def Step.cost (t : Step) : Nat := if t.u.isSome then 3 else 1
def Step.good (t : Step) (s : Finset V) : Prop :=
  t.p∉s ∧ t.q∈s ∧ t.a∈s ∧ t.b∈s ∧ E t.a t.b=true ∧
  match t.u with
  | none => E t.p t.q=true
  | some u => u∉s ∧ t.p≠u ∧ (∀ v∈s,E t.p v=false) ∧ E t.p u=true ∧ E u t.q=true
instance (t : Step) (s : Finset V) : Decidable (t.good E s) := by
  unfold Step.good
  cases t.u <;> infer_instance

theorem checkedStep (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false)
    (t : Step) (s : Finset V) (h : t.good E s) (k : Nat)
    (base : ¬HasCircuitSize 40 (hit E s) k) : ¬HasCircuitSize 40 (hit E (t.next s)) (k+t.cost) := by
  obtain ⟨pn,qn,an,bn,ab,rest⟩ := h
  cases hu : t.u with
  | none =>
    simp only [hu] at rest
    simpa [Step.next,Step.cost,hu] using
      soloBudget E sym irr s t.p t.q t.a t.b pn qn rest an bn ab k base
  | some u =>
    simp only [hu] at rest
    obtain ⟨un,ne,away,pu,uq⟩ := rest
    simpa [Step.next,Step.cost,hu] using
      earBudget E sym irr s t.p u t.q t.a t.b pn un ne away pu qn uq an bn ab k base


def applySteps (E : V → V → Bool) (s : Finset V) (k : Nat) : List Step → Option (Finset V × Nat)
  | [] => some (s,k)
  | t::ts => if t.good E s then applySteps E (t.next s) (k+t.cost) ts else none
theorem traceSound (sym : ∀ a b,E a b=E b a) (irr : ∀ a,E a a=false) (ts : List Step)
    (s out : Finset V) (k n : Nat) (trace : applySteps E s k ts = some (out,n))
    (base : ¬HasCircuitSize 40 (hit E s) k) : ¬HasCircuitSize 40 (hit E out) n := by
  induction ts generalizing s k with
  | nil =>
    simp only [applySteps,Option.some.injEq,Prod.mk.injEq] at trace
    obtain ⟨rfl,rfl⟩ := trace
    exact base
  | cons t ts ih =>
    simp only [applySteps] at trace
    split at trace
    next ok => exact ih _ _ trace (checkedStep E sym irr t s ok k base)
    next => contradiction
abbrev Small := Fin 12
def donorEdges : List (Small × Small) := [(0,6),(0,10),(0,11),(1,5),(1,9),(1,10),(2,8),(2,9),(2,11),(3,7),(3,8),(3,10),(4,6),(4,7),(4,9)]
def donorRel (i j : Small) := decide ((i,j)∈donorEdges ∨ (j,i)∈donorEdges)
def donorValue (x : Small → Bool) := donorEdges.any (fun e => x e.1 && x e.2)

def image (e : Small → V) : Finset V := Finset.univ.image e
theorem transfer (e : Small → V) (inj : Function.Injective e)
    (shape : ∀ i j, E (e i) (e j) = donorRel i j)
    (core : ¬HasCircuitSize 12 donorValue 18) : ¬HasCircuitSize 40 (hit E (image e)) 18 := by
  classical
  let proj : V → Small := Function.invFun e
  have round (i : Small) : proj (e i) = i := Function.leftInverse_invFun inj i
  have equality (x : Small → Bool) : hit E (image e) (x ∘ proj) = donorValue x := by
    apply Bool.eq_iff_iff.mpr
    simp only [hit,edgeOn,decide_eq_true_eq,donorValue,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨a,ha,b,hb,edge,xa,xb⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      rw [shape] at edge
      change x (proj (e i)) = true at xa
      change x (proj (e j)) = true at xb
      rw [round] at xa xb
      rcases of_decide_eq_true edge with h|h
      · exact ⟨(i,j),h,xa,xb⟩
      · exact ⟨(j,i),h,xb,xa⟩
    · rintro ⟨⟨i,j⟩,edge,xi,xj⟩
      have hi : e i ∈ image e := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have hj : e j ∈ image e := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      refine ⟨e i,hi,e j,hj,?_,?_,?_⟩
      · rw [shape]
        exact decide_eq_true (Or.inl edge)
      · simpa only [Function.comp_apply,round] using xi
      · simpa only [Function.comp_apply,round] using xj
  intro h
  have next := Base.PermInputs.relabel_size proj (hit E (image e)) 18 h
  exact core ((funext equality) ▸ next)
def neighborBits : V → Nat := ![137607774208,275215548416,550433193984,1355808768,2709520384,5421137920,10842275840,21684551680,43369103360,86738206720,173476413440,346952826880,693905653760,288300728320,576599359488,53690236928,107378376704,214758850560,429517701120,859035402240,40969,163878,327756,655512,262448,524897,1218,2437,4874,9748,19496,38992,77984,155968,311936,623872,199168,398337,796674,544772]
def graph (a b : V) := (neighborBits a).testBit b.val
theorem graphSym : ∀ a b,graph a b = graph b a := by decide +kernel
theorem graphIrr : ∀ a,graph a a=false := by decide +kernel
def vertices (m : Nat) : Finset V := Finset.univ.filter (fun i => m.testBit i.val)
def e0 : Small → V := ![4,11,13,15,19,36,23,35,20,38,31,29]
def steps0 : List Step := [⟨22,some 16,35,4,23⟩,⟨14,some 39,19,4,23⟩,⟨5,some 21,15,4,23⟩,⟨28,some 3,20,4,23⟩,⟨37,some 18,22,3,20⟩,⟨26,some 6,22,3,20⟩,⟨2,none,21,3,20⟩,⟨7,none,23,2,21⟩,⟨8,none,28,2,21⟩,⟨9,none,28,2,21⟩,⟨10,none,26,2,21⟩,⟨12,none,28,2,21⟩,⟨17,none,21,2,21⟩,⟨24,none,4,2,21⟩,⟨25,none,5,2,21⟩,⟨27,none,2,2,21⟩,⟨30,none,3,2,21⟩,⟨32,none,5,2,21⟩,⟨33,none,6,2,21⟩,⟨34,none,7,2,21⟩]
set_option maxRecDepth 65536 in
private theorem info0 :
    (∀ i j, e0 i = e0 j → i=j) ∧ (∀ i j,graph (e0 i) (e0 j) = donorRel i j) ∧
    applySteps graph (image e0) 18 steps0 = some (vertices 1099511627772,50) := by decide +kernel
theorem leaf0 (h : ¬HasCircuitSize 12 donorValue 18) : ¬HasCircuitSize 40 (hit graph (vertices 1099511627772)) 50 :=
  traceSound graph graphSym graphIrr steps0 _ _ _ _ info0.2.2
    (transfer graph e0 (fun _ _ => info0.1 _ _) info0.2.1 h)
end PEqualNP.Outside.L_meta_9838.MaskEar
