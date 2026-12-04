import PEqualNP.Outside.L_meta_971
namespace PEqualNP.Outside.L_meta_9753_aux.JointPrice
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Wire (R : Type) := R → Bool
abbrev Input (n : Nat) := Fin n → Bool
def ports (n : Nat) : List (Wire (Input n)) := List.ofFn (fun i x => x i)
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def wires {n : Nat} (gs : List Gate) (x : Input n) := gs.foldl step (List.ofFn x)
def addr {n : Nat} (gs : List Gate) (v : Wire (Input n)) :=
  ∃ i, i<n+gs.length ∧ ∀ x, (wires gs x).getD i false = v x
def mono (gs : List Gate) := ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem fold_length (gs : List Gate) (w : List Bool) : (gs.foldl step w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,step,List.length_append,List.length_cons,List.length_nil]; omega

theorem wire_length {n} (gs : List Gate) (x : Input n) : (wires gs x).length=n+gs.length := by
  simp [wires,fold_length]

theorem wire_snoc {n} (gs : List Gate) (g : Gate) (x : Input n) :
    wires (gs++[g]) x = step (wires gs x) g := by simp [wires]

theorem addr_snoc {n} {gs : List Gate} (g : Gate) {v : Wire (Input n)} (h : addr gs v) :
    addr (gs++[g]) v := by
  obtain ⟨i,lt,eq⟩ := h
  refine ⟨i,by simp; omega,fun x => ?_⟩
  rw [wire_snoc]
  have small : i<(wires gs x).length := (wire_length gs x).symm ▸ lt
  simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left small] using eq x

def makeGate (d : Bool) (i j : Nat) : Gate := ⟨if d then .or else .and,[i,j]⟩
theorem gate_legal (d : Bool) (i j : Nat) :
    (makeGate d i j).op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ (makeGate d i j).inputs.length ≤ 2 := by
  cases d <;> simp [makeGate]

theorem last_value {n} (gs : List Gate) (g : Gate) (x : Input n) :
    (wires (gs ++ [g]) x).getD (n+gs.length) false =
    g.op.eval (g.inputs.map fun i => (wires gs x).getD i false) := by
  rw [wire_snoc,←wire_length gs x]
  simp [step,List.getD_eq_getElem?_getD]

def edgeList : List (Fin 14 × Fin 14) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (x : Input 14) := edgeList.any (fun e => x e.1 && x e.2)
def edgeListN : List (Nat × Nat) := [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem sameEdges : edgeList.map (fun e => (e.1.val,e.2.val))=edgeListN := by decide
theorem meaning (x : Input 14) :
    goal x=true ↔ ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
  rw [goal,List.any_eq_true,←sameEdges]
  constructor
  · rintro ⟨⟨u,v⟩,h,hv⟩
    exact ⟨u,v,List.mem_map.mpr ⟨(u,v),h,rfl⟩,(Bool.and_eq_true_iff.mp hv).1,(Bool.and_eq_true_iff.mp hv).2⟩
  · rintro ⟨u,v,hm,hu,hv⟩
    obtain ⟨⟨a,b⟩,hab,z⟩ := List.mem_map.mp hm
    have au : a=u := Fin.ext (congrArg Prod.fst z)
    have bv : b=v := Fin.ext (congrArg Prod.snd z)
    subst a; subst b
    exact ⟨(u,v),hab,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩

def pair (d : Bool) {n : Nat} (a b : Wire (Input n)) : Wire (Input n) :=
  fun x => if d then a x || b x else a x && b x

theorem append_pair {n : Nat} {gs : List Gate} (pos : mono gs) (d : Bool)
    {a b : Wire (Input n)} (ha : addr gs a) (hb : addr gs b) :
    ∃ ms : List Gate, mono ms ∧ ms.length=gs.length+1 ∧ addr ms (pair d a b) ∧
      ∀ w : Wire (Input n), addr gs w → addr ms w := by
  obtain ⟨i,hi,ai⟩ := ha
  obtain ⟨j,hj,bj⟩ := hb
  let gate := makeGate d i j
  refine ⟨gs++[gate],?_,by simp,?_,fun w hw => addr_snoc gate hw⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact pos _ h
    · obtain rfl := List.mem_singleton.mp h
      exact gate_legal _ _ _
  · refine ⟨n+gs.length,by simp,fun x => ?_⟩
    rw [last_value]
    have ax := ai x
    have bx := bj x
    simp only [List.getD_eq_getElem?_getD] at ax bx
    cases d <;> simp [gate,makeGate,GateOp.eval,pair,ax,bx]

theorem raw_addr {n} (gs : List Gate) (i : Fin n) : addr gs (fun x : Input n => x i) := by
  induction gs using List.reverseRecOn with
  | nil =>
    exact ⟨i.val,by simpa using i.isLt,fun x => by simp [wires,List.getD_eq_getElem?_getD,i.isLt]⟩
  | append_singleton gs g ih => exact addr_snoc g ih

def pin (i : Fin 14) (b : Bool) (x : Input 14) : Input 14 := fun j => if i=j then b else x j

theorem inclusion (i : Fin 14) (x : Input 14) :
    goal (pin i false x)=true → goal (pin i true x)=true := by
  intro hl
  obtain ⟨a,b,e,ha,hb⟩ := (meaning _).mp hl
  apply (meaning _).mpr
  refine ⟨a,b,e,?_,?_⟩
  · by_cases eq : i=a <;> simp_all [pin]
  · by_cases eq : i=b <;> simp_all [pin]

theorem split (i : Fin 14) :
    pair true (fun x => goal (pin i false x))
      (pair false (fun x => x i) (fun x => goal (pin i true x))) = goal := by
  funext x
  have self : pin i (x i) x=x := by funext j; by_cases h : i=j <;> simp [pin,h]
  have ord := inclusion i x
  cases h : x i with
  | false =>
    rw [h] at self
    simp [pair,h,self]
  | true =>
    rw [h] at self
    rw [self] at ord
    simp only [pair,Bool.true_and,h,self]
    cases lo : goal (pin i false x) <;> cases hi : goal x <;> simp_all

/-- A positive physical bank simultaneously displaying *both* sections pays at least 25. -/
theorem joint_price (i : Fin 14) (gs : List Gate) (pos : mono gs)
    (lo : addr gs (fun x => goal (pin i false x)))
    (hi : addr gs (fun x => goal (pin i true x))) : 25 ≤ gs.length := by
  obtain ⟨s,sp,sl,p,keep⟩ := append_pair pos false (raw_addr gs i) hi
  obtain ⟨t,tp,tl,o,_⟩ := append_pair sp true (keep _ lo) p
  rw [split] at o
  obtain ⟨w,_,run⟩ := o
  have works (x : Input 14) : (Circuit.mk t w).eval (List.ofFn x) = true ↔
      ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
    change (wires t x).getD w false = true ↔ _
    rw [run x]
    exact meaning x
  have bound := PEqualNP.Outside.L_meta_971 (Circuit.mk t w) tp works
  change 27≤t.length at bound
  omega
end PEqualNP.Outside.L_meta_9753_aux.JointPrice
