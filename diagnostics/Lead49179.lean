import PEqualNP.Defs
namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6→Bool) := Nat.testBit (4276676736*2^32+3939033088) (∑i : Fin 6, if x i then 2^(i:Nat) else 0)
def p : Fin 10 → Fin 6 → Fin 6 := ![![0,1,2,3,4,5],
  ![0,2,1,4,3,5],
  ![1,0,3,2,4,5],
  ![1,3,0,4,2,5],
  ![2,0,4,1,3,5],
  ![2,4,0,3,1,5],
  ![3,1,4,0,2,5],
  ![3,4,1,2,0,5],
  ![4,2,3,0,1,5],
  ![4,3,2,1,0,5]]
def repPair (a b : Fin 6) := a=0 ∧ (b=1 ∨ b=3 ∨ b=5)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem symmetric : ∀k : Fin 10,∀x : Fin 6 → Bool,target (x ∘ p k)=target x := by decide +kernel
theorem pairs : ∀a b : Fin 6,a≠b → ∃k : Fin 10,repPair (p k a) (p k b) ∨ repPair (p k b) (p k a) := by
  unfold repPair
  decide +kernel
theorem singles : ∀a : Fin 6,∃ k : Fin 10,p k a=0 ∨ p k a=5 := by decide +kernel
theorem groups : ∀k : Fin 10, Function.Bijective (p k) := by
  intro k
  constructor
  · exact (show ∀k : Fin 10,∀a b,p k a=p k b → a=b by decide +kernel) k
  · exact (show ∀k : Fin 10,∀b,∃a,p k a=b by decide +kernel) k
end D5First49179
namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wire (k : Fin 10) (i : Nat) := if h:i<6 then (p k ⟨i,h⟩).val else i
def gate (k : Fin 10) (g : Gate) : Gate := ⟨g.op,g.inputs.map (wire k)⟩
def circuit (k : Fin 10) (C : Circuit) : Circuit := ⟨C.gates.map (gate k),wire k C.output⟩
theorem wire_fin (k : Fin 10) (v : Fin 6) : wire k v.val=(p k v).val := by simp [wire,v.isLt]
lemma primary {n : Nat} (x : Fin n→Bool) (s : List Bool) (v : Fin n) :
    (List.ofFn x++s).getD v.val false=x v := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,v.isLt]
lemma beyond {n : Nat} (x : Fin n→Bool) (s : List Bool) (i : Nat) (out : ¬i<n) :
    (List.ofFn x++s).getD i false=s.getD (i-n) false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,out]
theorem lookup (k : Fin 10) (i : Nat) (x : Fin 6→Bool) (s : List Bool) :
    (List.ofFn x++s).getD (wire k i) false=(List.ofFn (x ∘ p k)++s).getD i false := by
  by_cases h : i<6
  · let v : Fin 6 := ⟨i,h⟩
    change (List.ofFn x++s).getD (wire k v.val) false=(List.ofFn (x ∘ p k)++s).getD v.val false
    rw [wire_fin,primary x s (p k v),primary (x ∘ p k) s v] <;> rfl
  · rw [wire,dif_neg h,beyond x s i h,beyond (x ∘ p k) s i h]
def run (gs : List Gate) (ws : List Bool) := gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) ws
theorem simu (k : Fin 10) (gs : List Gate) (x : Fin 6→Bool) (s : List Bool) :
    ∃ t,run (gs.map (gate k)) (List.ofFn x++s)=List.ofFn x++t ∧
        run gs (List.ofFn (x ∘ p k)++s)=List.ofFn (x ∘ p k)++t := by
  induction gs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map fun i=>(List.ofFn (x ∘ p k)++s).getD i false)
    have agree : ((gate k g).inputs.map fun i=>(List.ofFn x++s).getD i false)=
        g.inputs.map (fun i=>(List.ofFn (x ∘ p k)++s).getD i false) := by
      simp only [gate,List.map_map]
      apply List.map_congr_left
      intro i _
      exact lookup k i x s
    obtain ⟨t,a,b⟩:=ih (s++[v])
    refine ⟨t,?_,?_⟩
    · change run (gs.map (gate k)) ((List.ofFn x++s)++[(gate k g).op.eval _])=_
      rw [agree,List.append_assoc]
      exact a
    · change run gs ((List.ofFn (x ∘ p k)++s)++[v])=_
      rw [List.append_assoc]
      exact b
theorem transport (k : Fin 10) (C : Circuit) (x : Fin 6→Bool) :
    (circuit k C).eval (List.ofFn x)=C.eval (List.ofFn (x ∘ p k)) := by
  obtain ⟨t,a,b⟩:=simu k C.gates x []
  simp only [List.append_nil] at a b
  change (run (C.gates.map (gate k)) (List.ofFn x)).getD (wire k C.output) false=
    (run C.gates (List.ofFn (x ∘ p k))).getD C.output false
  rw [a,b]
  exact lookup _ _ _ _
def Valid (C : Circuit) := FanInTwo C ∧ C.size≤14 ∧ ∀ x:Fin 6→Bool,C.eval (List.ofFn x)=target x
theorem keep (k : Fin 10) {C : Circuit} (v : Valid C) : Valid (circuit k C) := by
  refine ⟨?_,?_,?_⟩
  · intro g mem
    obtain ⟨old,yes,rfl⟩:=List.mem_map.mp mem
    have oldok:=v.1 old yes
    exact ⟨oldok.1,by simpa [gate] using oldok.2⟩
  · simpa [Circuit.size,circuit] using v.2.1
  · intro x
    rw [transport,v.2.2,symmetric]
def isRep (ys : List Nat) := ∃a b : Fin 6,repPair a b ∧ (ys=[a.val,b.val] ∨ ys=[b.val,a.val])
theorem reducePair {C : Circuit} (v : Valid C) (a b : Fin 6) (ne : a≠b) (op : GateOp) (tail : List Gate)
    (layout : C.gates=⟨op,[a.val,b.val]⟩::tail) :
    ∃D : Circuit,Valid D ∧ D.size=C.size ∧ ∃ins rest,D.gates=⟨op,ins⟩::rest ∧ isRep ins := by
  obtain ⟨k,rep⟩:=pairs a b ne
  refine ⟨circuit k C,keep k v,by simp [Circuit.size,circuit],[(p k a).val,(p k b).val],tail.map (gate k),?_,?_⟩
  · simp [circuit,layout,gate,wire_fin]
  · rcases rep with h|h
    · exact ⟨_,_,h,Or.inl rfl⟩
    · exact ⟨_,_,h,Or.inr rfl⟩
theorem reduceNot {C : Circuit} (v : Valid C) (a : Fin 6) (tail : List Gate)
    (layout : C.gates=⟨.not,[a.val]⟩::tail) :
    ∃D : Circuit,Valid D ∧ D.size=C.size ∧ ∃b : Fin 6, (b=0 ∨ b=5) ∧ ∃rest,D.gates=⟨.not,[b.val]⟩::rest := by
  obtain ⟨k,rep⟩:=singles a
  refine ⟨circuit k C,keep k v,by simp [Circuit.size,circuit],p k a,rep,tail.map (gate k),?_⟩
  simp [circuit,layout,gate,wire_fin]
end D5First49179
namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem binarySwap (op : GateOp) (bin : op=.and ∨ op=.or) (a b : Bool) :
    op.eval [a,b]=op.eval [b,a] := by
  rcases bin with rfl|rfl <;> cases a <;> cases b <;> rfl
def pairC (op : GateOp) (a b : Nat) (tail : List Gate) (out : Nat) : Circuit :=
  ⟨⟨op,[a,b]⟩::tail,out⟩
theorem flipValid (op : GateOp) (bin : op=.and ∨ op=.or) (a b out : Nat) (tail : List Gate)
    (v : Valid (pairC op b a tail out)) : Valid (pairC op a b tail out) := by
  refine ⟨?_,v.2.1,?_⟩
  · intro g mem
    change g∈(⟨op,[a,b]⟩:Gate)::tail at mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ⟨bin.elim Or.inl (fun h=>Or.inr (Or.inl h)),by change 2≤2;exact le_rfl⟩
    · exact v.1 g (List.mem_cons_of_mem _ inside)
  · intro x
    have old:=v.2.2 x
    change (run tail (List.ofFn x++[op.eval [(List.ofFn x).getD a false,(List.ofFn x).getD b false]])).getD out false=_
    change (run tail (List.ofFn x++[op.eval [(List.ofFn x).getD b false,(List.ofFn x).getD a false]])).getD out false=_ at old
    rw [binarySwap op bin ((List.ofFn x).getD a false) ((List.ofFn x).getD b false)]
    exact old
theorem orderedPair {C : Circuit} (v : Valid C) (a b : Fin 6) (ne : a≠b) (op : GateOp)
    (bin : op=.and ∨ op=.or) (tail : List Gate) (layout : C.gates=⟨op,[a.val,b.val]⟩::tail) :
    ∃ r : Fin 6,(r=1 ∨ r=3 ∨ r=5) ∧ ∃later out,Valid (pairC op 0 r.val later out) ∧
      (pairC op 0 r.val later out).size=C.size := by
  obtain ⟨D,dok,sz,ins,rest,lay,i,j,r,order⟩:=reducePair v a b ne op tail layout
  obtain ⟨iz,js⟩:=r
  subst i
  obtain ⟨dgs,out⟩:=D
  change dgs=_ at lay
  subst dgs
  refine ⟨j,js,rest,out,?_,?_⟩
  · rcases order with rfl|rfl
    · exact dok
    · exact flipValid op bin _ _ _ _ dok
  · exact sz
theorem unchangedOps (k : Fin 10) (C : Circuit) :
    (circuit k C).gates.map Gate.op=C.gates.map Gate.op := by
  simp [circuit,gate,List.map_map,Function.comp_def]
end D5First49179
namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
/-- The representative preserves every count of operations. This permits
applying a branch exclusion restricted to exactly one physical inverter. -/
theorem orderedProfile {C : Circuit} (v : Valid C) (a b : Fin 6) (ne : a≠b) (op : GateOp)
    (bin : op=.and ∨ op=.or) (tail : List Gate) (layout : C.gates=⟨op,[a.val,b.val]⟩::tail) :
    ∃ r : Fin 6,(r=1 ∨ r=3 ∨ r=5) ∧ ∃later out,Valid (pairC op 0 r.val later out) ∧
      (pairC op 0 r.val later out).size=C.size ∧
      (pairC op 0 r.val later out).gates.map Gate.op=C.gates.map Gate.op := by
  obtain ⟨k,rep⟩:=pairs a b ne
  let later:=tail.map (gate k)
  let out:=wire k C.output
  have lay : circuit k C=pairC op (p k a).val (p k b).val later out := by
    simp [pairC,circuit,layout,gate,wire_fin,later,out]
  have ok:=keep k v
  rw [lay] at ok
  have same (r : Fin 6) : (pairC op 0 r.val later out).size=C.size ∧
      (pairC op 0 r.val later out).gates.map Gate.op=C.gates.map Gate.op := by
    simp [pairC,Circuit.size,layout,later,gate,List.map_map,Function.comp_def]
  have vz : (0 : Fin 6).val=0 := by decide
  rcases rep with ⟨az,bj⟩|⟨bz,aj⟩
  · exact ⟨p k b,bj,later,out,by simpa only [az,vz] using ok,same _⟩
  · exact ⟨p k a,aj,later,out,by simpa only [bz,vz] using flipValid op bin _ _ _ _ ok,same _⟩
theorem notProfile {C : Circuit} (v : Valid C) (a : Fin 6) (tail : List Gate)
    (layout : C.gates=⟨.not,[a.val]⟩::tail) :
    ∃ D : Circuit,Valid D ∧ D.size=C.size ∧ D.gates.map Gate.op=C.gates.map Gate.op ∧
      ∃b : Fin 6,(b=0 ∨ b=5) ∧ ∃rest,D.gates=⟨.not,[b.val]⟩::rest := by
  obtain ⟨k,rep⟩:=singles a
  refine ⟨circuit k C,keep k v,by simp [Circuit.size,circuit],unchangedOps k C,p k a,rep,tail.map (gate k),?_⟩
  simp [circuit,layout,gate,wire_fin]
theorem countOps (pred : GateOp→Bool) (C D : Circuit) (same : C.gates.map Gate.op=D.gates.map Gate.op) :
    C.gates.countP (fun g=>pred g.op)=D.gates.countP (fun g=>pred g.op) := by
  simpa [List.countP_map,Function.comp_def] using congrArg (List.countP pred) same
end D5First49179

namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def lead (q : Gate) (tail : List Gate) (out : Nat) : Circuit := ⟨q::tail,out⟩
theorem repairLead (q h : Gate) (tail : List Gate) (out : Nat) (v : Valid (lead q tail out))
    (ok : h.op ∈ ({.and,.or,.not} : Set GateOp) ∧ h.inputs.length ≤ 2)
    (same : ∀x:Fin 6→Bool,h.op.eval (h.inputs.map (fun i=>(List.ofFn x).getD i false))=
                          q.op.eval (q.inputs.map (fun i=>(List.ofFn x).getD i false))) :
    Valid (lead h tail out) := by
  refine ⟨?_,v.2.1,?_⟩
  · intro g mem
    change g∈h::tail at mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ok
    · exact v.1 g (List.mem_cons_of_mem _ inside)
  · intro x
    have old:=v.2.2 x
    change (run tail (List.ofFn x++[h.op.eval (h.inputs.map (fun i=>(List.ofFn x).getD i false))])).getD out false=_
    rw [same]
    exact old
def NormalNot (args : List Nat) (tail : List Gate) (out : Nat) : Prop :=
  Valid (lead ⟨.and,[]⟩ tail out) ∨ ∃ D : Circuit,Valid D ∧ D.size=(lead ⟨.not,args⟩ tail out).size ∧
    D.gates.map Gate.op=(lead ⟨.not,args⟩ tail out).gates.map Gate.op ∧
    ∃b : Fin 6,(b=0 ∨ b=5) ∧ ∃rest,D.gates=⟨.not,[b.val]⟩::rest
theorem normalizeNot (args : List Nat) (tail : List Gate) (out : Nat) (v : Valid (lead ⟨.not,args⟩ tail out)) :
    NormalNot args tail out := by
  cases args with
  | nil =>
    left
    exact repairLead _ _ _ _ v (by simp) (fun _=>rfl)
  | cons a rest =>
    by_cases h : a<6
    · right
      have nv : Valid (lead ⟨.not,[a]⟩ tail out) := repairLead _ _ _ _ v (by simp) (fun _=>rfl)
      obtain ⟨D,vd,sz,same,more⟩:=notProfile nv ⟨a,h⟩ tail rfl
      exact ⟨D,vd,sz,same,more⟩
    · left
      apply repairLead _ _ _ _ v (by simp)
      intro x
      change true = !((List.ofFn x).getD a false)
      have off : (List.ofFn x).length ≤ a := by simpa using Nat.le_of_not_gt h
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none off]
end D5First49179
