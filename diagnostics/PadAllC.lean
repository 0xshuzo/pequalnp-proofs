import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8577_aux.Isolate
open Finset
def push {n : ℕ} (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) := (e.1.succ,e.2.succ)
def extE {n : ℕ} (E : Finset (Fin n × Fin n)) :=
  insert ((0,0) : Fin (n+1) × Fin (n+1)) (E.image push)
theorem push_inj {n : ℕ} : Function.Injective (@push n) := by
  intro a b h
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h)) (Fin.succ_injective _ (congrArg Prod.snd h))
theorem corner {n} (E : Finset (Fin n × Fin n)) : ((0,0) : Fin (n+1) × Fin (n+1)) ∉ E.image push := by
  rintro h
  obtain ⟨⟨i,j⟩,_,e⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero i (congrArg Prod.fst e)
theorem count {n} (E : Finset (Fin n × Fin n)) : (extE E).card=E.card+1 := by
  rw [extE,Finset.card_insert_of_notMem (corner E),Finset.card_image_of_injective _ push_inj]
theorem edge00 {n} (E : Finset (Fin n × Fin n)) : ((0,0) : Fin (n+1) × Fin (n+1))∈extE E := Finset.mem_insert_self ..
theorem edgeS {n} (E : Finset (Fin n × Fin n)) (a b : Fin n) :
    (a.succ,b.succ)∈extE E ↔ (a,b)∈E := by
  change push (a,b) ∈ insert _ (E.image push) ↔ _
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact (Fin.succ_ne_zero a (congrArg Prod.fst h)).elim
    · obtain ⟨q,hq,e⟩:=Finset.mem_image.mp h
      exact push_inj e ▸ hq
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,b),h,rfl⟩)
theorem edgeL {n} (E : Finset (Fin n × Fin n)) (a : Fin n) : ((0,a.succ) : Fin (n+1) × Fin (n+1)) ∉ extE E := by
  intro h
  rcases Finset.mem_insert.mp h with e|e
  · exact Fin.succ_ne_zero a (congrArg Prod.snd e)
  · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp e
    exact Fin.succ_ne_zero b.1 (congrArg Prod.fst eq)
theorem edgeR {n} (E : Finset (Fin n × Fin n)) (a : Fin n) : ((a.succ,0) : Fin (n+1) × Fin (n+1)) ∉ extE E := by
  intro h
  rcases Finset.mem_insert.mp h with e|e
  · exact Fin.succ_ne_zero a (congrArg Prod.fst e)
  · obtain ⟨b,_,eq⟩ := Finset.mem_image.mp e
    exact Fin.succ_ne_zero b.2 (congrArg Prod.snd eq)
theorem square {n} (E : Finset (Fin n × Fin n))
    (sq : ∀ a b c d : Fin n, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)) :
    ∀ a b c d : Fin (n+1), a≠b → c≠d →
      ¬((a,c)∈extE E ∧ (a,d)∈extE E ∧ (b,c)∈extE E ∧ (b,d)∈extE E) := by
  intro a b c d
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;> cases d using Fin.cases <;>
    simp [edge00,edgeL,edgeR,edgeS,sq]
  all_goals exact fun hab hcd h1 h2 h3 h4 => sq _ _ _ _ hab hcd ⟨h1,h2,h3,h4⟩

def extP {n} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  { toFun := Fin.cases 0 (fun i => (p i).succ)
    invFun := Fin.cases 0 (fun i => (p.symm i).succ)
    left_inv := fun i => by cases i using Fin.cases <;> simp
    right_inv := fun i => by cases i using Fin.cases <;> simp }
theorem match_edge {n} (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (m : ∀i,(i,p i)∈E) :
    ∀ i,(i,extP p i)∈extE E := by
  intro i
  cases i using Fin.cases with
  | zero => exact edge00 E
  | succ a => exact (edgeS E a (p a)).mpr (m a)
theorem leaf {n} (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    ∃ i,∀ j,(i,j)∈extE E → j=extP p i := by
  refine ⟨0,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact fun _=>rfl
  | succ k => exact fun h=>(edgeL E k h).elim
end PEqualNP.Outside.L_meta_8577_aux.Isolate

namespace PEqualNP.Outside.L_meta_8577_aux.Isolate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover
def bump (n i : ℕ) := if i<n then i+1 else i+2
def liftGate (n : ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map (bump n)⟩
def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def andAt (n : ℕ) : Gate := ⟨.and,[0,n+1]⟩
def orAt (n : ℕ) (C : Circuit) : Gate := ⟨.or,[bump n C.output,(n+1)+(n+1)+C.size]⟩
def extend (n : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (liftGate n)++[andAt n,orAt n C],(n+1)+(n+1)+C.size+1⟩
theorem size (n : ℕ) (C : Circuit) : (extend n C).size=C.size+2 := by simp [extend,Circuit.size]

theorem get (P Q : List Bool) (a b : Bool) (i : ℕ) :
    (a::(P++b::Q)).getD (bump P.length i) false=(P++Q).getD i false := by
  by_cases hi : i<P.length
  · simp only [bump,if_pos hi,List.getD_cons_succ,List.getD_append _ _ _ _ hi]
  · have h : P.length ≤ i := by omega
    have h' : P.length ≤ i+1 := by omega
    simp only [bump,if_neg hi,List.getD_cons_succ,List.getD_append_right _ _ _ _ h',
      List.getD_append_right _ _ _ _ h]
    rw [show i+1-P.length=(i-P.length)+1 by omega]
    simp
theorem run (gs : List Gate) (P Q : List Bool) (a b : Bool) :
    ∃ U : List Bool, gs.foldl step (P++Q)=P++(Q++U) ∧
      (gs.map (liftGate P.length)).foldl step (a::(P++b::Q))=a::(P++b::(Q++U)) ∧ U.length=gs.length := by
  induction gs generalizing Q with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i=>(P++Q).getD i false)
    have same : (liftGate P.length g).op.eval ((liftGate P.length g).inputs.map
        fun i=>(a::(P++b::Q)).getD i false)=z := by
      simp only [liftGate,z,List.map_map,Function.comp_def]
      congr 1
      exact List.map_congr_left (fun i _=>get P Q a b i)
    obtain ⟨U,h,k,le⟩ := ih (Q++[z])
    refine ⟨z::U,?_,?_,by simp [le]⟩
    · simpa [step,z,List.append_assoc] using h
    · simp only [List.map_cons,List.foldl_cons,step,same,List.cons_append,List.append_assoc]
      simpa [List.append_assoc] using k

theorem evaluates (n : ℕ) (C : Circuit) (P Q : List Bool) (a b : Bool)
    (hp : P.length=n) (hq : Q.length=n) (ho : C.output<n+n+C.size) :
    (extend n C).eval (a::(P++b::Q)) = (C.eval (P++Q) || (a && b)) := by
  obtain ⟨U,h,k,hu⟩ := run C.gates P Q a b
  let W := a::(P++b::(Q++U))
  have len : W.length=(n+1)+(n+1)+C.size := by simp [W,Circuit.size,hp,hq,hu];omega
  have pin0 : W.getD 0 false=a := rfl
  have pin1 : W.getD (n+1) false=b := by
    simp [W,List.getD_append_right _ _ _ _ (show P.length≤n by omega),hp]
  have old : W.getD (bump n C.output) false=C.eval (P++Q) := by
    change _=(C.gates.foldl step _).getD _ _
    rw [h,←hp]
    exact get P (Q++U) a b C.output
  have bo : bump n C.output<W.length := by rw [len];unfold bump;split <;> omega
  have aeval : (andAt n).op.eval ((andAt n).inputs.map fun i=>W.getD i false) = (a&&b) := by
    simp [andAt,GateOp.eval]
    change (W.getD 0 false && W.getD (n+1) false)=_
    rw [pin0,pin1]
  have oval : (orAt n C).op.eval ((orAt n C).inputs.map fun i=>(W++[a&&b]).getD i false) =
      (C.eval (P++Q) || (a&&b)) := by
    simp only [orAt,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,Bool.or_false]
    change ((W++[a&&b]).getD (bump n C.output) false || (W++[a&&b]).getD ((n+1)+(n+1)+C.size) false)=_
    rw [List.getD_append _ _ _ _ bo,old,←len,List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  change (((C.gates.map (liftGate n)++[andAt n,orAt n C]).foldl step _).getD _ false)=_
  rw [hp] at k
  rw [List.foldl_append,k]
  change (step (step W (andAt n)) (orAt n C)).getD ((n+1)+(n+1)+C.size+1) false=_
  have first : step W (andAt n)=W++[a&&b] := by unfold step;rw [aeval]
  have second : step (W++[a&&b]) (orAt n C)=(W++[a&&b])++[C.eval (P++Q)||(a&&b)] := by unfold step;rw [oval]
  rw [first,second]
  have l2 : (W++[a&&b]).length=(n+1)+(n+1)+C.size+1 := by simp [len]
  rw [←l2,List.getD_append_right _ _ _ _ (le_refl _)]
  simp

theorem form (n : ℕ) (C : Circuit) (ao : IsAO2 (n+n) C) (ho : C.output<n+n+C.size) :
    IsAO2 ((n+1)+(n+1)) (extend n C) := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact ao.1 q hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [andAt,orAt]
  · intro j hj i hi
    change j<(C.gates.map (liftGate n)++[andAt n,orAt n C]).length at hj
    simp [Circuit.size] at hj
    by_cases h : j<C.gates.length
    · have hb : j<(C.gates.map (liftGate n)).length := by simpa using h
      have eqn : gateAt (extend n C) j=liftGate n (gateAt C j) := by
        change (C.gates.map (liftGate n)++[andAt n,orAt n C]).getD j _=liftGate n (C.gates.getD j _)
        rw [List.getD_append _ _ _ _ hb,List.getD_eq_getElem _ _ hb,List.getD_eq_getElem _ _ h]
        simp
      rw [eqn] at hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      have lb:=ao.2.1 j h q hq
      unfold bump
      split <;> omega
    · have eqn : j=C.gates.length ∨ j=C.gates.length+1 := by omega
      rcases eqn with rfl|rfl
      · simp [gateAt,extend,andAt,List.getD_append_right] at hi
        rcases hi with rfl|rfl <;> omega
      · simp [gateAt,extend,orAt,List.getD_append_right] at hi
        rcases hi with rfl|rfl
        · unfold bump;split <;> simp [Circuit.size] at * <;> omega
        · simp [Circuit.size]
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      simpa [liftGate] using ao.2.2 q hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
def fBoard {n} (E : Finset (Fin n × Fin n)) (x : Fin (n+n)→Bool) :=
  decide (∃i j,(i,j)∈E ∧ x (Fin.castAdd n i)=true ∧ x (Fin.natAdd n j)=true)
def oldBits {n} (x : Fin ((n+1)+(n+1))→Bool) : Fin (n+n)→Bool :=
  Fin.addCases (fun i=>x (Fin.castAdd (n+1) i.succ)) (fun j=>x (Fin.natAdd (n+1) j.succ))
theorem boardSplit {n} (E : Finset (Fin n × Fin n)) (x : Fin ((n+1)+(n+1))→Bool) :
    fBoard (extE E) x =
    (fBoard E (oldBits x) || (x (Fin.castAdd (n+1) 0) && x (Fin.natAdd (n+1) 0))) := by
  rw [Bool.eq_iff_iff]
  simp only [fBoard,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨i,j,ij,hi,hj⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact Or.inr ⟨hi,hj⟩
      | succ b => exact (edgeL E b ij).elim
    | succ a =>
      cases j using Fin.cases with
      | zero => exact (edgeR E a ij).elim
      | succ b => exact Or.inl ⟨a,b,(edgeS E a b).mp ij,by simpa only [oldBits,Fin.addCases_left,Fin.addCases_right] using hi,by simpa only [oldBits,Fin.addCases_left,Fin.addCases_right] using hj⟩
  · rintro (⟨a,b,e,ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨a.succ,b.succ,(edgeS E a b).mpr e,by simpa only [oldBits,Fin.addCases_left,Fin.addCases_right] using ha,by simpa only [oldBits,Fin.addCases_left,Fin.addCases_right] using hb⟩
    · exact ⟨0,0,edge00 E,ha,hb⟩
theorem physical {n} (C : Circuit) (ho : C.output<n+n+C.size) (x : Fin ((n+1)+(n+1))→Bool) :
    circuitFun _ (extend n C) x = (circuitFun _ C (oldBits x) ||
      (x (Fin.castAdd (n+1) 0) && x (Fin.natAdd (n+1) 0))) := by
  let a:=x (Fin.castAdd (n+1) 0)
  let b:=x (Fin.natAdd (n+1) 0)
  let P:=List.ofFn (fun i:Fin n => x (Fin.castAdd (n+1) i.succ))
  let Q:=List.ofFn (fun i:Fin n => x (Fin.natAdd (n+1) i.succ))
  have one : List.ofFn x=a::(P++b::Q) := by
    rw [List.ofFn_add,List.ofFn_succ,List.ofFn_succ]
    rfl
  have two : List.ofFn (oldBits x)=P++Q := by
    rw [List.ofFn_add]
    have hl (i : Fin n) : oldBits x (Fin.castLE (by omega : n ≤ n+n) i) = x (Fin.castAdd (n+1) i.succ) := by
      change oldBits x (Fin.castAdd n i) = _
      simp only [oldBits,Fin.addCases_left]
    have hr (i : Fin n) : oldBits x (Fin.natAdd n i) = x (Fin.natAdd (n+1) i.succ) := by
      simp only [oldBits,Fin.addCases_right]
    simp only [P,Q,Function.comp_def,hl,hr]
  change (extend n C).eval (List.ofFn x)=(C.eval (List.ofFn (oldBits x)) || (a&&b))
  rw [one,two]
  exact evaluates n C P Q a b (by simp [P]) (by simp [Q]) ho

def Sharp (leafOnly : Bool) := ∀ n (E : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (C : Circuit),
  n+1<E.card → n+n≤C.size →
  (∀ a b c d : Fin n, a≠b → c≠d → ¬((a,c)∈E ∧ (a,d)∈E ∧ (b,c)∈E ∧ (b,d)∈E)) →
  (∀i,(i,p i)∈E) → IsAO2 (n+n) C → (∀x,circuitFun (n+n) C x=fBoard E x) →
  (leafOnly=true → ((∃i,∀j,(i,j)∈E → j=p i) ∨ ∃j,∀i,(i,j)∈E → p i=j)) →
  E.card+n≤C.size+1

theorem nontrivialOutput {n} (E : Finset (Fin n × Fin n)) (C : Circuit) (m : E.Nonempty)
    (rep : ∀x,circuitFun (n+n) C x=fBoard E x) : C.output<n+n+C.size := by
  by_contra! large
  obtain ⟨⟨u,v⟩,uv⟩:=m
  let x:Fin (n+n)→Bool := fun _=>true
  have h:=rep x
  have yes : fBoard E x=true := decide_eq_true (show ∃i j,(i,j)∈E ∧ x (Fin.castAdd n i)=true ∧ x (Fin.natAdd n j)=true from ⟨u,v,uv,rfl,rfl⟩)
  have length (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
    induction gs generalizing w with
    | nil => simp
    | cons g gs ih => simp [step,ih];omega
  have no : circuitFun _ C x=false := by
    change (C.gates.foldl step (List.ofFn x)).getD C.output false=false
    apply List.getD_eq_default
    rw [length,List.length_ofFn]
    exact large
  rw [no,yes] at h
  contradiction
theorem equivalence : Sharp true ↔ Sharp false := by
  constructor
  · intro theoremLeaf n E p C many big sq m ao rep _
    have ne : E.Nonempty := Finset.card_pos.mp (by omega)
    have ho := nontrivialOutput E C ne rep
    have method:=theoremLeaf (n+1) (extE E) (extP p) (extend n C)
      (by rw [count];omega) (by rw [size];omega) (square E sq) (match_edge E p m)
      (form n C ao ho) (fun x=>by rw [physical C ho,boardSplit,rep]) (fun _=>Or.inl (leaf E p))
    rw [size,count] at method
    omega
  · intro general n E p C many big sq m ao rep _
    exact general n E p C many big sq m ao rep (fun h=>by contradiction)

end PEqualNP.Outside.L_meta_8577_aux.Isolate
