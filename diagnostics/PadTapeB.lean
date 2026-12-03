import PEqualNP.Defs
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
end PEqualNP.Outside.L_meta_8577_aux.Isolate
