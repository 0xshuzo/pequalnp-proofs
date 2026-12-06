import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.PhysicalRail
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev W := Nat × Nat

def v (g : Gate) (xs : List Bool) := g.op.eval (g.inputs.map (fun i => xs.getD i false))
def exec (gs : List Gate) (xs : List Bool) := gs.foldl (fun a g=>a++[v g a]) xs
def valid (g : Gate) := g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2
def clean (g : Gate) := g.op∈({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2

def emit (g : Gate) (r : Nat→W) : Gate × Gate :=
  let p:=g.inputs.map (fun i=>(r i).1)
  let q:=g.inputs.map (fun i=>(r i).2)
  match g.op with
  | .and => (⟨.and,p⟩,⟨.or,q⟩)
  | .or => (⟨.or,p⟩,⟨.and,q⟩)
  | .not =>
    match g.inputs with
    | [] => (⟨.and,[]⟩,⟨.or,[]⟩)
    | i::_ => (⟨.or,[(r i).2]⟩,⟨.or,[(r i).1]⟩)
  | _ => (⟨.or,[]⟩,⟨.and,[]⟩)

def good (r : Nat→W) (m : Nat) := ∀i,(r i).1<m ∧ (r i).2<m
def link (r : Nat→W) (u z : List Bool) := ∀i,
  z.getD (r i).1 false=u.getD i false ∧ z.getD (r i).2 false= !(u.getD i false)

theorem clean_emit (g : Gate) (r : Nat→W) (ok : valid g) : clean (emit g r).1 ∧ clean (emit g r).2 := by
  obtain ⟨op,ins⟩:=g
  have h:=ok.2
  change ins.length≤2 at h
  cases op <;> cases ins <;> simp_all [clean,emit]

theorem not_deMorgan (l : List Bool) :
    (l.map (!·)).any id = !(l.all id) ∧ (l.map (!·)).all id = !(l.any id) := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [ih.1,ih.2]

theorem diag_emit (g : Gate) (r : Nat→W) (u z : List Bool) (hr : link r u z) (ok : valid g) :
    v (emit g r).1 z=v g u ∧ v (emit g r).2 z= !(v g u) := by
  have ps (I : List Nat) : (I.map (fun i=>(r i).1)).map (fun j=>z.getD j false)=I.map (fun i=>u.getD i false) := by
    simp [List.map_map,Function.comp_def]
    exact fun i _=>(hr i).1
  have ns (I : List Nat) : (I.map (fun i=>(r i).2)).map (fun j=>z.getD j false)=(I.map (fun i=>u.getD i false)).map (!·) := by
    simp [List.map_map,Function.comp_def]
    exact fun i _=>(hr i).2
  obtain ⟨op,ins⟩:=g
  have hop := ok.1
  change op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) at hop
  rcases hop with eq|eq|eq <;> subst op
  · simp only [emit,v,GateOp.eval,ps,ns,not_deMorgan, true_and, and_self]
  · simp only [emit,v,GateOp.eval,ps,ns,not_deMorgan, true_and, and_self]
  · cases ins with
    | nil => exact ⟨rfl,rfl⟩
    | cons i l =>
      simp [emit,v,GateOp.eval]
      exact ⟨(hr i).2,(hr i).1⟩

theorem snoc_ne (l : List Bool) (b : Bool) (i : Nat) (ne : i≠l.length) :
    (l++[b]).getD i false=l.getD i false := by
  by_cases h : i<l.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp;omega), List.getD_eq_default _ _ (by omega)]

theorem snoc_eq (l : List Bool) (b : Bool) : (l++[b]).getD l.length false=b := by simp

def next (r : Nat→W) (q m i : Nat) := if i=q then (m,m+1) else r i

theorem newGood {r : Nat→W} {q m : Nat} (bound : good r m) : good (next r q m) (m+2) := by
  intro i
  by_cases eq : i=q
  · simp [next,eq]
  · have h:=bound i
    simp [next,eq]
    omega

theorem step (g : Gate) (r : Nat→W) (u z : List Bool) (hr : link r u z) (bound : good r z.length) (ok : valid g) :
    link (next r u.length z.length) (u++[v g u]) (exec [(emit g r).1,(emit g r).2] z) := by
  let p:=v (emit g r).1 z
  let t:=v (emit g r).2 (z++[p])
  have b1:= (diag_emit g r u z hr ok).1
  have hz : link r u (z++[p]) := by
    intro i
    have h:=bound i
    simpa only [List.getD_append _ _ _ _ h.1,List.getD_append _ _ _ _ h.2] using hr i
  have b2 : t= !(v g u) := (diag_emit g r u (z++[p]) hz ok).2
  intro i
  change ((z++[p])++[t]).getD (next r u.length z.length i).1 false=_ ∧
         ((z++[p])++[t]).getD (next r u.length z.length i).2 false=_
  have sizeZ : (z++[p]).length=z.length+1 := by simp
  by_cases eq : i=u.length
  · subst i
    rw [show next r u.length z.length u.length=(z.length,z.length+1) by simp [next]]
    simp only [snoc_eq]
    rw [snoc_ne (z++[p]) t z.length (by omega),snoc_eq,←sizeZ,snoc_eq]
    exact ⟨b1,b2⟩
  · have h:=bound i
    simp only [next,if_neg eq,snoc_ne u _ i eq]
    rw [List.getD_append _ _ _ _ (by omega : (r i).1<(z++[p]).length),
        List.getD_append _ _ _ _ h.1,
        List.getD_append _ _ _ _ (by omega : (r i).2<(z++[p]).length),
        List.getD_append _ _ _ _ h.2]
    exact hr i

theorem compile (gs : List Gate) (ok : ∀g∈gs,valid g) (q m : Nat) (r : Nat→W) (bound : good r m) :
    ∃ (G : List Gate) (R : Nat→W), (∀g∈G,clean g) ∧ G.length=2*gs.length ∧ good R (m+G.length) ∧
      ∀ u z : List Bool,u.length=q → z.length=m → link r u z → link R (exec gs u) (exec G z) := by
  induction gs generalizing q m r with
  | nil => exact ⟨[],r,by simp,by simp,by simpa using bound,fun _ _ _ _ h=>h⟩
  | cons g gs ih =>
    have hg:=ok g (by simp)
    have hg' := clean_emit g r hg
    obtain ⟨G,R,hC,hL,hB,fn⟩:=ih (fun g h=>ok g (List.mem_cons_of_mem _ h)) (q+1) (m+2) (next r q m) (newGood bound)
    refine ⟨(emit g r).1::(emit g r).2::G,R,?_,?_,?_,?_⟩
    · intro h hh
      rcases List.mem_cons.mp hh with h|hh
      · simpa [h] using hg'.1
      rcases List.mem_cons.mp hh with h|hh
      · simpa [h] using hg'.2
      exact hC _ hh
    · simp only [List.length_cons];omega
    · simp only [List.length_cons]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB
    · intro u z eqU eqZ h
      apply fn (u++[v g u]) (exec [(emit g r).1,(emit g r).2] z)
      · simp [eqU]
      · simp [exec,eqZ]
      · rw [←eqU,←eqZ]
        exact step g r u z h (eqZ ▸ bound) hg

end PEqualNP.Outside.L_clb_554_aux.PhysicalRail

namespace PEqualNP.Outside.L_clb_554_aux.PhysicalRail
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inputs (n i : Nat) : W := if i<n then (i,n+i) else (2*n,2*n+1)

theorem inputs_good (n : Nat) : good (inputs n) (2*n+2) := by
  intro i
  by_cases h : i<n <;> simp [inputs,h] <;> omega

theorem inputs_link {n : Nat} (x : Fin n→Bool) (y : Fin (2*n)→Bool)
    (diag : ∀i : Fin n,y ⟨i.val,by omega⟩=x i ∧ y ⟨n+i.val,by omega⟩= !(x i)) :
    link (inputs n) (List.ofFn x) ((List.ofFn y++[false])++[true]) := by
  let l:=List.ofFn y
  have len : l.length=2*n := by simp [l]
  have ls : (l++[false]).length=2*n+1 := by simp [len]
  have old (j : Nat) (h : j<2*n) : ((l++[false])++[true]).getD j false = y ⟨j,h⟩ := by
    rw [List.getD_append _ _ _ _ (by omega : j<(l++[false]).length),List.getD_append _ _ _ _ (by omega : j<l.length)]
    simp [l,List.getD_eq_getElem?_getD,h]
  intro i
  by_cases h : i<n
  · have pi : (List.ofFn x).getD i false=x ⟨i,h⟩ := by simp [List.getD_eq_getElem?_getD,h]
    change ((l++[false])++[true]).getD (inputs n i).1 false=_ ∧ ((l++[false])++[true]).getD (inputs n i).2 false=_
    simp only [inputs,if_pos h,pi,old i (by omega),old (n+i) (by omega)]
    exact diag ⟨i,h⟩
  · have zero : (List.ofFn x).getD i false=false := List.getD_eq_default _ _ (by simp;omega)
    change ((l++[false])++[true]).getD (inputs n i).1 false=_ ∧ ((l++[false])++[true]).getD (inputs n i).2 false=_
    simp only [inputs,if_neg h,zero,Bool.not_false]
    rw [snoc_ne (l++[false]) true (2*n) (by omega),←len,snoc_eq,show l.length+1=(l++[false]).length by simp,snoc_eq]
    <;> simp

theorem positive_rails (n : Nat) (C : Circuit) (ok : FanInTwo C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size=2*C.size+2 ∧
      ∀ (x : Fin n→Bool) (y : Fin (2*n)→Bool),
      (∀i : Fin n,y ⟨i.val,by omega⟩=x i ∧ y ⟨n+i.val,by omega⟩= !(x i)) →
      D.eval (List.ofFn y)=C.eval (List.ofFn x) := by
  obtain ⟨G,R,H,L,B,rep⟩:=compile C.gates ok n (2*n+2) (inputs n) (inputs_good n)
  let z : Gate := ⟨.or,[]⟩
  let o : Gate := ⟨.and,[]⟩
  refine ⟨⟨z::o::G,(R C.output).1⟩,?_,?_,?_⟩
  · intro g hg
    change g∈z::o::G at hg
    rcases List.mem_cons.mp hg with h|h
    · subst g;simp [z]
    rcases List.mem_cons.mp h with h|h
    · subst g;simp [o]
    exact H g h
  · simp [Circuit.size,L] <;> omega
  · intro x y hy
    have out:=rep (List.ofFn x) ((List.ofFn y++[false])++[true]) (by simp) (by simp) (inputs_link x y hy) C.output
    exact out.1

end PEqualNP.Outside.L_clb_554_aux.PhysicalRail
