import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_554_aux.ThresholdBank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Rule (n : Nat) := (Fin n→Bool)→Bool

def val (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map (fun i=>w.getD i false))
def run (gs : List Gate) (w : List Bool) := gs.foldl (fun u g=>u++[val g u]) w
theorem rlen (gs : List Gate) (w : List Bool) : (run gs w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w++[val g w])).length=_
    rw [ih];simp;omega
theorem rappend (a b : List Gate) (w : List Bool) : run (a++b) w=run b (run a w) := by
  simp [run,List.foldl_append]

structure Net (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
def has {n : Nat} (p : Net n) (f : Rule n) :=
  ∃i,i<n+p.gates.length ∧ ∀ x, (run p.gates (List.ofFn x)).getD i false=f x
def grows {n : Nat} (p q : Net n) (s : Nat) :=
  (∀f,has p f → has q f) ∧ q.gates.length≤p.gates.length+s
theorem same {n} (p : Net n) : grows p p 0 := by simp [grows]
theorem chain {n s t} {p q r : Net n} (a : grows p q s) (b : grows q r t) : grows p r (s+t) :=
  ⟨fun f h=>b.1 f (a.1 f h),by have h:=a.2;have j:=b.2;omega⟩

theorem emit {n} (p : Net n) (g : Gate) (legal : g.op∈({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2) :
    ∃q,grows p q 1 ∧ has q (fun x=>val g (run p.gates (List.ofFn x))) := by
  let q : Net n := ⟨p.gates++[g],by
    intro v h
    rcases List.mem_append.mp h with old|one
    · exact p.mono v old
    · exact List.mem_singleton.mp one ▸ legal⟩
  have len (x : Fin n→Bool) : (run p.gates (List.ofFn x)).length = n+p.gates.length := by simp [rlen]
  refine ⟨q,⟨?_,by simp [q]⟩,n+p.gates.length,by simp [q],?_⟩
  · rintro f ⟨i,hi,eq⟩
    refine ⟨i,by simp [q];omega,?_⟩
    intro x
    change (run (p.gates++[g]) (List.ofFn x)).getD i false=_
    rw [rappend]
    change ((run p.gates _ )++[_]).getD i false=_
    rw [List.getD_append _ _ _ _ (by rw [len];exact hi),eq]
  · intro x
    change (run (p.gates++[g]) (List.ofFn x)).getD _ false=_
    rw [rappend]
    change ((run p.gates _ )++[_]).getD _ false=_
    rw [←len x]
    simp

end PEqualNP.Outside.L_clb_554_aux.ThresholdBank

namespace PEqualNP.Outside.L_clb_554_aux.ThresholdBank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem keep_snoc (l : List Bool) (b : Bool) (i : Nat) (ne : i≠l.length) :
    (l++[b]).getD i false=l.getD i false := by
  by_cases h : i<l.length
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp;omega), List.getD_eq_default _ _ (by omega)]

abbrev legal (g : Gate) := g.op∈({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2

theorem copy_all {n : Nat} (gs : List Gate) (ok : ∀g∈gs,legal g) (p : Net n)
    (w : (Fin n→Bool)→List Bool) (m : Nat) (len : ∀x,(w x).length=m)
    (read : ∀j,has p (fun x=>(w x).getD j false)) :
    ∃q,grows p q gs.length ∧ ∀j,has q (fun x=>(run gs (w x)).getD j false) := by
  classical
  induction gs generalizing p w m with
  | nil => exact ⟨p,same p,read⟩
  | cons g gs ih =>
    choose r hr sem using read
    let z : Gate := ⟨g.op,g.inputs.map r⟩
    have lz : legal z := ⟨(ok g (by simp)).1,by simpa [z] using (ok g (by simp)).2⟩
    obtain ⟨t,cost,zval⟩:=emit p z lz
    have value (x : Fin n→Bool) : val z (run p.gates (List.ofFn x))=val g (w x) := by
      unfold val
      congr 1
      change (g.inputs.map r).map _ = _
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact sem i x
    let v x := w x++[val g (w x)]
    have vl (x) : (v x).length=m+1 := by simp [v,len]
    have reads (i : Nat) : has t (fun x=>(v x).getD i false) := by
      by_cases h : i=m
      · subst i
        convert zval using 2 with x
        change (w x++[val g (w x)]).getD m false=_
        rw [←len x]
        simpa using (value x).symm
      · convert cost.1 _ (show has p (fun x=>(w x).getD i false) from ⟨r i,hr i,sem i⟩) using 2 with x
        exact keep_snoc _ _ _ (by simpa [len] using h)
    obtain ⟨q,tail,rq⟩:=ih (fun j hj=>ok j (List.mem_cons_of_mem _ hj)) t v (m+1) vl reads
    exact ⟨q,by simpa [Nat.add_comm] using chain cost tail,rq⟩

theorem copy {n m : Nat} (C : Circuit) (mc : Monotone2 C) (p : Net n)
    (v : (Fin n→Bool)→Fin m→Bool) (supply : ∀i : Fin m,has p (fun x=>v x i))
    (zero : has p (fun _=>false)) :
    ∃q,grows p q C.size ∧ has q (fun x=>C.eval (List.ofFn (v x))) := by
  have inp (j : Nat) : has p (fun x=>(List.ofFn (v x)).getD j false) := by
    by_cases h : j<m
    · convert supply ⟨j,h⟩ using 2 with x
      simp [List.getD_eq_getElem?_getD,h]
    · convert zero using 2 with x
      exact List.getD_eq_default _ _ (by simp;omega)
  obtain ⟨q,cost,read⟩:=copy_all C.gates mc p (fun x=>List.ofFn (v x)) m (by simp) inp
  exact ⟨q,cost,read C.output⟩

end PEqualNP.Outside.L_clb_554_aux.ThresholdBank
