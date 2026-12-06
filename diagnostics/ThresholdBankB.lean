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

theorem bin {n} (p : Net n) (a b : Rule n) (ha : has p a) (hb : has p b) (kind : Bool) :
    ∃q,grows p q 1 ∧ has q (fun x=>if kind then a x && b x else a x || b x) := by
  obtain ⟨i,hi,ri⟩:=ha
  obtain ⟨j,hj,rj⟩:=hb
  let g : Gate := ⟨if kind then .and else .or,[i,j]⟩
  obtain ⟨q,h,hv⟩:=emit p g (by cases kind <;> simp [g])
  refine ⟨q,h,?_⟩
  convert hv using 2 with x
  rw [←ri x,←rj x]
  cases kind <;> simp [val,g,GateOp.eval]

theorem batch {n J} (p : Net n) (l : List J) (f : J→Rule n) (cost : Nat)
    (build : ∀j∈l,∀q : Net n,(∀a,has p a → has q a) → ∃r,grows q r cost ∧ has r (f j)) :
    ∃r,grows p r (l.length*cost) ∧ ∀j∈l,has r (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using same p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,h,old⟩:=ih (fun i hi=>build i (List.mem_cons_of_mem _ hi))
    obtain ⟨r,z,new⟩:=build j (by simp) q h.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain h z,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact new
    · exact z.1 _ (old i mem)

def thr {n} (l : List (Fin n)) (k : Nat) : Rule n :=
  fun x=>decide (k≤(l.filter x).length)

theorem next {n} (l : List (Fin n)) (i : Fin n) (k : Nat) (x : Fin n→Bool) :
    thr (i::l) (k+1) x=(thr l (k+1) x || (x i && thr l k x)) := by
  cases h : x i <;> simp [thr,h] <;> omega

theorem banks {n} (l : List (Fin n)) :
    ∃ p : Net n,p.gates.length≤2+l.length*(2*(n+1)) ∧
      (∀i : Fin n,has p (fun x=>x i)) ∧ (∀k : Nat,k≤n+1 → has p (thr l k)) := by
  induction l with
  | nil =>
    let p : Net n := ⟨[⟨.or,[]⟩,⟨.and,[]⟩],by intro g hg; simp at hg;rcases hg with rfl|rfl <;> simp⟩
    refine ⟨p,by simp [p],?_,?_⟩
    · intro i
      refine ⟨i,by have h:=i.isLt;simp [p];omega,?_⟩
      intro x
      change (((List.ofFn x)++[false])++[true]).getD i false=_
      rw [List.getD_append _ _ _ _ (by simp : i.val < (List.ofFn x++[false]).length),
          List.getD_append _ _ _ _ (by simp)]
      simp
    · intro k h
      cases k with
      | zero =>
        refine ⟨n+1,by simp [p],?_⟩
        intro x
        change (((List.ofFn x)++[false])++[true]).getD (n+1) false=_
        rw [show n+1=(List.ofFn x++[false]).length by simp];simp [thr]
      | succ k =>
        refine ⟨n,by simp [p],?_⟩
        intro x
        change (((List.ofFn x)++[false])++[true]).getD n false=_
        rw [List.getD_append _ _ _ _ (by simp : n<(List.ofFn x++[false]).length)]
        exact (by simpa [thr] using (show (List.ofFn x++[false]).getD (List.ofFn x).length false=false from by simp))
  | cons i l ih =>
    obtain ⟨p,sz,raw,all⟩:=ih
    obtain ⟨q,grow,got⟩:=batch p (List.range (n+1)) (fun k=>thr (i::l) (k+1)) 2 (by
      intro k hk r keep
      have kn := List.mem_range.mp hk
      obtain ⟨s,ga,aa⟩:=bin r (fun x=>x i) (thr l k) (keep _ (raw i)) (keep _ (all k (by omega))) true
      obtain ⟨t,gb,bb⟩:=bin s (thr l (k+1)) (fun x=>x i && thr l k x)
        (ga.1 _ (keep _ (all _ (by omega)))) aa false
      refine ⟨t,chain ga gb,?_⟩
      rw [show thr (i::l) (k+1) = (fun x=>thr l (k+1) x || (x i && thr l k x)) from funext (next l i k)]
      exact bb)
    refine ⟨q,?_,fun i=>grow.1 _ (raw i),?_⟩
    · have h:=grow.2
      simp only [List.length_range] at h
      rw [List.length_cons,Nat.succ_mul]
      nlinarith
    · intro k hk
      cases k with
      | zero =>
        have u:=grow.1 _ (all 0 (by omega))
        rw [show thr (i::l) 0 = thr l 0 from funext (fun x=>by simp [thr])]
        exact u
      | succ k => exact got k (List.mem_range.mpr (by omega))

theorem threshold_cost (n k : Nat) :
    ∃ C : Circuit,Monotone2 C ∧ C.size≤2+n*(2*(n+1)) ∧
      ∀x : Fin n→Bool,C.eval (List.ofFn x)=decide (k≤(Finset.univ.filter (fun i=>x i=true)).card) := by
  classical
  obtain ⟨p,sz,raw,out⟩:=banks (List.finRange n)
  have cmp (x : Fin n→Bool) : ((List.finRange n).filter x).length=(Finset.univ.filter (fun i=>x i=true)).card := by
    have nodup:= (List.nodup_finRange n).filter x
    rw [←List.toFinset_card_of_nodup nodup]
    congr 1
    ext j
    simp
  by_cases ok : k≤n+1
  · obtain ⟨i,hi,v⟩:=out k ok
    exact ⟨⟨p.gates,i⟩,p.mono,by simpa [Circuit.size] using sz,fun x=>by simpa [Circuit.eval,Circuit.wires,run,val,thr,cmp] using v x⟩
  · refine ⟨⟨[],n⟩,by intro g h;simp at h,by simp [Circuit.size],?_⟩
    intro x
    have lim : (Finset.univ.filter (fun i=>x i=true)).card≤n := by simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin n=>x i=true) Finset.univ)
    simp [Circuit.eval,Circuit.wires,show ¬k≤(Finset.univ.filter (fun i=>x i=true)).card by omega]

end PEqualNP.Outside.L_clb_554_aux.ThresholdBank
