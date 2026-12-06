import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171444_aux.LocalCircuit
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
  mono : FanInTwo ⟨gates,0⟩
def has {n : Nat} (p : Net n) (f : Rule n) :=
  ∃i,i<n+p.gates.length ∧ ∀ x, (run p.gates (List.ofFn x)).getD i false=f x
def grows {n : Nat} (p q : Net n) (s : Nat) :=
  (∀f,has p f → has q f) ∧ q.gates.length≤p.gates.length+s
theorem same {n} (p : Net n) : grows p p 0 := by simp [grows]
theorem chain {n s t} {p q r : Net n} (a : grows p q s) (b : grows q r t) : grows p r (s+t) :=
  ⟨fun f h=>b.1 f (a.1 f h),by have h:=a.2;have j:=b.2;omega⟩

theorem emit {n} (p : Net n) (g : Gate) (legal : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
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


theorem invert {n} (p : Net n) {f : Rule n} (h : has p f) :
    ∃q,grows p q 1 ∧ has q (fun x=> !(f x)) := by
  obtain ⟨i,hi,eq⟩:=h
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨q,cost,new⟩:=emit p g (by simp [g])
  refine ⟨q,cost,?_⟩
  convert new using 2 with x
  rw [←eq x]
  rfl

theorem weaken {n a b : Nat} {p q : Net n} (h : grows p q a) (le : a≤b) : grows p q b :=
  ⟨h.1,h.2.trans (Nat.add_le_add_left le _)⟩

theorem truth {n} (r : Nat) (F : (Fin r→Bool)→Bool) (p : Net n) (v : Fin r→Rule n)
    (raw : ∀i,has p (v i)) (base : ∀ b : Bool,has p (fun _=>b)) :
    ∃q,grows p q (8^r) ∧ has q (fun x=>F (fun i=>v i x)) := by
  induction r generalizing p with
  | zero =>
    refine ⟨p,weaken (same p) (by decide),?_⟩
    convert base (F Fin.elim0) using 2 with x
    congr 1
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    let tail : Fin r→Rule n:=fun i=>v i.succ
    obtain ⟨q,c₀,no⟩:=ih (fun y=>F (Fin.cases false y)) p tail (fun i=>raw i.succ) base
    obtain ⟨t,c₁,yes⟩:=ih (fun y=>F (Fin.cases true y)) q tail (fun i=>c₀.1 _ (raw i.succ)) (fun b=>c₀.1 _ (base b))
    obtain ⟨u,c₂,rev⟩:=invert t (c₁.1 _ (c₀.1 _ (raw 0)))
    obtain ⟨a,c₃,off⟩:=bin u _ _ rev (c₂.1 _ (c₁.1 _ no)) true
    obtain ⟨b,c₄,on⟩:=bin a _ _ (c₃.1 _ (c₂.1 _ (c₁.1 _ (c₀.1 _ (raw 0))))) (c₃.1 _ (c₂.1 _ yes)) true
    obtain ⟨z,c₅,out⟩:=bin b _ _ (c₄.1 _ off) on false
    refine ⟨z,weaken (chain (chain (chain (chain (chain c₀ c₁) c₂) c₃) c₄) c₅) ?_,?_⟩
    · rw [pow_succ]
      have h : 0<8^r := by positivity
      omega
    · convert out using 2 with x
      cases e : v 0 x <;> simp [e]
      all_goals
        congr 1
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp [e]
        · simp [tail]

theorem init {n} :
    ∃ p : Net n,p.gates.length=2 ∧ (∀i : Fin n,has p (fun x=>x i)) ∧ (∀b : Bool,has p (fun _=>b)) := by
  let p : Net n := ⟨[⟨.or,[]⟩,⟨.and,[]⟩],by
    intro g hg; simp at hg;rcases hg with rfl|rfl <;> simp⟩
  refine ⟨p,rfl,?_,?_⟩
  · intro i
    refine ⟨i,by have h:=i.isLt;simp [p];omega,?_⟩
    intro x
    change (((List.ofFn x)++[false])++[true]).getD i false=_
    rw [List.getD_append _ _ _ _ (by simp : i.val<(List.ofFn x++[false]).length),
        List.getD_append _ _ _ _ (by simp)]
    simp
  · intro b
    cases b with
    | true =>
      refine ⟨n+1,by simp [p],?_⟩
      intro x
      change (((List.ofFn x)++[false])++[true]).getD (n+1) false=true
      rw [show n+1=(List.ofFn x++[false]).length by simp];simp
    | false =>
      refine ⟨n,by simp [p],?_⟩
      intro x
      change (((List.ofFn x)++[false])++[true]).getD n false=false
      rw [List.getD_append _ _ _ _ (by simp : n<(List.ofFn x++[false]).length)]
      simpa using (show (List.ofFn x++[false]).getD (List.ofFn x).length false=false from by simp)

theorem unroll {n k r : Nat} (T : Nat) (D : Nat→Fin k→Rule n)
    (initial : ∀i,(∃j : Fin n,D 0 i=fun x=>x j) ∨ (∃b : Bool,D 0 i=fun _=>b))
    (step : ∀t<T,∀i : Fin k,∃ (feed : Fin r→Fin k) (f : (Fin r→Bool)→Bool),
      ∀x,D (t+1) i x=f (fun j=>D t (feed j) x)) (o : Fin k) :
    HasCircuitSize n (D T o) (2+T*k*8^r) := by
  have all (j : Nat) (bound : j≤T) : ∃p : Net n,p.gates.length≤2+j*k*8^r ∧
      (∀b : Bool,has p (fun _=>b)) ∧ ∀i,has p (D j i) := by
    induction j with
    | zero =>
      obtain ⟨p,sz,raw,base⟩:=init (n:=n)
      refine ⟨p,by simp [sz],base,?_⟩
      intro i
      rcases initial i with ⟨a,e⟩|⟨b,e⟩
      · rw [e]; exact raw a
      · rw [e]; exact base b
    | succ j ih =>
      obtain ⟨p,sz,base,prev⟩:=ih (by omega)
      obtain ⟨q,cost,outputs⟩:=batch p (List.finRange k) (D (j+1)) (8^r) (by
        intro i _ u keeps
        obtain ⟨feed,f,sem⟩:=step j (by omega) i
        obtain ⟨v,cv,hv⟩:=truth r f u (fun j'=>D j (feed j')) (fun a=>keeps _ (prev _)) (fun b=>keeps _ (base b))
        refine ⟨v,cv,?_⟩
        rw [show D (j+1) i=fun x=>f (fun j'=>D j (feed j') x) from funext sem]
        exact hv)
      refine ⟨q,?_,fun b=>cost.1 _ (base b),fun i=>outputs i (by simp)⟩
      have h:=cost.2
      simp only [List.length_finRange] at h
      rw [Nat.succ_mul,Nat.add_mul]
      omega
  obtain ⟨p,sz,_,outs⟩:=all T le_rfl
  obtain ⟨w,_,ok⟩:=outs o
  refine ⟨⟨p.gates,w⟩,p.mono,sz,?_⟩
  exact ok

end PEqualNP.Outside.L_meta_171444_aux.LocalCircuit
namespace PEqualNP.Outside.L_meta_171444_aux.LocalCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev edges (n : ℕ) := n*(n-1)/2
noncomputable abbrev margin (n : ℕ) : ℝ := 1/(2:ℝ)^((n+5)^3)

def LocalWeak (A : (n : ℕ) → (Fin (edges n) → Bool) → ℝ) : Prop :=
  ∃ K r : ℕ, ∀ n (b : ℝ), ∃ (k T : ℕ) (o : Fin k) (D : ℕ → Fin k → Rule (edges n)),
    k≤(n+2)^K ∧ T≤(n+2)^K ∧
    (∀i,(∃j : Fin (edges n),D 0 i=fun x=>x j) ∨ (∃v : Bool,D 0 i=fun _=>v)) ∧
    (∀t<T,∀i : Fin k,∃ (feed : Fin r→Fin k) (f : (Fin r→Bool)→Bool),
      ∀x,D (t+1) i x=f (fun j=>D t (feed j) x)) ∧
    ∀x,(b+margin n≤A n x → D T o x=true) ∧ (A n x≤b-margin n → D T o x=false)

theorem physical_weak {A : (n : ℕ) → (Fin (edges n) → Bool) → ℝ} (h : LocalWeak A) :
    ∃ d : ℕ, ∀ n (b : ℝ), ∃ C : Circuit,
      FanInTwo C ∧ C.size≤(n+2)^d ∧ ∀ x : Fin (edges n) → Bool,
        (b+margin n≤A n x → C.eval (List.ofFn x)=true) ∧
        (A n x≤b-margin n → C.eval (List.ofFn x)=false) := by
  obtain ⟨K,r,h⟩:=h
  refine ⟨K+K+3*r+2,?_⟩
  intro n b
  obtain ⟨k,T,o,D,hk,hT,initial,step,verdict⟩:=h n b
  obtain ⟨C,leg,sz,ok⟩:=unroll T D initial step o
  refine ⟨C,leg,sz.trans ?_,?_⟩
  · have B : 8≤(n+2)^3 := Nat.pow_le_pow_left (show 2≤n+2 by omega) 3
    have E : 8^r≤(n+2)^(3*r) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left B r
    have bound := Nat.mul_le_mul (Nat.mul_le_mul hT hk) E
    rw [←pow_add,←pow_add] at bound
    have pos : 0<(n+2)^(K+K+3*r) := by positivity
    have hi : 4≤(n+2)^2 := Nat.pow_le_pow_left (show 2≤n+2 by omega) 2
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left ((n+2)^(K+K+3*r)) hi]
  · intro x
    rw [ok]
    exact verdict x

end PEqualNP.Outside.L_meta_171444_aux.LocalCircuit
