import PEqualNP.Outside.L_meta_971
namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def reads (D : Dag) (j w : Nat) : Prop := opA D j=w ∨ opB D j=w

theorem escape {n : Nat} {D : Dag} (hs : Strict n D) (x y : Fin n → Bool)
    (T : Nat → Prop) (raw : ∀ i : Fin n, ¬T i.val → x i=y i)
    (j : Nat) (same : val D x (n+j) = val D y (n+j))
    (w : Nat) (inner : n ≤ w) (bound : w<n+D.length) (diff : val D x w ≠ val D y w) :
    ∃ k < D.length, k ≠ j ∧ ∃ v, T v ∧ reads D k v := by
  classical
  by_contra none
  have agree (q : Nat) : q < n+D.length → (n ≤ q ∨ ¬T q) → val D x q = val D y q := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro lim side
      by_cases small : q<n
      · have away : ¬T q := side.resolve_left (by omega)
        simpa only [val_input D x q small,val_input D y q small] using raw ⟨q,small⟩ away
      · let k := q-n
        have qk : q=n+k := by dsimp [k]; omega
        have kl : k<D.length := by omega
        by_cases eq : k=j
        · simpa only [qk,eq] using same
        · have before := hs k kl
          have left : ¬T (opA D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inl rfl⟩
          have right : ¬T (opB D k) := fun bad => none ⟨k,kl,eq,_,bad,Or.inr rfl⟩
          have a := ih (opA D k) (by omega) (by omega) (Or.inr left)
          have b := ih (opB D k) (by omega) (by omega) (Or.inr right)
          rw [qk,val_gate hs _ k kl,val_gate hs _ k kl,a,b]
  exact diff (agree w bound (Or.inl inner))

def line (w : Nat) : Prop := 13≤w ∧ w<25
def points (i : Fin 25) : Bool := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
def touch (D : Dag) (j : Nat) : Prop := line (opA D j) ∨ line (opB D j)
theorem earlyTrue {D : Dag} (hs : Strict 25 D) (j : Nat)
    (early : ∀ k<j,¬touch D k) (small : j<D.length) :
    ∀ w<25+j,¬line w → val D points w=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw off
    by_cases inp : w<25
    · rw [val_input D points _ inp]
      have hh : w<13 := by unfold line at off; omega
      simp [points,hh]
    · let k := w-25
      have wk : w=25+k := by dsimp [k]; omega
      have kj : k<j := by omega
      have kl := kj.trans small
      have before := hs k kl
      have no := early k kj
      have a := ih (opA D k) (by omega) (by omega) (fun bad => no (Or.inl bad))
      have b := ih (opB D k) (by omega) (by omega) (fun bad => no (Or.inr bad))
      rw [wk,val_gate hs _ k kl,a,b]
      cases tag D k <;> rfl
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
namespace PEqualNP.Outside.L_meta_9737_aux.FirstReader
open PEqualNP.Outside.L_meta_971_aux
def Split (D : Dag) : Prop := ∃ v : Nat, line v ∧ ∃ j < D.length, reads D j v ∧
   (tag D j = true ∨ ∃ k < D.length,k ≠ j ∧ reads D k v)

theorem earliest {D : Dag} (live : StrictLive 25 D)
    (flip : ∀ v,line v → val D points (outW 25 D) ≠ val D (added v) (outW 25 D))
    (swap : ∀ u v,line u → line v → u ≠ v → ∃ x y : Fin 25 → Bool,
      (∀ i,i.val ≠ u → i.val ≠ v → x i=y i) ∧
      (∀ i,i.val=u → x i=true) ∧ (∀ i,i.val=v → y i=true) ∧
      val D x (outW 25 D) ≠ val D y (outW 25 D)) : Split D := by
  classical
  have hs := live.1
  have pos := List.length_pos_iff.mpr live.2.2
  have inner : 25 ≤ outW 25 D := by unfold outW; omega
  have bound : outW 25 D < 25+D.length := by unfold outW; omega
  have start : ∃ k, k<D.length ∧ touch D k := by
    have use := live.2.1 13 (by omega)
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D 13).card from use)
    obtain ⟨small,side⟩ := Finset.mem_filter.mp hk
    refine ⟨k,Finset.mem_range.mp small,?_⟩
    rcases side with a|b
    · exact Or.inl (a.symm ▸ (by unfold line; omega : line 13))
    · exact Or.inr (b.symm ▸ (by unfold line; omega : line 13))
  let j := Nat.find start
  obtain ⟨hj,hit⟩ := Nat.find_spec start
  change j<D.length at hj
  change touch D j at hit
  obtain ⟨ha,hb,diff⟩ := hs j hj
  have before (k : Nat) (hk : k<j) : ¬touch D k := fun hh =>
    Nat.find_min start hk ⟨hk.trans hj,hh⟩
  cases t : tag D j with
  | true =>
    rcases hit with a|b
    · exact ⟨_,a,j,hj,Or.inl rfl,Or.inl t⟩
    · exact ⟨_,b,j,hj,Or.inr rfl,Or.inl t⟩
  | false =>
    have one {v w : Nat} (hv : line v) (off : ¬line w) (hw : w<25+j)
        (read : reads D j v) (other : reads D j w) : Split D := by
      have on := earlyTrue hs j before hj w hw off
      have on' := val_mono hs points (added v) (fun i h => by simp [added,h]) w on
      have same : val D points (25+j)=val D (added v) (25+j) := by
        rw [val_gate hs _ j hj,val_gate hs _ j hj,t]
        rcases other with a|b
        · simp [a,on,on',gop]
        · simp [b,on,on',gop]
      have raw (i : Fin 25) (ne : i.val ≠ v) : points i = added v i := by simp [added,ne]
      obtain ⟨k,hk,ne,z,eq,r⟩ := escape hs points (added v) (fun i=>i=v) raw j same _ inner bound (flip v hv)
      subst z
      exact ⟨v,hv,j,hj,read,Or.inr ⟨k,hk,ne,r⟩⟩
    by_cases a : line (opA D j)
    · by_cases b : line (opB D j)
      · obtain ⟨x,y,raw,left,right,ne⟩ := swap _ _ a b diff
        have ex := (val_input D x _ a.2).trans (left ⟨_,a.2⟩ rfl)
        have ey := (val_input D y _ b.2).trans (right ⟨_,b.2⟩ rfl)
        have same : val D x (25+j)=val D y (25+j) := by
          rw [val_gate hs _ j hj,val_gate hs _ j hj,t,ex,ey]; simp [gop]
        obtain ⟨k,hk,d,z,(u|v),r⟩ := escape hs x y (fun i=>i=opA D j ∨ i=opB D j)
          (fun i h=>raw i (fun e=>h (Or.inl e)) (fun e=>h (Or.inr e))) j same _ inner bound ne
        · subst z; exact ⟨_,a,j,hj,Or.inl rfl,Or.inr ⟨k,hk,d,r⟩⟩
        · subst z; exact ⟨_,b,j,hj,Or.inr rfl,Or.inr ⟨k,hk,d,r⟩⟩
      · exact one a b hb (Or.inl rfl) (Or.inr rfl)
    · exact one (hit.resolve_left a) a ha (Or.inr rfl) (Or.inl rfl)
end PEqualNP.Outside.L_meta_9737_aux.FirstReader
namespace PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_971_aux
abbrev FunB (n : Nat) := (Fin n → Bool) → Bool
def Avail {n : Nat} (D : Dag) (f : FunB n) : Prop :=
  ∃ r : Ref, na_ok (n+D.length) r ∧ ∀ x, refVal (wl D (List.ofFn x)) r = f x

theorem raw {n : Nat} (D : Dag) (i : Fin n) : Avail D (fun x => x i) := by
  refine ⟨.inr i.val,?_,fun x => val_input D x _ i.isLt⟩
  change i.val < n+D.length
  omega
theorem literal {n : Nat} (D : Dag) (b : Bool) : Avail (n:=n) D (fun _ => b) :=
  ⟨.inl b,trivial,fun _=>rfl⟩

theorem carry {n : Nat} {D : Dag} {f : FunB n} (g : Bool × Nat × Nat) (h : Avail D f) :
    Avail (D++[g]) f := by
  obtain ⟨r,ok,ev⟩ := h
  refine ⟨r,na_ok_mono (by simp) r ok,?_⟩
  intro x
  change refVal (wl (D++[g]) (List.ofFn x)) r = _
  rw [wl_append]
  change refVal (wstep (wl D (List.ofFn x)) g) r = _
  have hlen : (wl D (List.ofFn x)).length = n+D.length := by simp only [wl_length,List.length_ofFn]
  rw [na_refVal_wstep _ _ _ (hlen.symm ▸ ok),ev]

theorem binary {n : Nat} {D : Dag} (hs : Strict n D) (t : Bool) {a b : FunB n}
    (ha : Avail D a) (hb : Avail D b) :
    ∃ D' : Dag, Strict n D' ∧ D'.length ≤ D.length+1 ∧
      (∀ f : FunB n, Avail D f → Avail D' f) ∧ Avail D' (fun x => gop t (a x) (b x)) := by
  obtain ⟨u,ou,eu⟩ := ha
  obtain ⟨v,ov,ev⟩ := hb
  cases h : na_comb t u v with
  | inl r =>
    refine ⟨D,hs,by omega,fun _ w=>w,r,na_comb_ok _ _ _ _ _ ou ov h,?_⟩
    intro x
    rw [na_comb_inl t _ u v r h,eu,ev]
  | inr ij =>
    obtain ⟨hu,hv,diff⟩ := na_comb_inr _ _ _ _ h
    subst u; subst v
    let g : Bool × Nat × Nat := (t,ij.1,ij.2)
    refine ⟨D++[g],na_strict_snoc hs _ _ _ ou ov diff,by simp,fun _ w => carry g w,
      .inr (n+D.length),?_,?_⟩
    · change n+D.length < n+(D++[g]).length
      simp
    · intro x
      change (wl (D++[g]) (List.ofFn x)).getD (n+D.length) false = _
      rw [wl_append]
      have hlen : (wl D (List.ofFn x)).length=n+D.length := by simp only [wl_length,List.length_ofFn]
      change (wstep (wl D (List.ofFn x)) g).getD (n+D.length) false = _
      rw [←hlen, wstep_getD_last]
      exact congrArg₂ (gop t) (eu x) (ev x)

def Cheap {n : Nat} (F : Nat → FunB n) (w : Nat) : Prop :=
  (∃ b : Bool, ∀ x,F w x=b) ∨ ∃ v < w, ∀ x,F w x=F v x

theorem vacant {n : Nat} {F : Nat → FunB n} {D : Dag} {w : Nat}
    (cost : Cheap F w) (past : ∀ v<w,Avail D (F v)) : Avail D (F w) := by
  rcases cost with ⟨b,eq⟩|⟨v,lt,eq⟩
  · rw [show F w = (fun _=>b) from funext eq]
    exact literal D b
  · rw [show F w = F v from funext eq]
    exact past v lt

theorem compile {n m : Nat} (F : Nat → FunB n) (D : Dag) (hs : Strict m D)
    (initial : ∀ w<m, Avail ([] : Dag) (F w)) (free : Finset Nat)
    (cheap : ∀ j∈free, Cheap F (m+j))
    (step : ∀ j<D.length,∀ x, F (m+j) x = gop (tag D j) (F (opA D j) x) (F (opB D j) x)) :
    ∀ k≤D.length, ∃ D' : Dag, Strict n D' ∧ D'.length + ((Finset.range k) ∩ free).card ≤ k ∧
      ∀ w<m+k, Avail D' (F w) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],by intro j hj; simp at hj,by simp,by simpa using initial⟩
  | succ k ih =>
    intro len
    have small : k < D.length := by omega
    obtain ⟨P,ps,paid,past⟩ := ih (by omega)
    by_cases special : k∈free
    · have now := vacant (cheap k special) past
      refine ⟨P,ps,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = insert k (Finset.range k ∩ free) := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range,Finset.mem_insert]
          constructor
          · rintro ⟨hi,mem⟩
            by_cases eq : i=k
            · exact Or.inl eq
            · exact Or.inr ⟨by omega,mem⟩
          · rintro (rfl|⟨hi,mem⟩)
            · exact ⟨by omega,special⟩
            · exact ⟨by omega,mem⟩
        rw [stepSet,Finset.card_insert_of_notMem (by simp)]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w; exact now
        · exact past w (by omega)
    · obtain ⟨a,b,-⟩ := hs k small
      obtain ⟨Q,qs,fee,keep,on⟩ := binary ps (tag D k) (past _ a) (past _ b)
      refine ⟨Q,qs,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = Finset.range k ∩ free := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range]
          constructor
          · rintro ⟨hi,mem⟩
            have ne : i≠k := fun eq => special (eq ▸ mem)
            exact ⟨by omega,mem⟩
          · rintro ⟨hi,mem⟩
            exact ⟨by omega,mem⟩
        rw [stepSet]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w
          rw [show F (m+k) = _ from funext (step k small)]
          exact on
        · exact keep _ (past w (by omega))
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}
def Essential {n : Nat} (f : FunB n) :=
  ∀ i : Fin n,∃ x y : Fin n → Bool,(∀ k,k≠i → x k=y k) ∧ f x≠f y

theorem realize {n : Nat} (mn : 2 ≤ n) {D : Dag} (hs : Strict n D)
    (f : FunB n) (ess : Essential f) (here : Avail D f) :
    ∃ Q : Dag, StrictLive n Q ∧ Q.length ≤ D.length ∧ ∀ x, val Q x (outW n Q)=f x := by
  obtain ⟨r,ok,ev⟩ := here
  cases r with
  | inl b =>
    obtain ⟨x,y,-,ne⟩ := ess ⟨0,by omega⟩
    exact False.elim (ne ((ev x).symm.trans (ev y)))
  | inr w =>
    have small : w < n+D.length := ok
    change ∀ x,val D x w=f x at ev
    by_cases h : w<n
    · let j : Fin n := if w=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have different : (⟨w,h⟩ : Fin n) ≠ j := by
        intro eq
        have eqv := congrArg Fin.val eq
        by_cases z : w=0 <;> simp [j,z] at eqv <;> omega
      obtain ⟨x,y,fix,ne⟩ := ess j
      apply False.elim
      apply ne
      rw [←ev x,←ev y,val_input D x w h,val_input D y w h]
      exact fix _ different
    · let k := w-n+1
      have le : k ≤ D.length := by dsimp [k]; omega
      have len : (D.take k).length=k := by rw [List.length_take]; omega
      have last : outW n (D.take k)=w := by unfold outW; rw [len]; dsimp [k]; omega
      have ne : D.take k≠[] := by
        intro eq
        rw [eq] at len
        simp [k] at len
      obtain ⟨Q,sq,price,correct⟩ := na_live_aux f ess _ (D.take k) len
        (na_strict_take hs k) ne (fun x => by
          rw [last,val_take D x k w (by dsimp [k]; omega) le,ev])
      exact ⟨Q,sq,price.trans le,correct⟩

structure Board where
  n : Nat
  eval : FunB n
def Admissible (b : Board) := 2 ≤ b.n ∧ Essential b.eval
abbrev Atom (n : Nat) := Bool ⊕ Fin n
abbrev Term (n : Nat) := Atom n × Atom n
def evalAtom (x : Fin n→Bool) : Atom n → Bool
  | .inl b => b
  | .inr i => x i
def holds (x : Fin n→Bool) (t : Term n) := evalAtom x t.1=true ∧ evalAtom x t.2=true
def active (K : List (Term n)) (x : Fin n→Bool) : Prop := ∃ t∈K,holds x t
def ev (K : List (Term n)) (x : Fin n→Bool) :=
  K.any fun t=>evalAtom x t.1 && evalAtom x t.2
theorem ev_true (K : List (Term n)) (x : Fin n→Bool) : ev K x=true ↔ active K x := by
  simp only [ev,List.any_eq_true,Bool.and_eq_true_iff,active,holds]
def subsTerm (p q : Term n) : Bool :=
  (p.1 == Sum.inl false) || (p.2 == Sum.inl false) ||
    [q.1,q.2].all (fun a=> (a == Sum.inl true) || (a == p.1) || (a == p.2))
theorem subHolds {p q : Term n} (h : subsTerm p q=true) {x : Fin n→Bool} (on : holds x p) :
    holds x q := by
  unfold subsTerm at h
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff] at h
  rcases h with ((e|e)|⟨a,b⟩)
  · have z := on.1; rw [e] at z; contradiction
  · have z := on.2; rw [e] at z; contradiction
  · have f (i : Atom n) (hi : (i=Sum.inl true ∨ i=p.1) ∨ i=p.2) : evalAtom x i=true := by
      rcases hi with ((a|b)|c)
      · subst i; rfl
      · rw [b]; exact on.1
      · rw [c]; exact on.2
    exact ⟨f _ a,f _ b⟩

def contains (K J : List (Term n)) := K.all (fun t=> J.any (fun q=>subsTerm t q))
theorem implies {K J : List (Term n)} (c : contains K J=true) (x : Fin n→Bool)
    (h : active K x) : active J x := by
  obtain ⟨t,mem,on⟩ := h
  obtain ⟨q,inq,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp c _ mem)
  exact ⟨q,inq,subHolds sub on⟩
def onChart (P : Fin m → Atom n) : Atom m → Atom n
  | .inl b => .inl b
  | .inr i => P i
def chartList (K : List (Term m)) (P : Fin m → Atom n) :=
  K.map fun t=>(onChart P t.1,onChart P t.2)
def plug (P : Fin m → Atom n) (x : Fin n→Bool) (i : Fin m) := evalAtom x (P i)
theorem evalPlug (P : Fin m → Atom n) (x : Fin n→Bool) (a : Atom m) :
    evalAtom (plug P x) a=evalAtom x (onChart P a) := by cases a <;> rfl
theorem plugList (K : List (Term m)) (P : Fin m → Atom n) (x : Fin n→Bool) :
    ev K (plug P x)=ev (chartList K P) x := by
  induction K with
  | nil => rfl
  | cons a tail ih =>
    change (evalAtom (plug P x) a.1 && evalAtom (plug P x) a.2 || ev tail (plug P x)) = _
    rw [evalPlug,evalPlug,ih]
    rfl
theorem semanticChart {K : List (Term m)} {J : List (Term n)} (P : Fin m → Atom n)
    (a : contains (chartList K P) J=true) (b : contains J (chartList K P)=true) (x) :
    ev K (plug P x)=ev J x := by
  rw [plugList,Bool.eq_iff_iff]
  exact (ev_true _ _).trans (Iff.trans ⟨implies a x,implies b x⟩ (ev_true _ _).symm)
theorem plugRaw (P : Fin m → Atom n) (i : Fin m) : Avail ([] : Dag) (fun x=>plug P x i) := by
  cases e : P i with
  | inl b => simpa only [plug,e,evalAtom] using (literal (n:=n) [] b)
  | inr v => simpa only [plug,e,evalAtom] using (raw [] v)

def termBoard (K : List (Term n)) : Board := ⟨n,ev K⟩
/-- A private positive pair containing each input certifies essentiality for the whole DNF. -/
theorem termGood (K : List (Term n)) (hn : 2≤n) (w : Fin n→Fin n)
    (contrast : ∀ i : Fin n, ev K (fun j=>decide (j=i ∨ j=w i)) ≠
      ev K (fun j=>decide (j=w i ∧ j≠i))) : Admissible (termBoard K) := by
  refine ⟨hn,?_⟩
  intro i
  refine ⟨_,_,?_,contrast i⟩
  intro k ne
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro (eq|eq)
    · exact False.elim (ne eq)
    · exact ⟨eq,ne⟩
  · intro h
    exact Or.inr h.1
namespace ActualCharts
def mainList : List (Term 24) := [((.inr 0),(.inr 15)),((.inr 0),(.inr 21)),((.inr 0),(.inr 23)),((.inr 1),(.inr 16)),((.inr 1),(.inr 22)),((.inr 2),(.inr 13)),((.inr 2),(.inr 17)),((.inr 2),(.inr 23)),((.inr 3),(.inr 13)),((.inr 3),(.inr 14)),((.inr 3),(.inr 18)),((.inr 4),(.inr 14)),((.inr 4),(.inr 15)),((.inr 4),(.inr 19)),((.inr 5),(.inr 13)),((.inr 5),(.inr 15)),((.inr 5),(.inr 16)),((.inr 5),(.inr 20)),((.inr 6),(.inr 14)),((.inr 6),(.inr 16)),((.inr 6),(.inr 17)),((.inr 6),(.inr 21)),((.inr 7),(.inr 15)),((.inr 7),(.inr 17)),((.inr 7),(.inr 18)),((.inr 7),(.inr 22)),((.inr 8),(.inr 16)),((.inr 8),(.inr 18)),((.inr 8),(.inr 19)),((.inr 8),(.inr 23)),((.inr 9),(.inr 17)),((.inr 9),(.inr 19)),((.inr 9),(.inr 20)),((.inr 10),(.inr 18)),((.inr 10),(.inr 20)),((.inr 10),(.inr 21)),((.inr 11),(.inr 13)),((.inr 11),(.inr 19)),((.inr 11),(.inr 21)),((.inr 11),(.inr 22)),((.inr 12),(.inr 14)),((.inr 12),(.inr 20)),((.inr 12),(.inr 22)),((.inr 12),(.inr 23))]

end ActualCharts
end PEqualNP.Outside.L_meta_9792.Rebate
namespace PEqualNP.Outside.L_meta_9737_aux.TwoDelete
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.Rebate
def reads (D : Dag) (j w : Nat) : Prop := opA D j = w ∨ opB D j = w
theorem twoFree {m n : Nat} {D : Dag} (live : StrictLive m D)
    (chart : (Fin n → Bool) → Fin m → Bool) (p : Fin m) (off : ∀x,chart x p=false)
    (ins : ∀ i : Fin m, Avail ([] : Dag) (fun x=>chart x i))
    (nonzero : ∃x,val D (chart x) (outW m D)=true)
    (j : Nat) (hj : j<D.length) (use : reads D j p.val)
    (split : tag D j = true ∨ ∃ k < D.length,k≠j ∧ reads D k p.val) :
    ∃ Q : Dag, Strict n Q ∧ Q.length+2≤D.length ∧
      Avail Q (fun x=>val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cut {k w : Nat} (hk : k<D.length) (s : reads D k w) (zero : ∀x,F w x=false) :
      Cheap F (m+k) := by
    obtain ⟨a,b,-⟩ := live.1 k hk
    rcases s with left|right
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st k hk,t,left,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,left,zero]; simp⟩
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st k hk,t,right,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,right,zero]; simp⟩
  have cj := cut hj use e
  have second : ∃ k < D.length,k≠j ∧ Cheap F (m+k) := by
    rcases split with t|⟨k,hk,ne,r⟩
    · have zero (x) : F (m+j) x=false := by
        rw [st j hj,t]; rcases use with a|b
        · simp [a,e,gop]
        · simp [b,e,gop]
      have inside : m+j < outW m D := by
        have le : m+j ≤ outW m D := by unfold outW; omega
        by_contra! no
        have eq : m+j=outW m D := by omega
        obtain ⟨x,on⟩ := nonzero
        have z := zero x
        change val D (chart x) (m+j)=false at z
        rw [eq,on] at z
        contradiction
      have more := live.2.1 (m+j) (by unfold outW at inside; omega)
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D (m+j)).card from more)
      obtain ⟨lim,r⟩ := Finset.mem_filter.mp hk
      have kl := Finset.mem_range.mp lim
      have ne : k≠j := by
        intro eq; subst k
        obtain ⟨a,b,-⟩ := live.1 j hj
        rcases r with e|e <;> omega
      exact ⟨k,kl,ne,cut kl r zero⟩
    · exact ⟨k,hk,ne,cut hk r e⟩
  obtain ⟨k,hk,ne,ck⟩ := second
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j,k} (by
    intro l mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h
    · simpa only [h] using cj
    · simpa only [h] using ck) st D.length le_rfl
  have incl : ({j,k} : Finset Nat) ⊆ Finset.range D.length := by
    intro z h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_range.mpr hj
    · exact Finset.mem_range.mpr hk
  rw [Finset.inter_eq_right.mpr incl,Finset.card_pair (Ne.symm ne)] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩
end PEqualNP.Outside.L_meta_9737_aux.TwoDelete
namespace PEqualNP.Outside.L_meta_9737_aux.Charts45
open PEqualNP.Outside.L_meta_9792.Rebate PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def K : List (Term 25) := [(.inr 0,.inr 16),(.inr 0,.inr 22),(.inr 0,.inr 24),(.inr 1,.inr 13),(.inr 1,.inr 17),(.inr 1,.inr 23),(.inr 2,.inr 13),(.inr 2,.inr 14),(.inr 2,.inr 18),(.inr 2,.inr 24),(.inr 3,.inr 14),(.inr 3,.inr 15),(.inr 3,.inr 19),(.inr 4,.inr 13),(.inr 4,.inr 15),(.inr 4,.inr 16),(.inr 4,.inr 20),(.inr 5,.inr 14),(.inr 5,.inr 16),(.inr 5,.inr 17),(.inr 5,.inr 21),(.inr 6,.inr 15),(.inr 6,.inr 17),(.inr 6,.inr 18),(.inr 6,.inr 22),(.inr 7,.inr 16),(.inr 7,.inr 18),(.inr 7,.inr 19),(.inr 7,.inr 23),(.inr 8,.inr 17),(.inr 8,.inr 19),(.inr 8,.inr 20),(.inr 8,.inr 24),(.inr 9,.inr 18),(.inr 9,.inr 20),(.inr 9,.inr 21),(.inr 10,.inr 13),(.inr 10,.inr 19),(.inr 10,.inr 21),(.inr 10,.inr 22),(.inr 11,.inr 14),(.inr 11,.inr 20),(.inr 11,.inr 22),(.inr 11,.inr 23),(.inr 12,.inr 15),(.inr 12,.inr 21),(.inr 12,.inr 23),(.inr 12,.inr 24)]
def maps : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,25,13,14,15,16,17,18,19,20,21,22,23],#[9,0,4,1,5,10,6,12,11,3,7,2,8,15,25,16,20,21,14,22,13,18,17,23,19],#[9,0,7,1,4,11,10,8,6,3,5,12,2,15,22,25,19,21,18,16,14,13,20,23,17],#[1,0,7,3,4,10,6,2,11,9,5,8,12,15,18,14,25,21,17,13,19,20,16,23,22],#[0,1,12,3,7,4,10,5,2,9,11,6,8,22,14,18,15,25,20,13,17,19,21,16,23],#[3,0,4,9,5,11,10,2,6,1,7,8,12,15,19,20,13,21,25,17,16,22,18,23,14],#[9,0,5,1,7,6,11,2,10,3,4,8,12,15,16,22,17,21,13,25,18,14,19,23,20],#[3,0,7,9,4,6,11,12,10,1,5,2,8,15,17,19,14,21,22,20,25,16,13,23,18],#[3,0,5,9,7,10,6,8,11,1,4,12,2,15,20,17,18,21,16,19,22,25,14,23,13],#[1,0,5,3,7,11,10,12,6,9,4,2,8,15,13,18,22,21,20,14,17,19,25,23,16],#[0,1,8,3,5,7,11,4,12,9,6,10,2,16,18,13,15,22,19,14,20,17,21,25,23],#[1,0,4,3,5,6,11,8,10,9,7,12,2,15,14,13,16,21,19,18,20,17,22,23,25]]
def deck (r : Fin 12) (v : Fin 25) : Atom 24 :=
  let a := (maps[r.val]!)[v.val]!
  if h : a<24 then .inr ⟨a,h⟩ else .inl false
def idLine (r : Fin 12) : Fin 25 := ⟨13+r.val,by have := r.isLt;omega⟩
theorem pin : ∀ r : Fin 12, deck r (idLine r) = .inl false := by decide +kernel
theorem forward0 : contains (chartList K (deck 0)) mainList = true := by decide +kernel
theorem backward0 : contains mainList (chartList K (deck 0)) = true := by decide +kernel
theorem forward1 : contains (chartList K (deck 1)) mainList = true := by decide +kernel
theorem backward1 : contains mainList (chartList K (deck 1)) = true := by decide +kernel
theorem forward2 : contains (chartList K (deck 2)) mainList = true := by decide +kernel
theorem backward2 : contains mainList (chartList K (deck 2)) = true := by decide +kernel
theorem forward3 : contains (chartList K (deck 3)) mainList = true := by decide +kernel
theorem backward3 : contains mainList (chartList K (deck 3)) = true := by decide +kernel
theorem forward4 : contains (chartList K (deck 4)) mainList = true := by decide +kernel
theorem backward4 : contains mainList (chartList K (deck 4)) = true := by decide +kernel
theorem forward5 : contains (chartList K (deck 5)) mainList = true := by decide +kernel
theorem backward5 : contains mainList (chartList K (deck 5)) = true := by decide +kernel
theorem forward6 : contains (chartList K (deck 6)) mainList = true := by decide +kernel
theorem backward6 : contains mainList (chartList K (deck 6)) = true := by decide +kernel
theorem forward7 : contains (chartList K (deck 7)) mainList = true := by decide +kernel
theorem backward7 : contains mainList (chartList K (deck 7)) = true := by decide +kernel
theorem forward8 : contains (chartList K (deck 8)) mainList = true := by decide +kernel
theorem backward8 : contains mainList (chartList K (deck 8)) = true := by decide +kernel
theorem forward9 : contains (chartList K (deck 9)) mainList = true := by decide +kernel
theorem backward9 : contains mainList (chartList K (deck 9)) = true := by decide +kernel
theorem forward10 : contains (chartList K (deck 10)) mainList = true := by decide +kernel
theorem backward10 : contains mainList (chartList K (deck 10)) = true := by decide +kernel
theorem forward11 : contains (chartList K (deck 11)) mainList = true := by decide +kernel
theorem backward11 : contains mainList (chartList K (deck 11)) = true := by decide +kernel
theorem forward (i : Fin 12) : contains (chartList K (deck i)) mainList = true := by
  fin_cases i <;> first
    | exact forward0
    | exact forward1
    | exact forward2
    | exact forward3
    | exact forward4
    | exact forward5
    | exact forward6
    | exact forward7
    | exact forward8
    | exact forward9
    | exact forward10
    | exact forward11
theorem backward (i : Fin 12) : contains mainList (chartList K (deck i)) = true := by
  fin_cases i <;> first
    | exact backward0
    | exact backward1
    | exact backward2
    | exact backward3
    | exact backward4
    | exact backward5
    | exact backward6
    | exact backward7
    | exact backward8
    | exact backward9
    | exact backward10
    | exact backward11
theorem equalOn (r : Fin 12) (x : Fin 24→Bool) : ev K (plug (deck r) x)=ev mainList x :=
  semanticChart (deck r) (forward r) (backward r) x
def points (i : Fin 25) := decide (i.val<13)
def added (v : Nat) (i : Fin 25) := points i || decide (i.val=v)
theorem flip : ∀ r : Fin 12, ev K points ≠ ev K (added (idLine r).val) := by decide +kernel
def dyad (v p : Nat) (i : Fin 25) := decide (i.val=v ∨ i.val=p)
def witness : Array (Array Nat) := #[#[0,1,1,1,2,1,1,1,1,1,2,1],#[3,0,2,2,2,3,2,2,2,2,2,3],#[3,4,0,3,3,3,4,3,3,3,3,3],#[0,0,0,0,0,0,0,0,0,4,0,4],#[5,1,1,1,0,1,1,1,1,1,5,1],#[6,6,2,2,2,0,2,2,2,2,2,6],#[3,7,7,3,3,3,0,3,3,3,3,3],#[8,4,8,8,4,4,4,0,4,4,4,4],#[5,9,5,9,9,5,5,5,0,5,5,5],#[0,0,0,6,0,0,0,0,0,0,0,6],#[7,1,1,1,7,1,1,1,1,1,0,1],#[0,0,0,2,0,0,0,0,0,2,0,0]]
def pick (u v : Fin 12) := (witness[u.val]!)[v.val]!
theorem swap : ∀ u v : Fin 12,u≠v → ev K (dyad (idLine u).val (pick u v)) ≠
    ev K (dyad (idLine v).val (pick u v)) := by decide +kernel
theorem minorOn : ev mainList (fun _=>true)=true := by decide +kernel
def minorMate (i : Fin 24) : Fin 24 := (#[15,16,13,13,14,13,14,15,16,17,18,13,14,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 24))[i.val]!
theorem minorSensitive : ∀ i : Fin 24, ev mainList (fun j=>decide (j=i ∨ j=minorMate i)) ≠ ev mainList (fun j=>decide (j=minorMate i ∧ j≠i)) := by decide +kernel
def mainMate (i : Fin 25) : Fin 25 := (#[16,13,13,14,13,14,15,16,17,18,13,14,15,1,2,3,0,1,2,3,4,5,0,1,0] : Array (Fin 25))[i.val]!
theorem mainSensitive : ∀ i : Fin 25, ev K (fun j=>decide (j=i ∨ j=mainMate i)) ≠ ev K (fun j=>decide (j=mainMate i ∧ j≠i)) := by decide +kernel
end PEqualNP.Outside.L_meta_9737_aux.Charts45
namespace PEqualNP.Outside.L_meta_9737_aux.Board45
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_9792.Rebate.ActualCharts
open Charts45
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def slot (v : Nat) (l : FirstReader.line v) : Fin 12 :=
  ⟨v-13,by obtain ⟨a,b⟩ := l; omega⟩
theorem slot_id (v : Nat) (l : FirstReader.line v) : (idLine (slot v l)).val=v := by
  obtain ⟨a,b⟩ := l
  change 13+(v-13)=v
  omega

def MinorHard (L : Nat) : Prop := ∀ (Q : Dag), StrictLive 24 Q → (∀x,val Q x (outW 24 Q)=ev mainList x) → L ≤ Q.length

theorem dagTransfer {L : Nat} (donor : MinorHard L) {D : Dag} (live : StrictLive 25 D) (correct : ∀x,val D x (outW 25 D)=ev K x) :
    L + 2 ≤ D.length := by
  have flipv (v : Nat) (l : FirstReader.line v) :
      val D FirstReader.points (outW 25 D) ≠ val D (FirstReader.added v) (outW 25 D) := by
    rw [correct,correct]
    change ev K Charts45.points ≠ ev K (Charts45.added v)
    simpa only [slot_id] using Charts45.flip (slot v l)
  have swaps (u v : Nat) (a : FirstReader.line u) (b : FirstReader.line v) (ne : u≠v) :
      ∃ x y : Fin 25→Bool,(∀i,i.val≠u → i.val≠v → x i=y i) ∧
      (∀i,i.val=u → x i=true) ∧ (∀i,i.val=v → y i=true) ∧
      val D x (outW 25 D) ≠ val D y (outW 25 D) := by
    let i := slot u a
    let j := slot v b
    have si : (idLine i).val=u := slot_id _ _
    have sj : (idLine j).val=v := slot_id _ _
    have diff : i≠j := by intro eq; apply ne; rw [←si,←sj,eq]
    let p := pick i j
    refine ⟨dyad u p,dyad v p,?_,?_,?_,?_⟩
    · intro z du dv; simp [dyad,du,dv]
    · intro z eq; simp [dyad,eq]
    · intro z eq; simp [dyad,eq]
    · rw [correct,correct]; simpa only [si,sj] using Charts45.swap i j diff
  obtain ⟨v,l,j,hj,use,split⟩ := FirstReader.earliest live flipv swaps
  let r := slot v l
  have vr : (idLine r).val=v := slot_id _ _
  have chart (x) : val D (plug (deck r) x) (outW 25 D)=ev mainList x :=
    (correct _).trans (equalOn r x)
  have on : ∃x,val D (plug (deck r) x) (outW 25 D)=true :=
    ⟨fun _=>true,(chart _).trans minorOn⟩
  have ruse : TwoDelete.reads D j (idLine r).val := by simpa only [vr,FirstReader.reads,TwoDelete.reads] using use
  have rs : tag D j=true ∨ ∃ k<D.length,k≠j ∧ TwoDelete.reads D k (idLine r).val := by simpa only [vr,FirstReader.reads,TwoDelete.reads] using split
  obtain ⟨Q,sq,price,avail⟩ := TwoDelete.twoFree live (plug (deck r)) (idLine r)
    (fun x=>by simp [plug,pin,evalAtom]) (plugRaw (deck r)) on j hj ruse rs
  have fixed : (fun x=>val D (plug (deck r) x) (outW 25 D))=ev mainList := funext chart
  rw [fixed] at avail
  have ad := termGood mainList (by decide) minorMate minorSensitive
  obtain ⟨R,lr,len,sem⟩ := realize (n:=24) (by decide) sq (ev mainList) ad.2 avail
  have := donor R lr sem
  omega

theorem physicalTransfer {L : Nat} (donor : MinorHard L) (C : Circuit) (hm : Monotone2 C)
    (correct : ∀ x : Fin 25→Bool,C.eval (List.ofFn x)=ev K x) : L + 2 ≤ C.size := by
  have ad : Essential (ev K) := (termGood K (by decide) mainMate mainSensitive).2
  have ht : ev K (fun _=>true)=true := by decide +kernel
  have hf : ev K (fun _=>false)=false := by decide +kernel
  have solo : ∀ i : Fin 25, ev K (fun k=>decide (k=i))=false := by decide +kernel
  obtain ⟨D,ld,n,eq⟩ := normalize_strictLive (n:=25) C hm
    (by intro b; cases b with
        | false => exact ⟨fun _=>true,by rw [correct,ht]; decide⟩
        | true => exact ⟨fun _=>false,by rw [correct,hf]; decide⟩)
    (by intro i; exact ⟨fun k=>decide (k=i),by rw [correct,solo]; simp⟩)
    (by intro i; obtain ⟨x,y,agree,ne⟩ := ad i
        exact ⟨x,y,agree,by rw [correct x,correct y]; exact ne⟩)
  exact (dagTransfer donor ld (fun x=>(eq x).trans (correct x))).trans n
end PEqualNP.Outside.L_meta_9737_aux.Board45
namespace PEqualNP.Outside.L_meta_9737_aux.Board45
open PEqualNP.Outside.L_meta_9792.Rebate Charts45
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def listed : List (Nat × Nat) := [(0, 16), (0, 22), (0, 24), (1, 13), (1, 17), (1, 23), (2, 13), (2, 14), (2, 18), (2, 24), (3, 14), (3, 15), (3, 19), (4, 13), (4, 15), (4, 16), (4, 20), (5, 14), (5, 16), (5, 17), (5, 21), (6, 15), (6, 17), (6, 18), (6, 22), (7, 16), (7, 18), (7, 19), (7, 23), (8, 17), (8, 19), (8, 20), (8, 24), (9, 18), (9, 20), (9, 21), (10, 13), (10, 19), (10, 21), (10, 22), (11, 14), (11, 20), (11, 22), (11, 23), (12, 15), (12, 21), (12, 23), (12, 24)]
def pairs25 : List (Fin 25 × Fin 25) := [(0, 16), (0, 22), (0, 24), (1, 13), (1, 17), (1, 23), (2, 13), (2, 14), (2, 18), (2, 24), (3, 14), (3, 15), (3, 19), (4, 13), (4, 15), (4, 16), (4, 20), (5, 14), (5, 16), (5, 17), (5, 21), (6, 15), (6, 17), (6, 18), (6, 22), (7, 16), (7, 18), (7, 19), (7, 23), (8, 17), (8, 19), (8, 20), (8, 24), (9, 18), (9, 20), (9, 21), (10, 13), (10, 19), (10, 21), (10, 22), (11, 14), (11, 20), (11, 22), (11, 23), (12, 15), (12, 21), (12, 23), (12, 24)]
theorem pairsNat : pairs25.map (fun t=>(t.1.val,t.2.val))=listed := rfl
theorem terms25 : pairs25.map (fun t=>((.inr t.1,.inr t.2) : Term 25)) = K := rfl
theorem postedEdges (x : Fin 25→Bool) : ev K x=true ↔
    ∃u v : Fin 25,(u.val,v.val)∈listed ∧ x u=true ∧ x v=true := by
  rw [←terms25,ev,List.any_eq_true]
  constructor
  · rintro ⟨t,m,on⟩
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp m
    rw [←pairsNat]
    refine ⟨u,v,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    exact Bool.and_eq_true_iff.mp on
  · rintro ⟨u,v,m,hu,hv⟩
    rw [←pairsNat] at m
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp m
    have ea : a=u := Fin.ext (congrArg Prod.fst eq)
    have eb : b=v := Fin.ext (congrArg Prod.snd eq)
    subst u; subst v
    refine ⟨(.inr a,.inr b),List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    change (x a && x b) = true
    simp [hu,hv]
theorem officialTransfer {L : Nat} (donor : MinorHard L) (C : Circuit) (hm : Monotone2 C) (correct : ∀ x : Fin 25 → Bool,
    C.eval (List.ofFn x)=true ↔ ∃u v : Fin 25,(u.val,v.val)∈listed ∧ x u=true ∧ x v=true) :
    L + 2 ≤ C.size :=
  physicalTransfer donor C hm (fun x=>Bool.eq_iff_iff.mpr ((correct x).trans (postedEdges x).symm))
end PEqualNP.Outside.L_meta_9737_aux.Board45
