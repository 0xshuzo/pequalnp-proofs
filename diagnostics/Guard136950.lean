import PEqualNP.Defs
namespace PEqualNP.Outside.Guard136950
open PEqualNP.MetaComplexity
-- Gate elimination adapted from the upstream Shannon module,Apache-2.0.
section ShannonModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
def Z5A (gs:List Gate) (w:List Bool):List Bool:=
  gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
theorem Z5B (gs gs' :List Gate) (w:List Bool):
    Z5A (gs ++ gs') w=Z5A gs' (Z5A gs w):=by
  simp [Z5A,List.foldl_append]
theorem Z5C (gs:List Gate): ∀ w:List Bool,
    ∃ t:List Bool,Z5A gs w=w ++ t /\ t.length=gs.length:=by
  induction gs with
  | nil=>intro w;exact ⟨[],by simp [Z5A],rfl⟩
  | cons g gs ih=>
    intro w
    obtain ⟨t,ht,hl⟩:=ih (w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=>w.getD i false)::t, ?_,by simp [hl]⟩
    have:Z5A (g::gs) w
        =Z5A gs (w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
    rw [this,ht];simp
theorem Z5j (gs:List Gate) (w:List Bool):
    (Z5A gs w).length=w.length + gs.length:=by
  obtain ⟨t,ht,hl⟩:=Z5C gs w
  rw [ht];simp [hl]
theorem Z5f (gs:List Gate) (w:List Bool) (i:ℕ) (h:i<w.length):
    (Z5A gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩:=Z5C gs w
  rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} :Set GateOp) /\ g.inputs.length<=2
end Helpers
end ShannonModule
-- Gate elimination adapted from the upstream Support module,Apache-2.0.
section SupportModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
variable {n:ℕ}
theorem Z5e {α:Type} (L:List α) (S d:α) (j:ℕ) (h:j≠L.length):
    (L ++ [S]).getD j d=L.getD j d:=by
  by_cases hj:j<L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
theorem Z5c {α:Type} (L:List α) (S d:α):(L ++ [S]).getD L.length d=S:=by
  simp
def Z5b (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n):=
  (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
theorem mem_foldr_union (l:List ℕ) (F:ℕ->Finset (Fin n)) (i:Fin n):
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=>simp
  | cons b l ih=>simp [ih]
theorem Z5k (L:List (Finset (Fin n))) (g:Gate) (i:Fin n):
    i ∈ Z5b L g↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _
def Z5t (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)):=
  gs.foldl (fun L g=>L ++ [Z5b L g]) L
def Z5h (n:ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=> {i}
def Agree (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w' :List Bool):Prop:=
  L.length=w.length /\ w.length=w'.length /\
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
theorem Z51 (x y:Fin n->Bool) (gs:List Gate):
    ∀ (L:List (Finset (Fin n))) (w w' :List Bool),Agree x y L w w' ->
      Agree x y (Z5t gs L) (Z5A gs w) (Z5A gs w'):=by
  induction gs with
  | nil=>intro L w w' h;exact h
  | cons g gs ih=>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:=h
    apply ih (L ++ [Z5b L g])
      (w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i=>w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2], ?_⟩
    intro j hj
    by_cases hjl:j=L.length
    · subst hjl
      rw [Z5c] at hj
      rw [h1,Z5c,h2,Z5c]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi=>hj i ((Z5k L g i).2 ⟨a,ha,hi⟩))
    · rw [Z5e _ _ _ _ hjl] at hj
      rw [Z5e _ _ _ _ (by omega),Z5e _ _ _ _ (by omega)]
      exact h3 j hj
theorem Z50 (x y:Fin n->Bool):
    Agree x y (Z5h n) (List.ofFn x) (List.ofFn y):=by
  refine ⟨by simp [Z5h],by simp, ?_⟩
  intro j hj
  by_cases hjn:j<n
  · have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [Z5h,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
end Helpers
end SupportModule
-- Gate elimination adapted from the upstream Elim module,Apache-2.0.
section ElimModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
def NOk (g:Gate):Prop:=Ok g /\ (g.op=GateOp.not->g.inputs.length<=1)
inductive Stat:Type
  | const (c:Bool)
  | wire (j:ℕ)
def Stat.val (w:List Bool):Stat->Bool
  | Stat.const c=>c
  | Stat.wire j=>w.getD j false
def Stat.Valid (m:ℕ):Stat->Prop
  | Stat.const _=>True
  | Stat.wire j=>j<m
def simpNot (m:ℕ):List Stat->Option Gate × Stat
  | []=>(none,Stat.const true)
  | Stat.const c::_=>(none,Stat.const (!c))
  | Stat.wire j::_=>(some ⟨GateOp.not,[j]⟩,Stat.wire m)
def simpAnd (m:ℕ):List Stat->Option Gate × Stat
  | []=>(none,Stat.const true)
  | [Stat.const c]=>(none,Stat.const c)
  | [Stat.wire j]=>(none,Stat.wire j)
  | [Stat.const c,Stat.const d]=>(none,Stat.const (c && d))
  | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.and,[j,k]⟩,Stat.wire m)
  | _=>(none,Stat.const false)
def simpOr (m:ℕ):List Stat->Option Gate × Stat
  | []=>(none,Stat.const false)
  | [Stat.const c]=>(none,Stat.const c)
  | [Stat.wire j]=>(none,Stat.wire j)
  | [Stat.const c,Stat.const d]=>(none,Stat.const (c || d))
  | [Stat.const c,Stat.wire j]=>(none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.const c]=>(none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.wire k]=>(some ⟨GateOp.or,[j,k]⟩,Stat.wire m)
  | _=>(none,Stat.const false)
def simplify (op:GateOp) (m:ℕ) (ins:List Stat):Option Gate × Stat:=
  match op with
  | GateOp.and=>simpAnd m ins
  | GateOp.or=>simpOr m ins
  | GateOp.not=>simpNot m ins
  | _=>(none,Stat.const false)
theorem Z5q (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and \/ op=GateOp.or \/ op=GateOp.not) (Z3:ins.length<=2)
    (Z0X:op=GateOp.not->ins.length<=1) (hc: ∃ c,Stat.const c ∈ ins):
    (simplify op m ins).1=none:=by
  obtain ⟨c,hc⟩:=hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
      simp_all [simplify,simpAnd]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
      simp_all [simplify,simpOr]
  · have:=Z0X rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩<;>(try cases a)<;>simp_all [simplify,simpNot]
theorem Z5r (op:GateOp) (hop:op=GateOp.and \/ op=GateOp.or \/ op=GateOp.not)
    (w:List Bool) (ins:List Stat) (Z3:ins.length<=2)
    (hv: ∀ s ∈ ins,s.Valid w.length):
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) /\
    ((simplify op w.length ins).2).val (Z5A (simplify op w.length ins).1.toList w)
      =op.eval (ins.map (Stat.val w)):=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;>simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,Z5A]
    · cases a <;>cases b <;>(try rename_i c e;cases c)<;>(try cases e)<;>
        simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,Z5A]
    · simp at Z3
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;>simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,Z5A]
    · cases a <;>cases b <;>(try rename_i c e;cases c)<;>(try cases e)<;>
        simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,Z5A]
    · simp at Z3
  · rcases ins with _ | ⟨a,l⟩
    · simp [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;>simp_all [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval,Z5A]
def Z56 (n:ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate:=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)
def elim (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate:=
  gs.foldl (Z56 n) acc
theorem Z5d {α:Type} (L:List α) (S d:α) (k:ℕ) (h:L.length=k):
    (L ++ [S]).getD k d=S:=by
  subst h;simp
theorem elim_getD (n k:ℕ) (d:Stat) (gs:List Gate): ∀ acc:List Stat × List Gate,
    k<acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
  induction gs with
  | nil=>intro acc _;rfl
  | cons g gs ih=>
    intro acc hk
    have h3:elim n (g::gs) acc=elim n gs (Z56 n acc g):=rfl
    rw [h3,ih (Z56 n acc g) (by simp [Z56];omega)]
    exact Z5e _ _ _ _ (by omega)
theorem Z5w {α:Type} (o:Option α):o.toList.length<=1:=by
  cases o <;>simp
theorem elim_len (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).2.length<=acc.2.length + gs.length:=by
  induction gs with
  | nil=>intro acc;simp [elim]
  | cons g gs ih=>
    intro acc
    have h1:=ih (Z56 n acc g)
    have h2:(Z56 n acc g).2.length<=acc.2.length + 1:=by
      simp only [Z56,List.length_append]
      have:=Z5w (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1
      omega
    have h3:elim n (g::gs) acc=elim n gs (Z56 n acc g):=rfl
    rw [h3,List.length_cons];omega
theorem Stat.valid_mono {m m' :ℕ} (h:m<=m'): ∀ s:Stat,s.Valid m->s.Valid m'
  | Stat.const _,_=>trivial
  | Stat.wire _,hj=>lt_of_lt_of_le hj h
theorem Stat.val_append (w t:List Bool): ∀ s:Stat,s.Valid w.length->
    s.val (w ++ t)=s.val w
  | Stat.const _,_=>rfl
  | Stat.wire _,hj=>List.getD_append _ _ _ _ hj
def Inv (n:ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop:=
  acc.1.length=w.length /\ ∀ i:ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) /\
    (acc.1.getD i (Stat.const false)).val (Z5A acc.2 y)=w.getD i false
theorem inv_elim (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc->
      Inv n y (Z5A gs w) (elim n gs acc):=by
  induction gs with
  | nil=>intro w acc _ h;exact h
  | cons g gs ih=>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (Z56 n acc g)
      (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl,hi⟩:=h
    set w' :=Z5A acc.2 y with hw'
    have lw' :w'.length=n + acc.2.length:=by rw [hw',Z5j,hy]
    set ins:=g.inputs.map fun i=>acc.1.getD i (Stat.const false) with Z1n
    have Z0w:=hok g List.mem_cons_self
    have hs:=Z5r g.op Z0w.1 w' ins (by simpa [Z1n] using Z0w.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        rw [lw'];exact (hi a).1)
    rw [lw'] at hs
    set r:=simplify g.op (n + acc.2.length) ins with hr
    have Z2v:ins.map (Stat.val w')=g.inputs.map fun i=>w.getD i false:=by
      rw [Z1n,List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have ZK:Z5A (acc.2 ++ r.1.toList) y=Z5A r.1.toList w' :=by
      rw [Z5B]
    obtain ⟨t,ht,htl⟩:=Z5C r.1.toList w'
    refine ⟨by simp [Z56,hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) /\
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (Z5A (acc.2 ++ r.1.toList) y)=_
    rw [ZK,List.length_append, ← Nat.add_assoc]
    by_cases hil:i=acc.1.length
    · subst hil
      rw [Z5c,hl,Z5c]
      exact ⟨hs.1,by rw [hs.2,Z2v]⟩
    · rw [Z5e _ _ _ _ hil,Z5e _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw'];exact (hi i).1)]
      exact (hi i).2
end Helpers
end ElimModule
-- Gate elimination adapted from the upstream Parity module,Apache-2.0.
section ParityModule
namespace Helpers
open PEqualNP.CircuitLowerBounds
theorem elim_cons (n:ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate):
    elim n (g::gs) acc=elim n gs (Z56 n acc g):=rfl
theorem elim_append (n:ℕ) (pre post:List Gate) (acc:List Stat × List Gate):
    elim n (pre ++ post) acc=elim n post (elim n pre acc):=by
  simp [elim,List.foldl_append]
theorem Z57 (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).1.length=acc.1.length + gs.length:=by
  induction gs with
  | nil=>intro acc;rfl
  | cons g gs ih=>
    intro acc
    rw [elim_cons,ih]
    simp only [Z56,List.length_append,List.length_cons,List.length_nil]
    omega
theorem simplify_const (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and \/ op=GateOp.or \/ op=GateOp.not) (Z3:ins.length<=2)
    (Z0X:op=GateOp.not->ins.length<=1) (b:Bool)
    (Z0t:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
    (hc:Stat.const b ∈ ins): ∃ c,(simplify op m ins).2=Stat.const c:=by
  rcases hop with rfl | rfl | rfl
  · have:=Z0t rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
      simp_all [simplify,simpAnd]
  · have:=hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d)<;>
      simp_all [simplify,simpOr]
  · have:=Z0X rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩<;>(try cases a)<;>simp_all [simplify,simpNot]
theorem elimStep_none (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Stat.const false)=Stat.const c):
    (Z56 n acc g).2.length=acc.2.length:=by
  have Z0y:(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1=none:=by
    apply Z5q
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h;simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList).length=_
  rw [Z0y];simp
def fixBit (g:Gate):Bool:=
  match g.op with
  | GateOp.or=>true
  | _=>false
theorem elimStep_const (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (hc:acc.1.getD k (Stat.const false)=Stat.const (fixBit g)):
    ∃ c,(Z56 n acc g).1.getD acc.1.length (Stat.const false)=Stat.const c:=by
  have e:(Z56 n acc g).1.getD acc.1.length (Stat.const false)
      =(simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).2:=Z5c _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=>by simpa using hg.2 h)
    (fixBit g)
  · intro h;simp [fixBit,h]
  · intro h;simp [fixBit,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩
theorem suppsFrom_append {n:ℕ} (pre post:List Gate) (L:List (Finset (Fin n))):
    Z5t (pre ++ post) L=Z5t post (Z5t pre L):=by
  simp [Z5t,List.foldl_append]
theorem length_suppsFrom {n:ℕ} (gs:List Gate): ∀ L:List (Finset (Fin n)),
    (Z5t gs L).length=L.length + gs.length:=by
  induction gs with
  | nil=>intro L;rfl
  | cons g gs ih=>
    intro L
    have h:Z5t (g::gs) L=Z5t gs (L ++ [Z5b L g]):=rfl
    rw [h,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
end Helpers
end ParityModule
-- Gate elimination adapted from the upstream Parity3 module,Apache-2.0.
section Parity3Module
namespace Helpers
open PEqualNP.CircuitLowerBounds
def Z4X (m:ℕ) (g:Gate):Prop:=
  (g.op=GateOp.not /\ ∃ j,j<m /\ g.inputs= [j]) \/
  ((g.op=GateOp.and \/ g.op=GateOp.or) /\ ∃ j k,j<m /\ k<m /\ g.inputs= [j,k])
def Z4Y (m:ℕ) (gs:List Gate):Prop:=
  ∀ (p:ℕ) (g:Gate),gs[p]? =some g->Z4X (m + p) g
theorem Z4X.nok {m:ℕ} {g:Gate} (h:Z4X m g):NOk g:=by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1];exact Or.inr (Or.inr rfl)
    · rw [h2];simp
    · intro _;rw [h2];simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1];exact Or.inl rfl
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1];exact Or.inr (Or.inl rfl)
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
theorem Z4X.lt {m:ℕ} {g:Gate} (h:Z4X m g): ∀ a ∈ g.inputs,a<m:=by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha;exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem Z54 (m:ℕ) (gs:List Gate) (h:Z4Y m gs): ∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨p,hp⟩:=List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem Z5p (op:GateOp) (m:ℕ) (ins:List Stat) (hv: ∀ s ∈ ins,s.Valid m):
    ∀ g ∈ (simplify op m ins).1,Z4X m g:=by
  intro g hg
  cases op <;>simp only [simplify] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b)<;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,l⟩<;>(try cases a)<;>simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl,_, ?_,rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem Z53 (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc->
      Z4Y n acc.2->Z4Y n (elim n gs acc).2:=by
  induction gs with
  | nil=>intro w acc _ _ h;exact h
  | cons g gs ih=>
    intro w acc hok ZV hcl
    have Z4b:Inv n y (Z5A [g] w) (Z56 n acc g):=
      inv_elim n y hy [g] w acc (fun g' hg' =>hok g' (by simp at hg';simp [hg'])) ZV
    refine ih _ (Z56 n acc g) (fun g' hg' =>hok g' (List.mem_cons_of_mem _ hg')) Z4b ?_
    intro p g' hp
    have hp' :(acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=>acc.1.getD i (Stat.const false))).1.toList)[p]? =some g' :=hp
    by_cases hlt:p<acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0,ZC⟩:=toList_getElem? _ _ _ hp'
      have hpl:p=acc.2.length:=by omega
      rw [hpl]
      exact Z5p _ _ _ (fun s hs=>by
        obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
        exact (ZV.2 a).1) g' ZC
def Z4Z (n:ℕ) (f:(Fin n->Bool)->Bool) (s:ℕ):Prop:=
  ∃ (gs:List Gate) (o:ℕ),Z4Y n gs /\ gs.length<=s /\
    ∀ x:Fin n->Bool,(Z5A gs (List.ofFn x)).getD o false=f x
def Z5g (n:ℕ):List Stat:=List.ofFn (fun i:Fin n=>Stat.wire i)
theorem Z5i (n:ℕ) (y:Fin n->Bool):
    Inv n (List.ofFn y) (List.ofFn y) (Z5g n,[]):=by
  refine ⟨by simp [Z5g], ?_⟩
  intro i
  by_cases hlt:i<n
  · simp [Z5g,hlt,Stat.Valid,Stat.val,Z5A]
  · rw [List.getD_eq_default _ _ (by simp [Z5g];omega),
      List.getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
theorem Z55 (n:ℕ) (f:(Fin n->Bool)->Bool) (s:ℕ)
    (hnc: ∃ y y' :Fin n->Bool,f y≠f y') (h:HasCircuitSize n f s):Z4Z n f s:=by
  obtain ⟨gs,o,hc,hs,_,he⟩:=CoreCertificate.q48 n f s hnc h
  exact ⟨gs,o,hc,hs,he⟩
theorem getD_ofFn {α:Type} (m:ℕ) (F:Fin m->α) (d:α) (j:Fin m):
    (List.ofFn F).getD j d=F j:=by
  simp
def statAt (n:ℕ) (i:Fin (n + 1)) (b:Bool):List Stat:=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k:Fin n=>Stat.wire k):Fin (n + 1)->Stat)
theorem statAt_length (n:ℕ) (i:Fin (n + 1)) (b:Bool):(statAt n i b).length=n + 1:=by
  simp [statAt]
theorem statAt_at (n:ℕ) (i:Fin (n + 1)) (b:Bool):
    (statAt n i b).getD i (Stat.const false)=Stat.const b:=by
  rw [statAt,getD_ofFn,Fin.insertNth_apply_same]
theorem statAt_above (n:ℕ) (i:Fin (n + 1)) (b:Bool) (k:Fin n):
    (statAt n i b).getD (i.succAbove k) (Stat.const false)=Stat.wire k:=by
  rw [statAt,getD_ofFn,Fin.insertNth_apply_succAbove]
theorem inv_at (n:ℕ) (i:Fin (n + 1)) (b:Bool) (y:Fin n->Bool):
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y:Fin (n + 1)->Bool))
      (statAt n i b,[]):=by
  refine ⟨by simp [statAt], ?_⟩
  have key: ∀ j:Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) /\
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1)->Bool)).getD j false:=by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [statAt_at,getD_ofFn,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [statAt_above,getD_ofFn,Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k:ℕ)<n + 0
        have:=k.isLt
        omega
      · show (List.ofFn y).getD k false=y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt:j<n + 1
  · exact key ⟨j,hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) /\
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1)->Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length];omega),
      List.getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
def stF (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Stat:=
  (elim n gs (statAt n i b,[])).1.getD a (Stat.const false)
theorem stF_self (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):
    stF n gs i b i=Stat.const b:=by
  show (elim n gs (statAt n i b,[])).1.getD i (Stat.const false)=_
  rw [elim_getD n i _ gs _ (by
    show (i:ℕ)<(statAt n i b).length
    rw [statAt_length];exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α:Type} : ∀ (l:List α) (p:ℕ) (g:α),l[p]? =some g->
    ∃ pre post,l=pre ++ g::post /\ pre.length=p:=by
  intro l
  induction l with
  | nil=>intro p g h;simp at h
  | cons x l ih=>
    intro p g h
    cases p with
    | zero=>
      simp at h
      subst h
      exact ⟨[],l,rfl,rfl⟩
    | succ p=>
      simp at h
      obtain ⟨pre,post,rfl,rfl⟩:=ih p g h
      exact ⟨x::pre,post,rfl,rfl⟩
theorem Z58 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a<=acc.1.length + pre.length):
    (elim n (pre ++ g::post) acc).1.getD a d=(Z56 n (elim n pre acc) g).1.getD a d:=by
  rw [elim_append,elim_cons,elim_getD n a d post _ (by
    show a<((elim n pre acc).1 ++ [_]).length
    rw [List.length_append,Z57,List.length_singleton];omega)]
theorem Z59 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a<acc.1.length + pre.length):
    (elim n (pre ++ g::post) acc).1.getD a d=(elim n pre acc).1.getD a d:=by
  rw [Z58 n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d=_
  exact Z5e _ _ _ _ (by rw [Z57];omega)
theorem const_of_read (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hg:NOk g) (a:ℕ) (ha:a ∈ g.inputs)
    (hlt:a<acc.1.length + p)
    (hc:(elim n gs acc).1.getD a (Stat.const false)=Stat.const (fixBit g)):
    ∃ c,(elim n gs acc).1.getD (acc.1.length + p) (Stat.const false)=Stat.const c:=by
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  rw [Z59 n pre g post acc a _ hlt] at hc
  obtain ⟨c,hc'⟩:=elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [Z58 n pre g post acc _ _ (le_refl _)]
  rw [Z57] at hc'
  exact hc'
theorem elim_count (n:ℕ) (acc:List Stat × List Gate): ∀ gs:List Gate,
    (∀ g ∈ gs,NOk g)-> ∀ S:Finset ℕ,
    (∀ p ∈ S, ∃ g,gs[p]? =some g /\ ∃ a ∈ g.inputs,a<acc.1.length + p /\
        ∃ c,(elim n gs acc).1.getD a (Stat.const false)=Stat.const c)->
      (elim n gs acc).2.length + S.card<=acc.2.length + gs.length:=by
  intro gs
  induction gs using List.reverseRecOn with
  | nil=>
    intro _ S hS
    have hE:S= ∅ :=by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩:=hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih=>
    intro hok S hS
    have Z4:elim n (gs ++ [g]) acc=Z56 n (elim n gs acc) g:=by
      rw [elim_append];rfl
    have Z3k: ∀ (a:ℕ) (d:Stat),a<acc.1.length + gs.length->
        (elim n (gs ++ [g]) acc).1.getD a d=(elim n gs acc).1.getD a d:=
      fun a d h=>Z59 n gs g [] acc a d h
    have Z2d: ∀ g' ∈ gs,NOk g' :=fun g' h=>hok g' (List.mem_append_left _ h)
    have ih' :=ih Z2d (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne,hpS⟩:=Finset.mem_erase.1 hp
      obtain ⟨g',hg',a,ha,hlt,c,hc⟩:=hS p hpS
      have hpl:p<gs.length:=by
        obtain ⟨h1,_⟩:=List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append,List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [Z3k a _ (by omega)] at hc
      exact ⟨g',hg',a,ha,hlt,c,hc⟩)
    rw [Z4,List.length_append,List.length_singleton]
    by_cases hin:gs.length ∈ S
    · obtain ⟨g',hg',a,ha,hlt,c,hc⟩:=hS _ hin
      have hgg:g' =g:=by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [Z3k a _ hlt] at hc
      have h2:=elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have Z0T:=Finset.card_erase_of_mem hin
      have Z1U:1<=S.card:=Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2:(Z56 n (elim n gs acc) g).2.length<=(elim n gs acc).2.length + 1:=by
        simp only [Z56,List.length_append]
        have:=Z5w (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i=>(elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
def RC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (p:ℕ):Prop:=
  ∃ g,gs[p]? =some g /\ ∃ a ∈ g.inputs, ∃ c,stF n gs i b a=Stat.const c
end Helpers
end Parity3Module
-- Gate elimination adapted from the upstream Parity4 module,Apache-2.0.
section Parity4Module
namespace Helpers
open PEqualNP.CircuitLowerBounds
def vl {k:ℕ} (gs:List Gate) (u:Fin k->Bool) (j:ℕ):Bool:=
  (Z5A gs (List.ofFn u)).getD j false
theorem Z5z {k:ℕ} (gs:List Gate) (u:Fin k->Bool) (j:ℕ) (h:j<k):
    vl gs u j=u ⟨j,h⟩:=by
  unfold vl
  rw [Z5f gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j,h⟩
theorem Z5y {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (u:Fin k->Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g):
    vl gs u (k + p)=g.op.eval (g.inputs.map (vl gs u)):=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  have hwl:(Z5A pre (List.ofFn u)).length=k + pre.length:=by
    rw [Z5j];simp
  have e:Z5A (pre ++ g::post) (List.ofFn u)
      =Z5A post (Z5A pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i=>(Z5A pre (List.ofFn u)).getD i false)]):=by
    rw [Z5B];rfl
  have full: ∀ j,j<k + pre.length->
      (Z5A (pre ++ g::post) (List.ofFn u)).getD j false
        =(Z5A pre (List.ofFn u)).getD j false:=by
    intro j hj
    rw [e,Z5f _ _ j (by simp [hwl];omega),Z5e _ _ _ _ (by omega)]
  have top:(Z5A (pre ++ g::post) (List.ofFn u)).getD (k + pre.length) false
      =g.op.eval (g.inputs.map fun i=>(Z5A pre (List.ofFn u)).getD i false):=by
    rw [e,Z5f _ _ _ (by simp [hwl]),Z5d _ _ _ _ hwl]
  show (Z5A (pre ++ g::post) (List.ofFn u)).getD (k + pre.length) false
    =g.op.eval (g.inputs.map fun j=>(Z5A (pre ++ g::post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (u u' :Fin k->Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g) (h: ∀ a ∈ g.inputs,vl gs u a=vl gs u' a):
    vl gs u (k + p)=vl gs u' (k + p):=by
  rw [Z5y gs hcl u p g hp,Z5y gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h
theorem vl_abs {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (u:Fin k->Bool) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hop:g.op=GateOp.and \/ g.op=GateOp.or) (w:ℕ)
    (hw:w ∈ g.inputs) (hv:vl gs u w=fixBit g):vl gs u (k + p)=fixBit g:=by
  rw [Z5y gs hcl u p g hp]
  rcases hop with h | h
  · have hf:fixBit g=false:=by simp [fixBit,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id=false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf:fixBit g=true:=by simp [fixBit,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id=true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
theorem agree_B {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (u u' :Fin k->Bool)
    (B:ℕ->Prop) (L:ℕ) (hin: ∀ j,j<k-> ¬ B j->vl gs u j=vl gs u' j)
    (Z4: ∀ p g,gs[p]? =some g->k + p<L-> ¬ B (k + p)->(∃ a ∈ g.inputs,B a)->
      (∀ j,j<k + p-> ¬ B j->vl gs u j=vl gs u' j)->vl gs u (k + p)=vl gs u' (k + p)):
    ∀ j,j<L-> ¬ B j->vl gs u j=vl gs u' j:=by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih=>
    intro hjL hB
    by_cases hjk:j<k
    · exact hin j hjk hB
    · obtain ⟨p,rfl⟩: ∃ p,j=k + p:= ⟨j - k,by omega⟩
      cases hp:gs[p]? with
      | none=>
        have Z3:gs.length<=p:=List.getElem?_eq_none_iff.1 hp
        have h1: ∀ v:Fin k->Bool,vl gs v (k + p)=false:=by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [Z5j];simp;omega)
        rw [h1,h1]
      | some g=>
        by_cases hr: ∃ a ∈ g.inputs,B a
        · exact Z4 p g hp hjL hB hr (fun j' hj' hB' =>ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha=>
            ih a ((hcl p g hp).lt a ha) (by have:=(hcl p g hp).lt a ha;omega)
              (fun hBa=>hr ⟨a,ha,hBa⟩))
theorem gate_eq {gs:List Gate} {p q:ℕ} {g g' :Gate} (h:gs[p]? =some g)
    (h' :gs[q]? =some g') (e:p=q):g=g' :=by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m:ℕ} {g:Gate} (hg:Z4X m g) (a b w:ℕ) (ha:a ∈ g.inputs)
    (hb:b ∈ g.inputs) (hab:a≠b) (hw:w ∈ g.inputs):w=a \/ w=b:=by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩<;>rw [hin] at ha hb hw <;>
    simp at ha hb hw <;>omega
theorem drop_core (k:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (hcl:Z4Y k (pre ++ g::post)) (o:ℕ) (S:Stat)
    (hS: ∀ y:Fin k->Bool,S.Valid (k + (elim k pre (Z5g k,[])).2.length) /\
      S.val (Z5A (elim k pre (Z5g k,[])).2 (List.ofFn y))
        =vl (pre ++ g::post) y (k + pre.length))
    (hnc: ∃ y y' :Fin k->Bool,vl (pre ++ g::post) y o≠vl (pre ++ g::post) y' o):
    ∃ gs' o',Z4Y k gs' /\ gs'.length + 1<=(pre ++ g::post).length /\
      ∀ y:Fin k->Bool,vl gs' y o' =vl (pre ++ g::post) y o:=by
  have hok: ∀ g' ∈ pre ++ g::post,Ok g' :=fun g' hg' =>(Z54 _ _ hcl g' hg').1
  have Z0N: ∀ g' ∈ pre,Ok g' :=fun g' h=>hok g' (List.mem_append_left _ h)
  have Z1c: ∀ g' ∈ post,Ok g' :=
    fun g' h=>hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1: ∀ y:Fin k->Bool,Inv k (List.ofFn y) (Z5A pre (List.ofFn y))
      (elim k pre (Z5g k,[])):=
    fun y=>inv_elim k _ (by simp) pre _ _ Z0N (Z5i k y)
  have hwl: ∀ y:Fin k->Bool,(Z5A pre (List.ofFn y)).length=k + pre.length:=by
    intro y;rw [Z5j];simp
  have Z2T: ∀ y:Fin k->Bool,Z5A (pre ++ g::post) (List.ofFn y)
      =Z5A post (Z5A pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=>(Z5A pre (List.ofFn y)).getD a false)]):=by
    intro y;rw [Z5B];rfl
  have hgv: ∀ y:Fin k->Bool,vl (pre ++ g::post) y (k + pre.length)
      =g.op.eval (g.inputs.map fun a=>(Z5A pre (List.ofFn y)).getD a false):=by
    intro y
    show (Z5A (pre ++ g::post) (List.ofFn y)).getD (k + pre.length) false=_
    rw [Z2T,Z5f _ _ _ (by simp [hwl y]),Z5d _ _ _ _ (hwl y)]
  have inv2: ∀ y:Fin k->Bool,Inv k (List.ofFn y)
      (Z5A pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=>(Z5A pre (List.ofFn y)).getD a false)])
      ((elim k pre (Z5g k,[])).1 ++ [S],(elim k pre (Z5g k,[])).2):=by
    intro y
    obtain ⟨hl,hi⟩:=inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (Z5g k,[])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (Z5g k,[])).2.length) /\
      (((elim k pre (Z5g k,[])).1 ++ [S]).getD a (Stat.const false)).val
        (Z5A (elim k pre (Z5g k,[])).2 (List.ofFn y))=_
    by_cases hal:a=(elim k pre (Z5g k,[])).1.length
    · rw [hal,Z5c,hl,Z5c]
      exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
    · rw [Z5e _ _ _ _ hal,Z5e _ _ _ _ (by omega)]
      exact hi a
  have inv3: ∀ y:Fin k->Bool,Inv k (List.ofFn y)
      (Z5A (pre ++ g::post) (List.ofFn y))
      (elim k post ((elim k pre (Z5g k,[])).1 ++ [S],(elim k pre (Z5g k,[])).2)):=by
    intro y
    rw [Z2T]
    exact inv_elim k _ (by simp) post _ _ Z1c (inv2 y)
  have hc1:Z4Y k (elim k pre (Z5g k,[])).2:=
    Z53 k (List.ofFn fun _:Fin k=>false) (by simp) pre _ _ Z0N (Z5i k _)
      (by intro p g' hp;simp at hp)
  have hc3:Z4Y k
      (elim k post ((elim k pre (Z5g k,[])).1 ++ [S],(elim k pre (Z5g k,[])).2)).2:=
    Z53 k (List.ofFn fun _:Fin k=>false) (by simp) post _ _ Z1c (inv2 _) hc1
  have Z3:(elim k post ((elim k pre (Z5g k,[])).1 ++ [S],
      (elim k pre (Z5g k,[])).2)).2.length + 1<=(pre ++ g::post).length:=by
    have h1:(elim k post ((elim k pre (Z5g k,[])).1 ++ [S],
        (elim k pre (Z5g k,[])).2)).2.length
        <=(elim k pre (Z5g k,[])).2.length + post.length:=elim_len k post _
    have h2:(elim k pre (Z5g k,[])).2.length<=0 + pre.length:=
      elim_len k pre (Z5g k,[])
    simp only [List.length_append,List.length_cons]
    omega
  have Zd: ∀ y:Fin k->Bool,
      ((elim k post ((elim k pre (Z5g k,[])).1 ++ [S],
        (elim k pre (Z5g k,[])).2)).1.getD o (Stat.const false)).val
        (Z5A (elim k post ((elim k pre (Z5g k,[])).1 ++ [S],
          (elim k pre (Z5g k,[])).2)).2 (List.ofFn y))
      =vl (pre ++ g::post) y o:=fun y=>((inv3 y).2 o).2
  cases hst:(elim k post ((elim k pre (Z5g k,[])).1 ++ [S],
      (elim k pre (Z5g k,[])).2)).1.getD o (Stat.const false) with
  | const c=>
    exfalso
    obtain ⟨y,y',hne⟩:=hnc
    apply hne
    rw [← Zd y, ← Zd y',hst]
    rfl
  | wire j=>
    refine ⟨_,j,hc3,Z3, ?_⟩
    intro y
    have h:=Zd y
    rw [hst] at h
    exact h
theorem drop_alias (k:ℕ) (gs:List Gate) (hcl:Z4Y k gs) (o p j:ℕ) (hp:p<gs.length)
    (hj:j<k + p) (heq: ∀ y:Fin k->Bool,vl gs y (k + p)=vl gs y j)
    (hnc: ∃ y y' :Fin k->Bool,vl gs y o≠vl gs y' o):
    ∃ gs' o',Z4Y k gs' /\ gs'.length + 1<=gs.length /\
      ∀ y:Fin k->Bool,vl gs' y o' =vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (Z5g k,[])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have Z0N: ∀ g' ∈ pre,Ok g' :=
    fun g' h=>(Z54 _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1:=inv_elim k (List.ofFn y) (by simp) pre _ _ Z0N (Z5i k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2,heq y]
  show (Z5A pre (List.ofFn y)).getD j false
    =(Z5A (pre ++ g::post) (List.ofFn y)).getD j false
  rw [Z5B,Z5f (g::post) (Z5A pre (List.ofFn y)) j
    (by rw [Z5j];simp;omega)]
theorem drop_const (k:ℕ) (gs:List Gate) (hcl:Z4Y k gs) (o p:ℕ) (c:Bool)
    (hp:p<gs.length) (heq: ∀ y:Fin k->Bool,vl gs y (k + p)=c)
    (hnc: ∃ y y' :Fin k->Bool,vl gs y o≠vl gs y' o):
    ∃ gs' o',Z4Y k gs' /\ gs'.length + 1<=gs.length /\
      ∀ y:Fin k->Bool,vl gs' y o' =vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y=> ⟨trivial,(heq y).symm⟩) hnc
abbrev ins {n:ℕ} (i:Fin (n + 1)) (b:Bool) (y:Fin n->Bool):Fin (n + 1)->Bool:=
  Fin.insertNth i b y
def Z5l (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):List Gate:=
  (elim n gs (statAt n i b,[])).2
def IsC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Prop:=
  ∃ c,stF n gs i b a=Stat.const c
theorem inv_stF (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (y:Fin n->Bool):
    Inv n (List.ofFn y) (Z5A gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b,[])):=
  inv_elim n _ (by simp) gs _ _ (fun g hg=>(Z54 _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j:ℕ) (c:Bool) (h:stF n gs i b j=Stat.const c) (y:Fin n->Bool):
    vl gs (ins i b y) j=c:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b,[])).1.getD j (Stat.const false)=Stat.const c from h] at h1
  exact h1.symm
theorem Z5s (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j q:ℕ) (h:stF n gs i b j=Stat.wire q) (y:Fin n->Bool):
    vl gs (ins i b y) j=vl (Z5l n gs i b) y q:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b,[])).1.getD j (Stat.const false)=Stat.wire q from h] at h1
  exact h1.symm
theorem st_gate (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (p:ℕ) (g:Gate) (hp:gs[p]? =some g):
    ∃ t,stF n gs i b (n + 1 + p)
      =(simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2:=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:=split_at gs p g hp
  have hL:(statAt n i b,([]:List Gate)).1.length=n + 1:=statAt_length n i b
  refine ⟨(elim n pre (statAt n i b,[])).2.length, ?_⟩
  have e1:stF n (pre ++ g::post) i b (n + 1 + pre.length)
      =(Z56 n (elim n pre (statAt n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false):=
    Z58 n pre g post _ _ _ (by rw [hL])
  have e2:(Z56 n (elim n pre (statAt n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      =(simplify g.op (n + (elim n pre (statAt n i b,[])).2.length)
          (g.inputs.map fun a=>(elim n pre (statAt n i b,[])).1.getD a (Stat.const false))).2:=
    Z5d _ _ _ _ (by rw [Z57,hL])
  have e3:(g.inputs.map fun a=>(elim n pre (statAt n i b,[])).1.getD a (Stat.const false))
      =g.inputs.map (stF n (pre ++ g::post) i b):=
    List.map_congr_left (fun a ha=>
      (Z59 n pre g post _ a _ (by rw [hL];exact hlt a ha)).symm)
  rw [e1,e2,e3]
theorem simp_allconst (op:GateOp) (t:ℕ) (ins:List Stat)
    (hop:op=GateOp.and \/ op=GateOp.or \/ op=GateOp.not) (Z3:ins.length<=2)
    (h: ∀ s ∈ ins, ∃ c,s=Stat.const c): ∃ c,(simplify op t ins).2=Stat.const c:=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      obtain ⟨c',rfl⟩:=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at Z3
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      obtain ⟨c',rfl⟩:=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at Z3
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:=h a (by simp)
      exact ⟨_,rfl⟩
theorem st_allconst (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g)
    (h: ∀ a ∈ g.inputs,IsC n gs i b a):IsC n gs i b (n + 1 + p):=by
  obtain ⟨t,ht⟩:=st_gate n gs hcl i b p g hp
  have hn:=(hcl p g hp).nok
  obtain ⟨c,hc⟩:=simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht];exact hc⟩
theorem const_read (n:ℕ) (gs:List Gate) (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g) (a:ℕ) (ha:a ∈ g.inputs)
    (hc:stF n gs i b a=Stat.const (fixBit g)):IsC n gs i b (n + 1 + p):=by
  have hL:(statAt n i b,([]:List Gate)).1.length=n + 1:=statAt_length n i b
  have h:=const_of_read n gs (statAt n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL];exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
section Parity4Cases1
variable {n:ℕ} {gs:List Gate} {o:ℕ}
end Parity4Cases1
end Helpers
end Parity4Module
-- Gate elimination adapted from the upstream PermInputs module,Apache-2.0.
section PermInputsModule
namespace Helpers.PermInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem relabel_size {n m:ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=>h (x ∘ π)) s:=
  CoreCertificate.yn π h s hc
end Helpers.PermInputs
end PermInputsModule
-- Gate elimination adapted from the upstream ForestElim module,Apache-2.0.
section ForestElimModule
namespace Helpers.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.Guard136950.Helpers.PermInputs
end Helpers.Forest
end ForestElimModule
-- Gate elimination adapted from the upstream Readers module,Apache-2.0.
section ReadersModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
open PEqualNP.Outside.Guard136950.Helpers.PermInputs
def Dep {m:ℕ} (f:(Fin m->Bool)->Bool) (p:Fin m):Prop:=
  ∃ x:Fin m->Bool,f (Function.update x p (!x p))≠f x
abbrev set2 {m:ℕ} (x:Fin m->Bool) (p:Fin m) (a:Bool) (q:Fin m) (b:Bool):
    Fin m->Bool:=
  Function.update (Function.update x p a) q b
def PairFunnel {m:ℕ} (f:(Fin m->Bool)->Bool) (p q:Fin m):Prop:=
  ∃ a b:Bool, ∀ x:Fin m->Bool,
    f (set2 x p (!a) q b)=f (set2 x p a q (!b)) /\
    f (set2 x p a q (!b))=f (set2 x p (!a) q (!b))
def Drop {m:ℕ} (f:(Fin m->Bool)->Bool) (y:Fin m) (b:Bool) (k s:ℕ):Prop:=
  ∃ s' :ℕ,s' + k<=s /\ HasCircuitSize m (fun x=>f (Function.update x y b)) s'
def Pays {m:ℕ} (f:(Fin m->Bool)->Bool) (y:Fin m) (s:ℕ):Prop:=
  (Drop f y false 3 s /\ Drop f y true 3 s) \/ (Drop f y false 4 s /\ Drop f y true 2 s) \/
    (Drop f y false 2 s /\ Drop f y true 4 s)
structure Least (m:ℕ) (f:(Fin m->Bool)->Bool) (gs:List Gate) (o:ℕ):Prop where
  hcl:Z4Y m gs
  hev: ∀ x:Fin m->Bool,vl gs x o=f x
  hmin: ∀ (gs' :List Gate) (o' :ℕ),Z4Y m gs' ->(∀ x:Fin m->Bool,vl gs' x o' =f x)->
    gs.length<=gs'.length
def Reads (gs:List Gate) (p w:ℕ):Prop:= ∃ g,gs[p]? =some g /\ w ∈ g.inputs
theorem Drop.mono {m:ℕ} {f:(Fin m->Bool)->Bool} {y:Fin m} {b:Bool} {k s k' s' :ℕ}
    (h:Drop f y b k s) (hk:k' <=k) (hs:s<=s'):Drop f y b k' s' :=by
  obtain ⟨t,ht,hc⟩:=h
  exact ⟨t,by omega,hc⟩
theorem Z0i (k:ℕ) (gs:List Gate) (o:ℕ) (hcl:Z4Y k gs):
    HasCircuitSize k (fun y=>vl gs y o) gs.length:=by
  refine ⟨⟨gs,o⟩, ?_,le_refl _,fun y=>rfl⟩
  intro g hg
  exact (Z54 k gs hcl g hg).1
theorem reads_lt {k:ℕ} {gs:List Gate} (hcl:Z4Y k gs) {q w:ℕ} (h:Reads gs q w):
    w<k + q:=by
  obtain ⟨g,hg,hw⟩:=h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs:List Gate} {q w:ℕ} (h:Reads gs q w):q<gs.length:=by
  obtain ⟨g,hg,_⟩:=h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem Z5x {k:ℕ} (gs:List Gate) (u:Fin k->Bool) (w:ℕ) (h:k + gs.length<=w):
    vl gs u w=false:=by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [Z5j];simp;omega)
theorem vl_not {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (u:Fin k->Bool) (q:ℕ) (g:Gate)
    (hq:gs[q]? =some g) (j:ℕ) (hop:g.op=GateOp.not) (hin:g.inputs= [j]):
    vl gs u (k + q)= !vl gs u j:=by
  rw [Z5y gs hcl u q g hq,hop,hin]
  rfl
theorem exists_least (m:ℕ) (f:(Fin m->Bool)->Bool) (s:ℕ)
    (hnc: ∃ x y:Fin m->Bool,f x≠f y) (h:HasCircuitSize m f s):
    ∃ (gs:List Gate) (o:ℕ),Least m f gs o /\ gs.length<=s:=by
  classical
  have hc:=Z55 m f s hnc h
  have hex: ∃ t,Z4Z m f t:= ⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩:=Nat.find_spec hex
  have hfs:Nat.find hex<=s:=Nat.find_min' hex hc
  refine ⟨gs,o,⟨hcl,hev, ?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:=Nat.find_min' hex ⟨gs',o',hc',le_refl _,he'⟩
  omega
theorem drop_dead (k:ℕ) (gs:List Gate) (hcl:Z4Y k gs) (o p:ℕ) (hp:p<gs.length)
    (ho:o≠k + p) (hno: ∀ q, ¬ Reads gs q (k + p))
    (hnc: ∃ y y' :Fin k->Bool,vl gs y o≠vl gs y' o):
    ∃ gs' o',Z4Y k gs' /\ gs'.length + 1<=gs.length /\
      ∀ y:Fin k->Bool,vl gs' y o' =vl gs y o:=by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  have Z1U:0<k + p:=by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩<;>omega
  let g0:Gate:= ⟨GateOp.and,[0,0]⟩
  let gs' :=gs.set p g0
  have Z3:gs'.length=gs.length:=by simp [gs']
  have Z1M:gs'[p]? =some g0:=by simp [gs',hp]
  have Z16: ∀ r,r≠p->gs'[r]? =gs[r]? :=by
    intro r hr
    simp [gs',Ne.symm hr]
  have Zu:Z4Y k gs' :=by
    intro r g' hr'
    by_cases hrp:r=p
    · subst hrp
      rw [Z1M] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl,0,0,Z1U,Z1U,rfl⟩
    · rw [Z16 r hrp] at hr'
      exact hcl r g' hr'
  have Z0h: ∀ y:Fin k->Bool, ∀ w,w≠k + p->vl gs' y w=vl gs y w:=by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih=>
      intro hw
      by_cases hwk:w<k
      · rw [Z5z gs' y w hwk,Z5z gs y w hwk]
      · obtain ⟨r,rfl⟩: ∃ r,w=k + r:= ⟨w - k,by omega⟩
        have hrp:r≠p:=fun e=>hw (by rw [e])
        cases hr:gs[r]? with
        | none=>
          have hl:gs.length<=r:=List.getElem?_eq_none_iff.1 hr
          rw [Z5x gs' y _ (by omega),Z5x gs y _ (by omega)]
        | some g' =>
          have hr' :gs'[r]? =some g' :=by rw [Z16 r hrp];exact hr
          rw [Z5y gs' Zu y r g' hr',Z5y gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:=(hcl r g' hr).lt a ha
          exact ih a hlt (fun e=>hno r ⟨g',hr,e ▸ ha⟩)
  have Z2L: ∀ y:Fin k->Bool,vl gs' y (k + p)=vl gs' y 0:=by
    intro y
    rw [Z5y gs' Zu y p g0 Z1M]
    simp [g0,GateOp.eval]
  have Z19: ∃ y y' :Fin k->Bool,vl gs' y o≠vl gs' y' o:=by
    obtain ⟨y,y',h⟩:=hnc
    exact ⟨y,y',by rw [Z0h y o ho,Z0h y' o ho];exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩:=
    drop_alias k gs' Zu o p 0 (by omega) Z1U Z2L Z19
  exact ⟨gs'',o'',hc'',by omega,fun y=>by rw [he'' y,Z0h y o ho]⟩
section ReadersCases1
variable {m:ℕ} {f:(Fin m->Bool)->Bool} {gs:List Gate} {o:ℕ}
theorem Least.ncv (L:Least m f gs o) (hnc: ∃ x y:Fin m->Bool,f x≠f y):
    ∃ y y' :Fin m->Bool,vl gs y o≠vl gs y' o:=by
  obtain ⟨x,y,h⟩:=hnc
  exact ⟨x,y,by rw [L.hev,L.hev];exact h⟩
theorem Least.no_const (L:Least m f gs o) (hnc: ∃ x y:Fin m->Bool,f x≠f y) (p:ℕ)
    (hp:p<gs.length) (c:Bool): ¬ ∀ u:Fin m->Bool,vl gs u (m + p)=c:=by
  intro Z02
  obtain ⟨gs',o',hc',hl',he'⟩:=drop_const m gs L.hcl o p c hp Z02 (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
theorem Least.no_alias (L:Least m f gs o) (hnc: ∃ x y:Fin m->Bool,f x≠f y) (p:ℕ)
    (hp:p<gs.length) (j:ℕ) (hj:j<m + p):
    ¬ ∀ u:Fin m->Bool,vl gs u (m + p)=vl gs u j:=by
  intro Z02
  obtain ⟨gs',o',hc',hl',he'⟩:=drop_alias m gs L.hcl o p j hp hj Z02 (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
theorem Least.live (L:Least m f gs o) (hnc: ∃ x y:Fin m->Bool,f x≠f y) (p:ℕ)
    (hp:p<gs.length) (ho:o≠m + p): ∃ q,p<q /\ Reads gs q (m + p):=by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p):=by
    intro q hq
    by_cases hpq:p<q
    · exact hno ⟨q,hpq,hq⟩
    · have:=reads_lt L.hcl hq
      omega
  obtain ⟨gs',o',hc',hl',he'⟩:=drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=>by rw [he' x];exact L.hev x)
  omega
end ReadersCases1
theorem upd_ins {n:ℕ} (i:Fin (n + 1)) (b:Bool) (x:Fin (n + 1)->Bool):
    Function.update x i b=ins i b (Fin.removeNth i x):=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n:ℕ} {f:(Fin (n + 1)->Bool)->Bool} {gs:List Gate} {o:ℕ}
    (hcl:Z4Y (n + 1) gs) (hev: ∀ x:Fin (n + 1)->Bool,vl gs x o=f x)
    (i:Fin (n + 1)) (b c:Bool) (h:stF n gs i b o=Stat.const c) (x:Fin (n + 1)->Bool):
    f (Function.update x i b)=c:=by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _
theorem save (n:ℕ) (f:(Fin (n + 1)->Bool)->Bool) (gs:List Gate) (o:ℕ)
    (hcl:Z4Y (n + 1) gs) (hev: ∀ x:Fin (n + 1)->Bool,vl gs x o=f x)
    (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=by
  have hL:(statAt n i b,([]:List Gate)).1.length=n + 1:=statAt_length n i b
  have Z0H:=elim_count n (statAt n i b,[]) gs (Z54 _ gs hcl) S (by
    intro p hp
    obtain ⟨g,hg,a,ha,c,hc⟩:=hS p hp
    refine ⟨g,hg,a,ha, ?_,c,hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil,zero_add] at Z0H
  cases hst:stF n gs i b o with
  | const c=>
    exfalso
    obtain ⟨x,y,hxy⟩:=hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j=>
    have hc:Z4Y n (Z5l n gs i b):=
      Z53 n (List.ofFn fun _:Fin n=>false) (by simp) gs _ _
        (fun g hg=>(Z54 _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp;simp at hp)
    have h2:=relabel_size (Fin.succAbove i) _ _ (Z0i n (Z5l n gs i b) j hc)
    have e:(fun x:Fin (n + 1)->Bool=>f (Function.update x i b))
        =fun x=>vl (Z5l n gs i b) (x ∘ Fin.succAbove i) j:=by
      funext x
      rw [upd_ins, ← hev,Z5s n gs hcl i b o j hst]
      rfl
    refine ⟨(Z5l n gs i b).length,Z0H, ?_⟩
    rw [e]
    exact h2
section ReadersCases2
variable {n:ℕ} {f:(Fin (n + 1)->Bool)->Bool} {gs:List Gate} {o:ℕ}
theorem Least.save (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (S:Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p):Drop f i b S.card gs.length:=
  PEqualNP.Outside.Guard136950.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p1 p2:ℕ) (h12:p1≠p2) (h1:RC n gs i b p1) (h2:RC n gs i b p2):
    Drop f i b 2 gs.length:=by
  have:=L.save i b hnc {p1,p2} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p1 p2 p3:ℕ) (h12:p1≠p2) (h13:p1≠p3) (h23:p2≠p3)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3):
    Drop f i b 3 gs.length:=by
  have:=L.save i b hnc {p1,p2,p3} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>assumption)
  rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this
theorem Least.save4 (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p1 p2 p3 p4:ℕ) (h12:p1≠p2) (h13:p1≠p3) (h14:p1≠p4)
    (h23:p2≠p3) (h24:p2≠p4) (h34:p3≠p4)
    (h1:RC n gs i b p1) (h2:RC n gs i b p2) (h3:RC n gs i b p3) (h4:RC n gs i b p4):
    Drop f i b 4 gs.length:=by
  have:=L.save i b hnc {p1,p2,p3,p4} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>assumption)
  have Z0T:({p1,p2,p3,p4} :Finset ℕ).card=4:=by
    rw [Finset.card_insert_of_notMem (by simp [h12,h13,h14]),
      Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
  rwa [Z0T] at this
theorem Z5m {gs:List Gate} {q:ℕ} {i:Fin (n + 1)} (b:Bool) (h:Reads gs q i):
    RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩:=h
  exact ⟨g,hg,i,hin,b,stF_self n gs i b⟩
theorem Z5n {gs:List Gate} {q w:ℕ} {i:Fin (n + 1)} {b:Bool} (h:Reads gs q w)
    (hc:IsC n gs i b w):RC n gs i b q:=by
  obtain ⟨g,hg,hin⟩:=h
  obtain ⟨c,hc⟩:=hc
  exact ⟨g,hg,w,hin,c,hc⟩
theorem Least.next (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p:ℕ) (hp:p<gs.length) (hc:IsC n gs i b (n + 1 + p)):
    ∃ q,p<q /\ Reads gs q (n + 1 + p) /\ RC n gs i b q:=by
  have ZY: ∃ x y:Fin (n + 1)->Bool,f x≠f y:=by
    obtain ⟨x,y,h⟩:=hnc
    exact ⟨_,_,h⟩
  have ho:o≠n + 1 + p:=by
    intro e
    obtain ⟨c,hc'⟩:=hc
    obtain ⟨x,y,hxy⟩:=hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q,hpq,hr⟩:=L.live ZY p hp ho
  exact ⟨q,hpq,hr,Z5n hr hc⟩
end ReadersCases2
end Helpers.Readers
end ReadersModule
-- Gate elimination adapted from the upstream ReadersPat module,Apache-2.0.
section ReadersPatModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
theorem gate_cases {k:ℕ} (gs:List Gate) (hcl:Z4Y k gs) (q:ℕ) (g:Gate)
    (hq:gs[q]? =some g) (a:ℕ) (ha:a ∈ g.inputs):
    (g.op=GateOp.not /\ g.inputs= [a] /\ ∀ u:Fin k->Bool,vl gs u (k + q)= !vl gs u a) \/
    ∃ w,(g.inputs= [a,w] \/ g.inputs= [w,a]) /\
      ((g.op=GateOp.and /\ ∀ u:Fin k->Bool,vl gs u (k + q)=(vl gs u a && vl gs u w)) \/
       (g.op=GateOp.or /\ ∀ u:Fin k->Bool,vl gs u (k + q)=(vl gs u a || vl gs u w))):=by
  rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
  · left
    have e:a=j:=by rw [hin] at ha;simpa using ha
    subst e
    exact ⟨hop,hin,fun u=>vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e:a=j \/ a=j' :=by rw [hin] at ha;simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j',Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop,fun u=>by rw [Z5y gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop,fun u=>by rw [Z5y gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
    · subst e
      refine ⟨j,Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop,fun u=> ?_⟩
        rw [Z5y gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop,fun u=> ?_⟩
        rw [Z5y gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
          Bool.or_false]
        exact Bool.or_comm _ _
section ReadersPatCases1
variable {m:ℕ} {f:(Fin m->Bool)->Bool} {gs:List Gate} {o:ℕ}
theorem Least.no_tri (L:Least m f gs o) (hnc: ∃ x y:Fin m->Bool,f x≠f y) (p q a:ℕ)
    (hpa:Reads gs p a) (hqa:Reads gs q a) (hqp:Reads gs q (m + p)):False:=by
  obtain ⟨gp,hgp,hap⟩:=hpa
  obtain ⟨gq,hgq,haq⟩:=hqa
  obtain ⟨gq',Z4O,hpq⟩:=hqp
  have e:gq' =gq:=by rw [hgq] at Z4O;exact (Option.some.inj Z4O).symm
  subst e
  have hlt_a:a<m + p:=(L.hcl p gp hgp).lt a hap
  have Z39:m + p<m + q:=(L.hcl q gq' hgq).lt _ hpq
  have Z0Y:q<gs.length:=(List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw:w=m + p:=by
      rcases hin with hin | hin <;>rw [hin] at hpq <;>simp at hpq <;>omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
      · exact L.no_const hnc q Z0Y false (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>rfl)
      · exact L.no_const hnc q Z0Y true (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>rfl)
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩<;>rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
      · exact L.no_alias hnc q Z0Y (m + p) Z39 (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>cases vl gs u w' <;>rfl)
      · exact L.no_alias hnc q Z0Y a (by omega) (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>cases vl gs u w' <;>rfl)
      · exact L.no_alias hnc q Z0Y a (by omega) (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>cases vl gs u w' <;>rfl)
      · exact L.no_alias hnc q Z0Y (m + p) Z39 (fun u=>by
          rw [hq u,hp u];cases vl gs u a <;>cases vl gs u w' <;>rfl)
end ReadersPatCases1
section ReadersPatCases2
variable {n:ℕ} {f:(Fin (n + 1)->Bool)->Bool} {gs:List Gate} {o:ℕ}
theorem isC_reader (hcl:Z4Y (n + 1) gs) (i:Fin (n + 1)) (p:ℕ) (gp:Gate)
    (hgp:gs[p]? =some gp) (hip:(i:ℕ) ∈ gp.inputs) (b:Bool)
    (h:gp.op=GateOp.not \/ b=fixBit gp):IsC n gs i b (n + 1 + p):=by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b,stF_self n gs i b⟩
    · rcases hop with hop | hop <;>rw [hop] at h <;>cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p q:ℕ) (hpq:p≠q) (hp:Reads gs p i) (hq:Reads gs q i)
    (hc:IsC n gs i b (n + 1 + p)):Drop f i b 3 gs.length:=by
  have ZY: ∃ x y:Fin (n + 1)->Bool,f x≠f y:=by
    obtain ⟨x,y,h⟩:=hnc
    exact ⟨_,_,h⟩
  obtain ⟨J,hJp,hJr,hJrc⟩:=L.next i b hnc p (reads_len hp) hc
  have hJq:J≠q:=by
    rintro rfl
    exact L.no_tri ZY p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (Z5m b hp) (Z5m b hq) hJrc
theorem Least.fourth (L:Least (n + 1) f gs o) (i:Fin (n + 1)) (b:Bool)
    (hnc: ∃ x y:Fin (n + 1)->Bool,f (Function.update x i b)≠f (Function.update y i b))
    (p q:ℕ) (hpq:p≠q) (hp:Reads gs p i) (hq:Reads gs q i)
    (hcp:IsC n gs i b (n + 1 + p)) (hcq:IsC n gs i b (n + 1 + q)):
    Drop f i b 4 gs.length:=by
  have ZY: ∃ x y:Fin (n + 1)->Bool,f x≠f y:=by
    obtain ⟨x,y,h⟩:=hnc
    exact ⟨_,_,h⟩
  obtain ⟨J1,h1p,h1r,h1rc⟩:=L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2,h2q,h2r,h2rc⟩:=L.next i b hnc q (reads_len hq) hcq
  have h1q:J1≠q:=by
    rintro rfl
    exact L.no_tri ZY p J1 i hp hq h1r
  have h2p:J2≠p:=by
    rintro rfl
    exact L.no_tri ZY q J2 i hq hp h2r
  by_cases h12:J1=J2
  · have h2r' :Reads gs J1 (n + 1 + q):=by rw [h12];exact h2r
    have h2q' :q<J1:=by rw [h12];exact h2q
    obtain ⟨gJ,hgJ,Zr⟩:=h1r
    obtain ⟨gJ',hgJ',hinq⟩:=h2r'
    have e:gJ' =gJ:=gate_eq hgJ' hgJ rfl
    subst e
    have hcJ:IsC n gs i b (n + 1 + J1):=st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha=>by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a Zr hinq (by omega) ha
        with e | e
      · rw [e];exact hcp
      · rw [e];exact hcq)
    obtain ⟨K,hKJ,_,hKrc⟩:=L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (Z5m b hp) (Z5m b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (Z5m b hp) (Z5m b hq) h1rc h2rc
theorem Least.two_readers (L:Least (n + 1) f gs o) (i:Fin (n + 1))
    (hnc: ∀ b:Bool, ∃ x y:Fin (n + 1)->Bool,
      f (Function.update x i b)≠f (Function.update y i b))
    (p q:ℕ) (hpq:p≠q) (hp:Reads gs p i) (hq:Reads gs q i):Pays f i gs.length:=by
  obtain ⟨gp,hgp,hip⟩:=hp
  obtain ⟨gq,hgq,hiq⟩:=hq
  have hp:Reads gs p i:= ⟨gp,hgp,hip⟩
  have hq:Reads gs q i:= ⟨gq,hgq,hiq⟩
  have cp:=isC_reader L.hcl i p gp hgp hip
  have cq:=isC_reader L.hcl i q gq hgq hiq
  by_cases hnp:gp.op=GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq:gq.op=GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb:fixBit gp=fixBit gq
  · cases hc:fixBit gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb,hc]))),
        L.save2 i true (hnc true) p q hpq (Z5m true hp) (Z5m true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (Z5m false hp)
        (Z5m false hq),L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb,hc])))⟩)
  · have key: ∀ b,Drop f i b 3 gs.length:=by
      intro b
      by_cases hb:b=fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb' :b=fixBit gq:=by
          revert hb hfb
          cases b <;>cases fixBit gp <;>cases fixBit gq <;>simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false,key true⟩
theorem Least.not_two_readers (L:Least (n + 1) f gs o) (i:Fin (n + 1))
    (hnc: ∀ b:Bool, ∃ x y:Fin (n + 1)->Bool,
      f (Function.update x i b)≠f (Function.update y i b))
    (r:ℕ) (g:Gate) (hr:gs[r]? =some g) (hop:g.op=GateOp.not)
    (hin:(i:ℕ) ∈ g.inputs) (p q:ℕ) (hpq:p≠q) (hp:Reads gs p (n + 1 + r))
    (hq:Reads gs q (n + 1 + r)):Drop f i false 3 gs.length /\ Drop f i true 3 gs.length:=by
  have key: ∀ b,Drop f i b 3 gs.length:=by
    intro b
    have hc:=isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr:=reads_lt L.hcl hp
    have hqr:=reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (Z5m b ⟨g,hr,hin⟩)
      (Z5n hp hc) (Z5n hq hc)
  exact ⟨key false,key true⟩
end ReadersPatCases2
end Helpers.Readers
end ReadersPatModule
-- Gate elimination adapted from the upstream ReadersFunnel module,Apache-2.0.
section ReadersFunnelModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
theorem set2_p {m:ℕ} (x:Fin m->Bool) {p q:Fin m} (h:p≠q) (a b:Bool):
    set2 x p a q b p=a:=by
  simp [set2,Function.update_of_ne h]
theorem set2_q {m:ℕ} (x:Fin m->Bool) (p q:Fin m) (a b:Bool):
    set2 x p a q b q=b:=by
  simp [set2]
theorem set2_o {m:ℕ} (x:Fin m->Bool) (p q:Fin m) (a b:Bool) (i:Fin m) (hp:i≠p)
    (hq:i≠q):set2 x p a q b i=x i:=by
  simp [set2,Function.update_of_ne hp,Function.update_of_ne hq]
section ReadersFunnelCases1
variable {n:ℕ} {f:(Fin (n + 1)->Bool)->Bool} {gs:List Gate} {o:ℕ}
end ReadersFunnelCases1
end Helpers.Readers
end ReadersFunnelModule
-- Gate elimination adapted from the upstream ReadersExport module,Apache-2.0.
section ReadersExportModule
namespace Helpers.Readers
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
end Helpers.Readers
end ReadersExportModule
-- Gate elimination adapted from the upstream EdgeFnPlan module,Apache-2.0.
section EdgeFnPlanModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
open PEqualNP.Outside.Guard136950.Helpers.Readers
def rd (N p a w:ℕ):ℕ:=if w<N + p then w else if w=N + p then a else w - 1
def rdel (N p a:ℕ) (gs:List Gate):List Gate:=
  gs.take p ++ (gs.drop (p + 1)).map fun g=> ⟨g.op,g.inputs.map (rd N p a)⟩
def TailOK (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate) (j:ℕ):Prop:=
  ∃ g,gs[j]? =some g /\ (g.op=GateOp.not \/
    (g.op=GateOp.or /\ ∀ x:Fin N->Bool,vl gs x (N + j)=true->F x=true))
def TailGE (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate) (t:ℕ):Prop:=
  t<=gs.length /\ ∀ j,gs.length<=j + t->j<gs.length->TailOK N F gs j
def StmtLift:Prop:=
  ∀ (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate) (o p l h:ℕ) (g:Gate),
    Least N F gs o->(∃ x y:Fin N->Bool,F x≠F y)->
    gs[p]? =some g->g.op=GateOp.or->(g.inputs= [l,h] \/ g.inputs= [h,l])->
    (∀ x:Fin N->Bool,vl gs x h=true->F x=true)->
    Least N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (N + (gs.length - 1)) /\
    (¬ TailOK N F gs p-> ∀ t,TailGE N F gs t->
      TailGE N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (t + 1))
def StmtXMove:Prop:=
  ∀ (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate) (o p p' l q h:ℕ) (g g' :Gate),
    Least N F gs o->(∃ x y:Fin N->Bool,F x≠F y)->p<p' ->
    gs[p]? =some g->g.op=GateOp.and->(g.inputs= [l,h] \/ g.inputs= [h,l])->
    gs[p']? =some g' ->g'.op=GateOp.and->(g'.inputs= [q,h] \/ g'.inputs= [h,q])->
    (∀ x:Fin N->Bool,vl gs x h=false->F x=true)->
    ∃ (gs' :List Gate) (o' :ℕ),Least N F gs' o' /\
      ∀ t,TailGE N F gs t->TailGE N F gs' (t + 2)
def StmtExch:Prop:=
  ∀ (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate) (o h:ℕ) (T:Finset ℕ),
    Z4Y N gs->(∀ x:Fin N->Bool,vl gs x o=F x)->(∃ x y:Fin N->Bool,F x≠F y)->
    (∀ x:Fin N->Bool,vl gs x h=false->F x=true)->
    (∀ t ∈ T,Reads gs t h \/ ∃ (r:ℕ) (g:Gate),gs[r]? =some g /\
      (g.op=GateOp.or \/ g.op=GateOp.not) /\ Reads gs r h /\ Reads gs t (N + r))->
    ∃ (gs' :List Gate) (o' :ℕ),Z4Y N gs' /\ (∀ x:Fin N->Bool,vl gs' x o' =F x) /\
      gs'.length + T.card<=gs.length + 2
def zeroOn {N:ℕ} (D:Finset (Fin N)) (x:Fin N->Bool):Fin N->Bool:=
  fun i=>if i ∈ D then false else x i
structure DeepHyp {N:ℕ} (F:(Fin N->Bool)->Bool) (D:Finset (Fin N)):Prop where
  nc: ∀ y ∈ D, ∀ b:Bool, ∃ x x' :Fin N->Bool,
    F (Function.update x y b)≠F (Function.update x' y b)
  nf: ∀ y ∈ D, ∀ y' ∈ D,y≠y' -> ¬ PairFunnel F y y'
  win: ∀ y ∈ D, ∀ x:Fin N->Bool,F (zeroOn D x)=false->
    ∃ x' :Fin N->Bool,(∀ i,i ∉ D->x' i=x i) /\ x' y=false /\ F x' =false /\
      F (Function.update x' y true)=true
  mono: ∀ x:Fin N->Bool,F (zeroOn D x)=true->F x=true
  zero:F (fun _=>false)=false
def IsLit (N:ℕ) (gs:List Gate) (y:Fin N) (l:ℕ):Prop:=
  l=(y:ℕ) \/ ∃ pn,l=N + pn /\ gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩
def DFree {N:ℕ} (D:Finset (Fin N)) (gs:List Gate) (h:ℕ):Prop:=
  ∀ y ∈ D,y ∉ (Z5t gs (Z5h N)).getD h ∅
def OneReader {N:ℕ} (D:Finset (Fin N)) (gs:List Gate):Prop:=
  (∀ y ∈ D, ∀ p q:ℕ,Reads gs p (y:ℕ)->Reads gs q (y:ℕ)->p=q) /\
  (∀ y ∈ D, ∀ pn:ℕ,gs[pn]? =some ⟨GateOp.not,[(y:ℕ)]⟩->
    ∀ p q:ℕ,Reads gs p (N + pn)->Reads gs q (N + pn)->p=q)
def Front {N:ℕ} (D:Finset (Fin N)) (gs:List Gate) (p:ℕ) (g:Gate) (y:Fin N)
    (l h:ℕ):Prop:=
  gs[p]? =some g /\ (g.op=GateOp.and \/ g.op=GateOp.or) /\
    (g.inputs= [l,h] \/ g.inputs= [h,l]) /\ y ∈ D /\ IsLit N gs y l /\ DFree D gs h
def StmtFront:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o:ℕ),DeepHyp F D->D.Nonempty->Least (n + 1) F gs o->OneReader D gs->
    ∃ (p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),Front D gs p g y l h /\ o≠n + 1 + p
def StmtWin:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),
    DeepHyp F D->Least (n + 1) F gs o->OneReader D gs->Front D gs p g y l h->
    (g.op=GateOp.or-> ∀ x:Fin (n + 1)->Bool,vl gs x h=true->F x=true) /\
    (g.op=GateOp.and->
      (∀ x:Fin (n + 1)->Bool,vl gs x h=false->F x=true) /\ n + 1<=h)
def StmtTwo:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (D:Finset (Fin (n + 1))) (gs:List Gate)
    (o p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),
    DeepHyp F D->Least (n + 1) F gs o->OneReader D gs->Front D gs p g y l h->
    g.op=GateOp.and->(∃ r,r≠p /\ Reads gs r h)->
    ∃ (r:ℕ) (g' :Gate) (q:ℕ),r≠p /\ gs[r]? =some g' /\ g'.op=GateOp.and /\
      (g'.inputs= [q,h] \/ g'.inputs= [h,q]) /\
      ∀ t,Reads gs t h->t=p \/ t=r
def StmtAnd:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (gs:List Gate) (o p ph l:ℕ) (g:Gate)
    (y:Fin (n + 1)),
    Least (n + 1) F gs o->
    (∀ b:Bool, ∃ x x' :Fin (n + 1)->Bool,
      F (Function.update x y b)≠F (Function.update x' y b))->
    Dep F y->gs[p]? =some g->g.op=GateOp.and->
    (g.inputs= [l,n + 1 + ph] \/ g.inputs= [n + 1 + ph,l])->IsLit (n + 1) gs y l->
    ph<gs.length->(∀ t,Reads gs t (n + 1 + ph)->t=p)->
    o≠n + 1 + p->o≠n + 1 + ph->
    (l=(y:ℕ)->Drop F y false 3 gs.length) /\
    (l≠(y:ℕ)->Drop F y true 4 gs.length)
def StmtExt:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (D:Finset (Fin (n + 1))) (s:ℕ),
    DeepHyp F D->D.Nonempty->HasCircuitSize (n + 1) F s->
    ∃ (gs:List Gate) (o:ℕ),Least (n + 1) F gs o /\ gs.length<=s /\
      (¬ OneReader D gs \/
        ∃ (p:ℕ) (g:Gate) (y:Fin (n + 1)) (l h:ℕ),Front D gs p g y l h /\
          g.op=GateOp.and /\ n + 1<=h /\ o≠n + 1 + p /\ ∀ t,Reads gs t h->t=p)
def StmtML:Prop:=
  ∀ (n:ℕ) (F:(Fin (n + 1)->Bool)->Bool) (D:Finset (Fin (n + 1))) (s:ℕ),
    DeepHyp F D->D.Nonempty->HasCircuitSize (n + 1) F s->
    ∃ y ∈ D,
      (∃ s' :ℕ,s' + 3<=s /\
        HasCircuitSize (n + 1) (fun x=>F (Function.update x y false)) s') \/
      (∃ s' :ℕ,s' + 4<=s /\
        HasCircuitSize (n + 1) (fun x=>F (Function.update x y true)) s')
end EdgeFn
end EdgeFnPlanModule
-- Gate elimination adapted from the upstream EdgeFnModel module,Apache-2.0.
section EdgeFnModelModule
namespace EdgeFn
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.Guard136950.Helpers
open PEqualNP.Outside.Guard136950.Helpers.Readers
theorem rdel_length (N p a:ℕ) (gs:List Gate) (hp:p<gs.length):
    (rdel N p a gs).length + 1=gs.length:=by
  simp [rdel];omega
theorem rdel_get_lt (N p a:ℕ) (gs:List Gate) (hp:p<gs.length) (j:ℕ) (hj:j<p):
    (rdel N p a gs)[j]? =gs[j]? :=by
  unfold rdel
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_take_of_lt hj]
theorem rdel_get_ge (N p a:ℕ) (gs:List Gate) (hp:p<gs.length) (j:ℕ) (hj:p<=j):
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g=>(⟨g.op,g.inputs.map (rd N p a)⟩:Gate):=by
  unfold rdel
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_take,List.getElem?_map,List.getElem?_drop]
  congr 2
  omega
theorem vl_append_lt {N:ℕ} (gs gs' :List Gate) (x:Fin N->Bool) (w:ℕ)
    (hw:w<N + gs.length):vl (gs ++ gs') x w=vl gs x w:=by
  unfold vl
  rw [Z5B,Z5f _ _ w (by rw [Z5j];simp;omega)]
theorem rd_lt (N p a w:ℕ) (hw:w<N + p):rd N p a w=w:=by
  simp [rd,hw]
theorem rd_eq (N p a:ℕ):rd N p a (N + p)=a:=by
  simp [rd]
theorem rd_gt (N p a w:ℕ) (hw:N + p<w):rd N p a w=w - 1:=by
  unfold rd
  split_ifs <;>omega
theorem rdel_clean (N p a:ℕ) (gs:List Gate) (hcl:Z4Y N gs) (hp:p<gs.length)
    (ha:a<N + p):Z4Y N (rdel N p a gs):=by
  intro j g hj
  by_cases hjp:j<p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0,hg0,rfl⟩:=Option.map_eq_some_iff.1 hj
    have hc:=hcl (j + 1) g0 hg0
    have Z2b: ∀ i,i<N + (j + 1)->rd N p a i<N + j:=by
      intro i hi
      unfold rd
      split_ifs <;>omega
    rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
    · exact Or.inl ⟨h1,rd N p a i,Z2b i hi,by simp [h2]⟩
    · exact Or.inr ⟨h1,rd N p a i,rd N p a k,Z2b i hi,Z2b k hk,by simp [h2]⟩
theorem Z5o (N p a:ℕ) (gs:List Gate) (hcl:Z4Y N gs) (hp:p<gs.length)
    (ha:a<N + p) (x:Fin N->Bool):
    ∀ w:ℕ,w<N + p->vl (rdel N p a gs) x w=vl gs x w:=by
  have Zu:=rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    intro hw
    by_cases hwN:w<N
    · rw [Z5z _ x w hwN,Z5z _ x w hwN]
    · obtain ⟨j,rfl⟩: ∃ j,w=N + j:= ⟨w - N,by omega⟩
      have hj:j<p:=by omega
      obtain ⟨g,hg⟩: ∃ g,gs[j]? =some g:= ⟨gs[j],List.getElem?_eq_getElem (by omega)⟩
      have hg' :(rdel N p a gs)[j]? =some g:=by rw [rdel_get_lt N p a gs hp j hj,hg]
      rw [Z5y _ Zu x j g hg',Z5y _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have:=(hcl j g hg).lt i hi;omega)
theorem rdel_all (N p a:ℕ) (gs:List Gate) (hcl:Z4Y N gs) (hp:p<gs.length)
    (ha:a<N + p) (x:Fin N->Bool) (hx:vl gs x (N + p)=vl gs x a):
    ∀ w:ℕ,vl (rdel N p a gs) x (rd N p a w)=vl gs x w:=by
  have Zu:=rdel_clean N p a gs hcl hp ha
  have Z3:=rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih=>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact Z5o N p a gs hcl hp ha x w hw
    · rw [rd_eq,hx]
      exact Z5o N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j,rfl⟩: ∃ j,w=N + (j + 1):= ⟨w - N - 1,by omega⟩
      have e:N + (j + 1) - 1=N + j:=by omega
      rw [e]
      by_cases hjl:j + 1<gs.length
      · obtain ⟨g,hg⟩: ∃ g,gs[j + 1]? =some g:= ⟨gs[j + 1],List.getElem?_eq_getElem hjl⟩
        have hg' :(rdel N p a gs)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
          rw [rdel_get_ge N p a gs hp j (by omega),hg];rfl
        rw [Z5y _ Zu x j _ hg',Z5y _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [Z5x _ x _ (by omega),Z5x _ x _ (by omega)]
theorem TailGE.zero (N:ℕ) (F:(Fin N->Bool)->Bool) (gs:List Gate):TailGE N F gs 0:=
  ⟨Nat.zero_le _,fun j h1 h2=>absurd h2 (by omega)⟩
theorem TailGE.mono {N:ℕ} {F:(Fin N->Bool)->Bool} {gs:List Gate} {t t' :ℕ}
    (h:TailGE N F gs t) (ht:t' <=t):TailGE N F gs t' :=
  ⟨le_trans ht h.1,fun j h1 h2=>h.2 j (by omega) h2⟩
theorem TailGE.le {N:ℕ} {F:(Fin N->Bool)->Bool} {gs:List Gate} {t:ℕ}
    (h:TailGE N F gs t):t<=gs.length:=h.1
theorem TailGE.lt_of_not {N:ℕ} {F:(Fin N->Bool)->Bool} {gs:List Gate} {t p:ℕ}
    (h:TailGE N F gs t) (hp:p<gs.length) (hn: ¬ TailOK N F gs p):p + t<gs.length:=by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem Z5v (N:ℕ) (F:(Fin N->Bool)->Bool) (gs new:List Gate) (p a t:ℕ)
    (S:(Fin N->Bool)->Prop) (hcl:Z4Y N gs) (hp:p<gs.length) (ha:a<N + p)
    (ht:TailGE N F gs t) (hpt:p + t<gs.length)
    (hS: ∀ x,S x->vl gs x (N + p)=vl gs x a) (hF: ∀ x, ¬ S x->F x=true)
    (ZK: ∀ i,i<new.length->TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)):
    TailGE N F (rdel N p a gs ++ new) (t + new.length):=by
  have Z3:=rdel_length N p a gs hp
  have hl' :(rdel N p a gs ++ new).length=gs.length - 1 + new.length:=by
    simp;omega
  refine ⟨by rw [hl'];omega, ?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj:gs.length - 1<=j
  · have:=ZK (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1))=j by omega] at this
  · have hok:=ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g,hg,hop⟩:=hok
    have hj' :(rdel N p a gs ++ new)[j]? =some ⟨g.op,g.inputs.map (rd N p a)⟩:=by
      rw [List.getElem?_append_left (by omega),rdel_get_ge N p a gs hp j (by omega),hg];rfl
    refine ⟨_,hj', ?_⟩
    rcases hop with hop | ⟨hop,Z0G⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop,fun x hx=> ?_⟩
      by_cases hSx:S x
      · apply Z0G x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega),show N + (j + 1) - 1=N + j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N:ℕ} {F:(Fin N->Bool)->Bool} {gs gs0:List Gate} {o o0:ℕ}
    (h0:Least N F gs0 o0) (hcl:Z4Y N gs) (hev: ∀ x,vl gs x o=F x)
    (hle:gs.length<=gs0.length):Least N F gs o:=
  ⟨hcl,hev,fun gs' o' hc he=>le_trans hle (h0.hmin gs' o' hc he)⟩
end EdgeFn
end EdgeFnModelModule
namespace Guard
open PEqualNP.CircuitLowerBounds Helpers Helpers.Readers EdgeFn

theorem protectedPair {N : ℕ} {F : (Fin N→Bool)→Bool} {gs : List Gate} {o : ℕ}
 (L : Least N F gs o) (oBack : o<N+gs.length)
 (p q a b z : ℕ) (pq : p<q) (inQ : q<gs.length)
 (aBack : a<N+p) (bBack : b<N+q) (zBack : z<N+p)
 (safe : ∀ x : Fin N→Bool,vl gs x z=true → F x=true)
 (first : ∀ x : Fin N→Bool,vl gs x z=false → vl gs x (N+p)=vl gs x a)
 (second : ∀ x : Fin N→Bool,vl gs x z=false → vl gs x (N+q)=vl gs x b) : False := by
 let s := rdel N q b gs
 let t := rdel N p a s
 let u := rd N p a (rd N q b o)
 let c := t++[⟨.or,[u,z]⟩]
 have sl : s.length+1=gs.length := rdel_length N q b gs inQ
 have pp : p<s.length := by omega
 have tl : t.length+1=s.length := rdel_length N p a s pp
 have sc : Z4Y N s := rdel_clean N q b gs L.hcl inQ bBack
 have tc : Z4Y N t := rdel_clean N p a s sc pp aBack
 have ub : u<N+t.length := by
  dsimp [u,rd]
  split_ifs <;> omega
 have zb : z<N+t.length := by omega
 have cc : Z4Y N c := by
  intro i g hi
  by_cases inT : i<t.length
  · rw [show c=t++[⟨.or,[u,z]⟩] from rfl,List.getElem?_append_left inT] at hi
    exact tc i g hi
  · rw [show c=t++[⟨.or,[u,z]⟩] from rfl,List.getElem?_append_right (by omega)] at hi
    obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp hi
    simp at len
    have ii : i=t.length := by omega
    subst i
    simp at eq
    subst g
    exact Or.inr ⟨Or.inr rfl,u,z,ub,zb,rfl⟩
 have last : c[t.length]?=some ⟨.or,[u,z]⟩ := by simp [c]
 have always (x : Fin N→Bool) (j : ℕ) (early : j<N+p) : vl t x j=vl gs x j :=
  (Z5o N p a s sc pp aBack x j early).trans (Z5o N q b gs L.hcl inQ bBack x j (by omega))
 have exacts (x : Fin N→Bool) : vl c x (N+t.length)=F x := by
  rw [Z5y _ cc x _ _ last]
  have zval : vl c x z=vl gs x z := (vl_append_lt t _ x z zb).trans (always x z zBack)
  have oval : vl c x u=vl t x u := vl_append_lt t _ x u ub
  simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,id,Bool.or_false,zval,oval]
  cases hx : vl gs x z with
  | true => simp [safe x hx]
  | false =>
   have qa := rdel_all N q b gs L.hcl inQ bBack x (second x hx)
   have same : vl s x (N+p)=vl s x a := by
    rw [Z5o N q b gs L.hcl inQ bBack x (N+p) (by omega),
     Z5o N q b gs L.hcl inQ bBack x a (by omega)]
    exact first x hx
   have pa := rdel_all N p a s sc pp aBack x same
   have eq : vl t x u=vl gs x o := (pa (rd N q b o)).trans (qa o)
   simp [eq,L.hev x]
 have no := L.hmin c (N+t.length) cc exacts
 simp only [c,List.length_append,List.length_cons,List.length_nil] at no
 omega
end Guard
end PEqualNP.Outside.Guard136950
