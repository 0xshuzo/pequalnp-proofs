import PEqualNP.Defs
namespace PEqualNP.Outside.Leaf136904

-- Designated-input elimination from 6496e9ec3ec918a1a1af125121957f23d8defc73:lean/PEqualNP/Outside/L_meta_574.lean, under local namespaces.
-- The generic circuit restriction results below are adapted from the cited project modules.
open PEqualNP.MetaComplexity

-- Shared results from PEqualNP.MetaComplexity.Helpers.Shannon.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def zz0 (gs:List Gate) (w:List Bool):List Bool:=
  gs.foldl (fun w g=> w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) w

theorem zz7 (gs gs':List Gate) (w:List Bool):
    zz0 (gs ++ gs') w=zz0 gs' (zz0 gs w):=by
  simp [zz0,List.foldl_append]

theorem wiresFrom_prefix (gs:List Gate): ∀ w:List Bool,
    ∃ t:List Bool,zz0 gs w=w ++ t ∧ t.length=gs.length:=by
  induction gs with
  | nil=> intro w; exact ⟨[],by simp [zz0],rfl⟩
  | cons g gs ih=>
    intro w
    obtain ⟨t,ht,hl⟩ :=ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i=> w.getD i false) ::t, ?_,by simp [hl]⟩
    have:zz0 (g ::gs) w
        =zz0 gs (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]):=rfl
    rw [this,ht]; simp

theorem zz5 (gs:List Gate) (w:List Bool):
    (zz0 gs w).length=w.length + gs.length:=by
  obtain ⟨t,ht,hl⟩ :=wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem zzd (gs:List Gate) (w:List Bool) (i:ℕ) (h:i < w.length):
    (zz0 gs w).getD i false=w.getD i false:=by
  obtain ⟨t,ht,_⟩ :=wiresFrom_prefix gs w
  rw [ht,List.getD_append _ _ _ _ h]

def Ok (g:Gate):Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Support.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

variable {n:ℕ}

theorem zz9 {α:Type} (L:List α) (S d:α) (j:ℕ) (h:j ≠ L.length):
    (L ++ [S]).getD j d=L.getD j d:=by
  by_cases hj:j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem zzb {α:Type} (L:List α) (S d:α):(L ++ [S]).getD L.length d=S:=by
  simp

def gateSupp (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n):=
  (g.inputs.map fun a=> L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l:List ℕ) (F:ℕ → Finset (Fin n)) (i:Fin n):
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
  induction l with
  | nil=> simp
  | cons b l ih=> simp [ih]

theorem mem_gateSupp (L:List (Finset (Fin n))) (g:Gate) (i:Fin n):
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def zz2 (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)):=
  gs.foldl (fun L g=> L ++ [gateSupp L g]) L

def zz1 (n:ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n=> {i}

def Agree (x y:Fin n → Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop:=
  L.length=w.length ∧ w.length=w'.length ∧
    ∀ j:ℕ,(∀ i ∈ L.getD j ∅,x i=y i) → w.getD j false=w'.getD j false

theorem zz18 (x y:Fin n → Bool) (gs:List Gate):
    ∀ (L:List (Finset (Fin n))) (w w':List Bool),Agree x y L w w' →
      Agree x y (zz2 gs L) (zz0 gs w) (zz0 gs w'):=by
  induction gs with
  | nil=> intro L w w' h; exact h
  | cons g gs ih=>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩ :=h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i=> w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2], ?_⟩
    intro j hj
    by_cases hjl:j=L.length
    · subst hjl
      rw [zzb] at hj
      rw [h1,zzb,h2,zzb]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi=> hj i ((mem_gateSupp L g i).2 ⟨a,ha,hi⟩))
    · rw [zz9 _ _ _ _ hjl] at hj
      rw [zz9 _ _ _ _ (by omega),zz9 _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y:Fin n → Bool):
    Agree x y (zz1 n) (List.ofFn x) (List.ofFn y):=by
  refine ⟨by simp [zz1],by simp, ?_⟩
  intro j hj
  by_cases hjn:j < n
  · have hx:x ⟨j,hjn⟩ =y ⟨j,hjn⟩ :=hj _ (by simp [zz1,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Elim.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def NOk (g:Gate):Prop:=Ok g ∧ (g.op=GateOp.not → g.inputs.length ≤ 1)

abbrev Stat:=Bool ⊕ ℕ

def Stat.val (w:List Bool):Stat → Bool
  | Sum.inl c=> c
  | Sum.inr j=> w.getD j false

def Stat.Valid (m:ℕ):Stat → Prop
  | Sum.inl _=> True
  | Sum.inr j=> j < m

def simpNot (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl true)
  | Sum.inl c ::_=> (none,Sum.inl (!c))
  | Sum.inr j ::_=> (some ⟨GateOp.not,[j]⟩,Sum.inr m)

def simpAnd (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl true)
  | [Sum.inl c]=> (none,Sum.inl c)
  | [Sum.inr j]=> (none,Sum.inr j)
  | [Sum.inl c,Sum.inl d]=> (none,Sum.inl (c && d))
  | [Sum.inl c,Sum.inr j]=> (none,bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j,Sum.inl c]=> (none,bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j,Sum.inr k]=> (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
  | _=> (none,Sum.inl false)

def simpOr (m:ℕ):List Stat → Option Gate × Stat
  | []=> (none,Sum.inl false)
  | [Sum.inl c]=> (none,Sum.inl c)
  | [Sum.inr j]=> (none,Sum.inr j)
  | [Sum.inl c,Sum.inl d]=> (none,Sum.inl (c || d))
  | [Sum.inl c,Sum.inr j]=> (none,bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j,Sum.inl c]=> (none,bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j,Sum.inr k]=> (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
  | _=> (none,Sum.inl false)

def simplify (op:GateOp) (m:ℕ) (ins:List Stat):Option Gate × Stat:=
  match op with
  | GateOp.and=> simpAnd m ins
  | GateOp.or=> simpOr m ins
  | GateOp.not=> simpNot m ins
  | _=> (none,Sum.inl false)

theorem simplify_count (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (hc: ∃ c,Sum.inl c ∈ ins):
    (simplify op m ins).1=none:=by
  obtain ⟨c,hc⟩ :=hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpAnd]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify,simpOr]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]

theorem simplify_sound (op:GateOp) (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not)
    (w:List Bool) (ins:List Stat) (hlen:ins.length ≤ 2)
    (hv: ∀ s ∈ ins,s.Valid w.length):
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (zz0 (simplify op w.length ins).1.toList w)
      =op.eval (ins.map (Stat.val w)):=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpAnd,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify,simpOr,Stat.Valid,Stat.val,GateOp.eval,zz0]
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · simp [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [simplify,simpNot,Stat.Valid,Stat.val,GateOp.eval,zz0]

def zz4 (n:ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate:=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList)

def elim (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate:=
  gs.foldl (zz4 n) acc

theorem zz13 {α:Type} (L:List α) (S d:α) (k:ℕ) (h:L.length=k):
    (L ++ [S]).getD k d=S:=by
  subst h; simp

theorem elim_getD (n k:ℕ) (d:Stat) (gs:List Gate): ∀ acc:List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d=acc.1.getD k d:=by
  induction gs with
  | nil=> intro acc _; rfl
  | cons g gs ih=>
    intro acc hk
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,ih (zz4 n acc g) (by simp [zz4]; omega)]
    exact zz9 _ _ _ _ (by omega)

theorem toList_length_le {α:Type} (o:Option α):o.toList.length ≤ 1:=by
  cases o <;> simp

theorem elim_len (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length:=by
  induction gs with
  | nil=> intro acc; simp [elim]
  | cons g gs ih=>
    intro acc
    have h1:=ih (zz4 n acc g)
    have h2:(zz4 n acc g).2.length ≤ acc.2.length + 1:=by
      simp only [zz4,List.length_append]
      have:=toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1
      omega
    have h3:elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl
    rw [h3,List.length_cons]; omega

theorem Stat.valid_mono {m m':ℕ} (h:m ≤ m'): ∀ s:Stat,s.Valid m → s.Valid m'
  | Sum.inl _,_=> trivial
  | Sum.inr _,hj=> lt_of_lt_of_le hj h

theorem Stat.val_append (w t:List Bool): ∀ s:Stat,s.Valid w.length →
    s.val (w ++ t)=s.val w
  | Sum.inl _,_=> rfl
  | Sum.inr _,hj=> List.getD_append _ _ _ _ hj

def Inv (n:ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop:=
  acc.1.length=w.length ∧ ∀ i:ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (zz0 acc.2 y)=w.getD i false

theorem inv_elim (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Inv n y (zz0 gs w) (elim n gs acc):=by
  induction gs with
  | nil=> intro w acc _ h; exact h
  | cons g gs ih=>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]) (zz4 n acc g)
      (fun g' hg'=> hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl,hi⟩ :=h
    set w':=zz0 acc.2 y with hw'
    have lw':w'.length=n + acc.2.length:=by rw [hw',zz5,hy]
    set ins:=g.inputs.map fun i=> acc.1.getD i (Sum.inl false) with hins
    have hgok:=hok g List.mem_cons_self
    have hs:=simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩ :=List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r:=simplify g.op (n + acc.2.length) ins with hr
    have hvals:ins.map (Stat.val w')=g.inputs.map fun i=> w.getD i false:=by
      rw [hins,List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew:zz0 (acc.2 ++ r.1.toList) y=zz0 r.1.toList w':=by
      rw [zz7]
    obtain ⟨t,ht,htl⟩ :=wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [zz4,hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (zz0 (acc.2 ++ r.1.toList) y)=_
    rw [hnew,List.length_append, ← Nat.add_assoc]
    by_cases hil:i=acc.1.length
    · subst hil
      rw [zzb,hl,zzb]
      exact ⟨hs.1,by rw [hs.2,hvals]⟩
    · rw [zz9 _ _ _ _ hil,zz9 _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n:ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate):
    elim n (g ::gs) acc=elim n gs (zz4 n acc g):=rfl

theorem elim_append (n:ℕ) (pre post:List Gate) (acc:List Stat × List Gate):
    elim n (pre ++ post) acc=elim n post (elim n pre acc):=by
  simp [elim,List.foldl_append]

theorem elim_fst_len (n:ℕ) (gs:List Gate): ∀ acc:List Stat × List Gate,
    (elim n gs acc).1.length=acc.1.length + gs.length:=by
  induction gs with
  | nil=> intro acc; rfl
  | cons g gs ih=>
    intro acc
    rw [elim_cons,ih]
    simp only [zz4,List.length_append,List.length_cons,List.length_nil]
    omega

theorem simplify_const (op:GateOp) (m:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (hnot:op=GateOp.not → ins.length ≤ 1) (b:Bool)
    (hand:op=GateOp.and → b=false) (hor:op=GateOp.or → b=true)
    (hc:Sum.inl b ∈ ins): ∃ c,(simplify op m ins).2=Sum.inl c:=by
  rcases hop with rfl | rfl | rfl
  · have:=hand rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpAnd]
  · have:=hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify,simpOr]
  · have:=hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [simplify,simpNot]

theorem elimStep_none (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c):
    (zz4 n acc g).2.length=acc.2.length:=by
  have hnone:(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1=none:=by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList).length=_
  rw [hnone]; simp

def zzf (g:Gate):Bool:=
  match g.op with
  | GateOp.or=> true
  | _=> false

theorem elimStep_const (n:ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k:ℕ)
    (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (zzf g)):
    ∃ c,(zz4 n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
  have e:(zz4 n acc g).1.getD acc.1.length (Sum.inl false)
      =(simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).2:=zzb _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h=> by simpa using hg.2 h)
    (zzf g)
  · intro h; simp [zzf,h]
  · intro h; simp [zzf,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩

theorem suppsFrom_append {n:ℕ} (pre post:List Gate) (L:List (Finset (Fin n))):
    zz2 (pre ++ post) L=zz2 post (zz2 pre L):=by
  simp [zz2,List.foldl_append]

theorem length_suppsFrom {n:ℕ} (gs:List Gate): ∀ L:List (Finset (Fin n)),
    (zz2 gs L).length=L.length + gs.length:=by
  induction gs with
  | nil=> intro L; rfl
  | cons g gs ih=>
    intro L
    have h:zz2 (g ::gs) L=zz2 gs (L ++ [gateSupp L g]):=rfl
    rw [h,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity3.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def CleanGate (m:ℕ) (g:Gate):Prop:=
  (g.op=GateOp.not ∧ ∃ j,j < m ∧ g.inputs=[j]) ∨
  ((g.op=GateOp.and ∨ g.op=GateOp.or) ∧ ∃ j k,j < m ∧ k < m ∧ g.inputs=[j,k])

def zz3 (m:ℕ) (gs:List Gate):Prop:=
  ∀ (p:ℕ) (g:Gate),gs[p]? =some g → CleanGate (m + p) g

theorem CleanGate.nok {m:ℕ} {g:Gate} (h:CleanGate m g):NOk g:=by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m:ℕ} {g:Gate} (h:CleanGate m g): ∀ a ∈ g.inputs,a < m:=by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m:ℕ) (gs:List Gate) (h:zz3 m gs): ∀ g ∈ gs,NOk g:=by
  intro g hg
  obtain ⟨p,hp⟩ :=List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op:GateOp) (m:ℕ) (ins:List Stat) (hv: ∀ s ∈ ins,s.Valid m):
    ∀ g ∈ (simplify op m ins).1,CleanGate m g:=by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl,_,_, ?_, ?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [simpNot] at hg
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

theorem clean_elim (n:ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate):
    ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      zz3 n acc.2 → zz3 n (elim n gs acc).2:=by
  induction gs with
  | nil=> intro w acc _ _ h; exact h
  | cons g gs ih=>
    intro w acc hok hinv hcl
    have hinv':Inv n y (zz0 [g] w) (zz4 n acc g):=
      inv_elim n y hy [g] w acc (fun g' hg'=> hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (zz4 n acc g) (fun g' hg'=> hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp':(acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i=> acc.1.getD i (Sum.inl false))).1.toList)[p]? =some g':=hp
    by_cases hlt:p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0,hmem⟩ :=toList_getElem? _ _ _ hp'
      have hpl:p=acc.2.length:=by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs=> by
        obtain ⟨a,_,rfl⟩ :=List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def HasClean (n:ℕ) (f:(Fin n → Bool) → Bool) (s:ℕ):Prop:=
  ∃ (gs:List Gate) (o:ℕ),zz3 n gs ∧ gs.length ≤ s ∧
    ∀ x:Fin n → Bool,(zz0 gs (List.ofFn x)).getD o false=f x

def zz6 (n:ℕ):List Stat:=List.ofFn (fun i:Fin n=> Sum.inr i)

theorem inv_id (n:ℕ) (y:Fin n → Bool):
    Inv n (List.ofFn y) (List.ofFn y) (zz6 n,[]):=by
  refine ⟨by simp [zz6], ?_⟩
  intro i
  by_cases hlt:i < n
  · simp [zz6,hlt,Stat.Valid,Stat.val,zz0]
  · rw [List.getD_eq_default _ _ (by simp [zz6]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩

theorem clean_of (n:ℕ) (f:(Fin n → Bool) → Bool) (s:ℕ)
    (hnc: ∃ y y':Fin n → Bool,f y ≠ f y') (h:HasCircuitSize n f s):HasClean n f s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=h
  have hsz':C.gates.length ≤ s:=hsz
  have hok: ∀ g ∈ C.gates,Ok g:=ok
  set acc:=elim n C.gates (zz6 n,[]) with hacc
  have hinv: ∀ y:Fin n → Bool,
      Inv n (List.ofFn y) (zz0 C.gates (List.ofFn y)) acc:=
    fun y=> inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval: ∀ y:Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (zz0 acc.2 (List.ofFn y))=f y:=by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst:acc.1.getD C.output (Sum.inl false) with
  | inl c=>
    exfalso
    obtain ⟨y,y',hne⟩ :=hnc
    apply hne
    rw [← hval y, ← hval y',hst]; rfl
  | inr j=>
    refine ⟨acc.2,j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _:Fin n=> false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have:=elim_len n C.gates (zz6 n,[])
      rw [← hacc] at this
      simp only [List.length_nil,zero_add] at this
      omega
    · intro y
      have:=hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α:Type} (m:ℕ) (F:Fin m → α) (d:α) (j:Fin m):
    (List.ofFn F).getD j d=F j:=by
  simp

def zz10 (n:ℕ) (i:Fin (n + 1)) (b:Bool):List Stat:=
  List.ofFn (Fin.insertNth i (Sum.inl b) (fun k:Fin n=> Sum.inr k):Fin (n + 1) → Stat)

theorem zz15 (n:ℕ) (i:Fin (n + 1)) (b:Bool):(zz10 n i b).length=n + 1:=by
  simp [zz10]

theorem statAt_at (n:ℕ) (i:Fin (n + 1)) (b:Bool):
    (zz10 n i b).getD i (Sum.inl false)=Sum.inl b:=by
  rw [zz10,getD_ofFn,Fin.insertNth_apply_same]

theorem statAt_above (n:ℕ) (i:Fin (n + 1)) (b:Bool) (k:Fin n):
    (zz10 n i b).getD (i.succAbove k) (Sum.inl false)=Sum.inr (k:ℕ):=by
  rw [zz10,getD_ofFn,Fin.insertNth_apply_succAbove]

theorem inv_at (n:ℕ) (i:Fin (n + 1)) (b:Bool) (y:Fin n → Bool):
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool))
      (zz10 n i b,[]):=by
  refine ⟨by simp [zz10], ?_⟩
  have key: ∀ j:Fin (n + 1),
      ((zz10 n i b).getD j (Sum.inl false)).Valid (n + 0) ∧
      ((zz10 n i b).getD j (Sum.inl false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool)).getD j false:=by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [statAt_at,getD_ofFn,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [statAt_above,getD_ofFn,Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k:ℕ) < n + 0
        have:=k.isLt
        omega
      · show (List.ofFn y).getD k false=y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt:j < n + 1
  · exact key ⟨j,hlt⟩
  · show ((zz10 n i b).getD j (Sum.inl false)).Valid (n + 0) ∧
      ((zz10 n i b).getD j (Sum.inl false)).val (List.ofFn y)
        =(List.ofFn (Fin.insertNth i b y:Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [zz15]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial,rfl⟩

def stF (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Stat:=
  (elim n gs (zz10 n i b,[])).1.getD a (Sum.inl false)

theorem stF_self (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):
    stF n gs i b i=Sum.inl b:=by
  show (elim n gs (zz10 n i b,[])).1.getD i (Sum.inl false)=_
  rw [elim_getD n i _ gs _ (by
    show (i:ℕ) < (zz10 n i b).length
    rw [zz15]; exact i.isLt)]
  exact statAt_at n i b

theorem split_at {α:Type}: ∀ (l:List α) (p:ℕ) (g:α),l[p]? =some g →
    ∃ pre post,l=pre ++ g ::post ∧ pre.length=p:=by
  intro l
  induction l with
  | nil=> intro p g h; simp at h
  | cons x l ih=>
    intro p g h
    cases p with
    | zero=>
      simp at h
      subst h
      exact ⟨[],l,rfl,rfl⟩
    | succ p=>
      simp at h
      obtain ⟨pre,post,rfl,rfl⟩ :=ih p g h
      exact ⟨x ::pre,post,rfl,rfl⟩

theorem zz17 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a ≤ acc.1.length + pre.length):
    (elim n (pre ++ g ::post) acc).1.getD a d=(zz4 n (elim n pre acc) g).1.getD a d:=by
  rw [elim_append,elim_cons,elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append,elim_fst_len,List.length_singleton]; omega)]

theorem zz16 (n:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (acc:List Stat × List Gate) (a:ℕ) (d:Stat) (h:a < acc.1.length + pre.length):
    (elim n (pre ++ g ::post) acc).1.getD a d=(elim n pre acc).1.getD a d:=by
  rw [zz17 n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d=_
  exact zz9 _ _ _ _ (by rw [elim_fst_len]; omega)

theorem const_of_read (n:ℕ) (gs:List Gate) (acc:List Stat × List Gate) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hg:NOk g) (a:ℕ) (ha:a ∈ g.inputs)
    (hlt:a < acc.1.length + p)
    (hc:(elim n gs acc).1.getD a (Sum.inl false)=Sum.inl (zzf g)):
    ∃ c,(elim n gs acc).1.getD (acc.1.length + p) (Sum.inl false)=Sum.inl c:=by
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  rw [zz16 n pre g post acc a _ hlt] at hc
  obtain ⟨c,hc'⟩ :=elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [zz17 n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'

theorem elim_count (n:ℕ) (acc:List Stat × List Gate): ∀ gs:List Gate,
    (∀ g ∈ gs,NOk g) → ∀ S:Finset ℕ,
    (∀ p ∈ S, ∃ g,gs[p]? =some g ∧ ∃ a ∈ g.inputs,a < acc.1.length + p ∧
        ∃ c,(elim n gs acc).1.getD a (Sum.inl false)=Sum.inl c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length:=by
  intro gs
  induction gs using List.reverseRecOn with
  | nil=>
    intro _ S hS
    have hE:S= ∅ :=by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩ :=hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih=>
    intro hok S hS
    have hstep:elim n (gs ++ [g]) acc=zz4 n (elim n gs acc) g:=by
      rw [elim_append]; rfl
    have hpre: ∀ (a:ℕ) (d:Stat),a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d=(elim n gs acc).1.getD a d:=
      fun a d h=> zz16 n gs g [] acc a d h
    have hok': ∀ g' ∈ gs,NOk g':=fun g' h=> hok g' (List.mem_append_left _ h)
    have ih':=ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne,hpS⟩ :=Finset.mem_erase.1 hp
      obtain ⟨g',hg',a,ha,hlt,c,hc⟩ :=hS p hpS
      have hpl:p < gs.length:=by
        obtain ⟨h1,_⟩ :=List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append,List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g',hg',a,ha,hlt,c,hc⟩)
    rw [hstep,List.length_append,List.length_singleton]
    by_cases hin:gs.length ∈ S
    · obtain ⟨g',hg',a,ha,hlt,c,hc⟩ :=hS _ hin
      have hgg:g'=g:=by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2:=elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard:=Finset.card_erase_of_mem hin
      have hpos:1 ≤ S.card:=Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2:(zz4 n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1:=by
        simp only [zz4,List.length_append]
        have:=toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i=> (elim n gs acc).1.getD i (Sum.inl false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega

def RC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (p:ℕ):Prop:=
  ∃ g,gs[p]? =some g ∧ ∃ a ∈ g.inputs, ∃ c,stF n gs i b a=Sum.inl c

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.Parity4.

namespace PendantHelpers

open PEqualNP.CircuitLowerBounds

def vl {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (j:ℕ):Bool:=
  (zz0 gs (List.ofFn u)).getD j false

theorem zz8 {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (j:ℕ) (h:j < k):
    vl gs u j=u ⟨j,h⟩ :=by
  unfold vl
  rw [zzd gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j,h⟩

theorem zza {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g):
    vl gs u (k + p)=g.op.eval (g.inputs.map (vl gs u)):=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  have hwl:(zz0 pre (List.ofFn u)).length=k + pre.length:=by
    rw [zz5]; simp
  have e:zz0 (pre ++ g ::post) (List.ofFn u)
      =zz0 post (zz0 pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i=> (zz0 pre (List.ofFn u)).getD i false)]):=by
    rw [zz7]; rfl
  have full: ∀ j,j < k + pre.length →
      (zz0 (pre ++ g ::post) (List.ofFn u)).getD j false
        =(zz0 pre (List.ofFn u)).getD j false:=by
    intro j hj
    rw [e,zzd _ _ j (by simp [hwl]; omega),zz9 _ _ _ _ (by omega)]
  have top:(zz0 (pre ++ g ::post) (List.ofFn u)).getD (k + pre.length) false
      =g.op.eval (g.inputs.map fun i=> (zz0 pre (List.ofFn u)).getD i false):=by
    rw [e,zzd _ _ _ (by simp [hwl]),zz13 _ _ _ _ hwl]
  show (zz0 (pre ++ g ::post) (List.ofFn u)).getD (k + pre.length) false
    =g.op.eval (g.inputs.map fun j=> (zz0 (pre ++ g ::post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem vl_congr {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u u':Fin k → Bool) (p:ℕ)
    (g:Gate) (hp:gs[p]? =some g) (h: ∀ a ∈ g.inputs,vl gs u a=vl gs u' a):
    vl gs u (k + p)=vl gs u' (k + p):=by
  rw [zza gs hcl u p g hp,zza gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h

theorem vl_abs {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (p:ℕ) (g:Gate)
    (hp:gs[p]? =some g) (hop:g.op=GateOp.and ∨ g.op=GateOp.or) (w:ℕ)
    (hw:w ∈ g.inputs) (hv:vl gs u w=zzf g):vl gs u (k + p)=zzf g:=by
  rw [zza gs hcl u p g hp]
  rcases hop with h | h
  · have hf:zzf g=false:=by simp [zzf,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id=false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf:zzf g=true:=by simp [zzf,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id=true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩

theorem agree_B {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u u':Fin k → Bool)
    (B:ℕ → Prop) (L:ℕ) (hin: ∀ j,j < k → ¬ B j → vl gs u j=vl gs u' j)
    (hstep: ∀ p g,gs[p]? =some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs,B a) →
      (∀ j,j < k + p → ¬ B j → vl gs u j=vl gs u' j) → vl gs u (k + p)=vl gs u' (k + p)):
    ∀ j,j < L → ¬ B j → vl gs u j=vl gs u' j:=by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih=>
    intro hjL hB
    by_cases hjk:j < k
    · exact hin j hjk hB
    · obtain ⟨p,rfl⟩ : ∃ p,j=k + p:= ⟨j - k,by omega⟩
      cases hp:gs[p]? with
      | none=>
        have hlen:gs.length ≤ p:=List.getElem?_eq_none_iff.1 hp
        have h1: ∀ v:Fin k → Bool,vl gs v (k + p)=false:=by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [zz5]; simp; omega)
        rw [h1,h1]
      | some g=>
        by_cases hr: ∃ a ∈ g.inputs,B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB'=> ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha=>
            ih a ((hcl p g hp).lt a ha) (by have:=(hcl p g hp).lt a ha; omega)
              (fun hBa=> hr ⟨a,ha,hBa⟩))

theorem gate_eq {gs:List Gate} {p q:ℕ} {g g':Gate} (h:gs[p]? =some g)
    (h':gs[q]? =some g') (e:p=q):g=g':=by
  subst e
  rw [h] at h'
  exact Option.some.inj h'

theorem two_inputs {m:ℕ} {g:Gate} (hg:CleanGate m g) (a b w:ℕ) (ha:a ∈ g.inputs)
    (hb:b ∈ g.inputs) (hab:a ≠ b) (hw:w ∈ g.inputs):w=a ∨ w=b:=by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega

theorem drop_core (k:ℕ) (pre:List Gate) (g:Gate) (post:List Gate)
    (hcl:zz3 k (pre ++ g ::post)) (o:ℕ) (S:Stat)
    (hS: ∀ y:Fin k → Bool,S.Valid (k + (elim k pre (zz6 k,[])).2.length) ∧
      S.val (zz0 (elim k pre (zz6 k,[])).2 (List.ofFn y))
        =vl (pre ++ g ::post) y (k + pre.length))
    (hnc: ∃ y y':Fin k → Bool,vl (pre ++ g ::post) y o ≠ vl (pre ++ g ::post) y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ (pre ++ g ::post).length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl (pre ++ g ::post) y o:=by
  have hok: ∀ g' ∈ pre ++ g ::post,Ok g':=fun g' hg'=> (clean_nok _ _ hcl g' hg').1
  have hokpre: ∀ g' ∈ pre,Ok g':=fun g' h=> hok g' (List.mem_append_left _ h)
  have hokpost: ∀ g' ∈ post,Ok g':=
    fun g' h=> hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1: ∀ y:Fin k → Bool,Inv k (List.ofFn y) (zz0 pre (List.ofFn y))
      (elim k pre (zz6 k,[])):=
    fun y=> inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl: ∀ y:Fin k → Bool,(zz0 pre (List.ofFn y)).length=k + pre.length:=by
    intro y; rw [zz5]; simp
  have hfull: ∀ y:Fin k → Bool,zz0 (pre ++ g ::post) (List.ofFn y)
      =zz0 post (zz0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false)]):=by
    intro y; rw [zz7]; rfl
  have hgv: ∀ y:Fin k → Bool,vl (pre ++ g ::post) y (k + pre.length)
      =g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false):=by
    intro y
    show (zz0 (pre ++ g ::post) (List.ofFn y)).getD (k + pre.length) false=_
    rw [hfull,zzd _ _ _ (by simp [hwl y]),zz13 _ _ _ _ (hwl y)]
  have inv2: ∀ y:Fin k → Bool,Inv k (List.ofFn y)
      (zz0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a=> (zz0 pre (List.ofFn y)).getD a false)])
      ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2):=by
    intro y
    obtain ⟨hl,hi⟩ :=inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (zz6 k,[])).1 ++ [S]).getD a (Sum.inl false)).Valid
        (k + (elim k pre (zz6 k,[])).2.length) ∧
      (((elim k pre (zz6 k,[])).1 ++ [S]).getD a (Sum.inl false)).val
        (zz0 (elim k pre (zz6 k,[])).2 (List.ofFn y))=_
    by_cases hal:a=(elim k pre (zz6 k,[])).1.length
    · rw [hal,zzb,hl,zzb]
      exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
    · rw [zz9 _ _ _ _ hal,zz9 _ _ _ _ (by omega)]
      exact hi a
  have inv3: ∀ y:Fin k → Bool,Inv k (List.ofFn y)
      (zz0 (pre ++ g ::post) (List.ofFn y))
      (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2)):=by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1:zz3 k (elim k pre (zz6 k,[])).2:=
    clean_elim k (List.ofFn fun _:Fin k=> false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3:zz3 k
      (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],(elim k pre (zz6 k,[])).2)).2:=
    clean_elim k (List.ofFn fun _:Fin k=> false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
      (elim k pre (zz6 k,[])).2)).2.length + 1 ≤ (pre ++ g ::post).length:=by
    have h1:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
        (elim k pre (zz6 k,[])).2)).2.length
        ≤ (elim k pre (zz6 k,[])).2.length + post.length:=elim_len k post _
    have h2:(elim k pre (zz6 k,[])).2.length ≤ 0 + pre.length:=
      elim_len k pre (zz6 k,[])
    simp only [List.length_append,List.length_cons]
    omega
  have hval: ∀ y:Fin k → Bool,
      ((elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
        (elim k pre (zz6 k,[])).2)).1.getD o (Sum.inl false)).val
        (zz0 (elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
          (elim k pre (zz6 k,[])).2)).2 (List.ofFn y))
      =vl (pre ++ g ::post) y o:=fun y=> ((inv3 y).2 o).2
  cases hst:(elim k post ((elim k pre (zz6 k,[])).1 ++ [S],
      (elim k pre (zz6 k,[])).2)).1.getD o (Sum.inl false) with
  | inl c=>
    exfalso
    obtain ⟨y,y',hne⟩ :=hnc
    apply hne
    rw [← hval y, ← hval y',hst]
    rfl
  | inr j=>
    refine ⟨_,j,hc3,hlen, ?_⟩
    intro y
    have h:=hval y
    rw [hst] at h
    exact h

theorem drop_alias (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p j:ℕ) (hp:p < gs.length)
    (hj:j < k + p) (heq: ∀ y:Fin k → Bool,vl gs y (k + p)=vl gs y j)
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (zz6 k,[])).1.getD j (Sum.inl false))
    ?_ hnc
  intro y
  have hokpre: ∀ g' ∈ pre,Ok g':=
    fun g' h=> (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1:=inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2,heq y]
  show (zz0 pre (List.ofFn y)).getD j false
    =(zz0 (pre ++ g ::post) (List.ofFn y)).getD j false
  rw [zz7,zzd (g ::post) (zz0 pre (List.ofFn y)) j
    (by rw [zz5]; simp; omega)]

theorem drop_const (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p:ℕ) (c:Bool)
    (hp:p < gs.length) (heq: ∀ y:Fin k → Bool,vl gs y (k + p)=c)
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hg
  exact drop_core k pre g post hcl o (Sum.inl c) (fun y=> ⟨trivial,(heq y).symm⟩) hnc

abbrev ins {n:ℕ} (i:Fin (n + 1)) (b:Bool) (y:Fin n → Bool):Fin (n + 1) → Bool:=
  Fin.insertNth i b y

def passG (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool):List Gate:=
  (elim n gs (zz10 n i b,[])).2

def IsC (n:ℕ) (gs:List Gate) (i:Fin (n + 1)) (b:Bool) (a:ℕ):Prop:=
  ∃ c,stF n gs i b a=Sum.inl c

theorem inv_stF (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (y:Fin n → Bool):
    Inv n (List.ofFn y) (zz0 gs (List.ofFn (ins i b y))) (elim n gs (zz10 n i b,[])):=
  inv_elim n _ (by simp) gs _ _ (fun g hg=> (clean_nok _ gs hcl g hg).1) (inv_at n i b y)

theorem st_val_const (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j:ℕ) (c:Bool) (h:stF n gs i b j=Sum.inl c) (y:Fin n → Bool):
    vl gs (ins i b y) j=c:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (zz10 n i b,[])).1.getD j (Sum.inl false)=Sum.inl c from h] at h1
  exact h1.symm

theorem st_val_wire (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (j q:ℕ) (h:stF n gs i b j=Sum.inr q) (y:Fin n → Bool):
    vl gs (ins i b y) j=vl (passG n gs i b) y q:=by
  have h1:=((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (zz10 n i b,[])).1.getD j (Sum.inl false)=Sum.inr q from h] at h1
  exact h1.symm

theorem st_gate (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1)) (b:Bool)
    (p:ℕ) (g:Gate) (hp:gs[p]? =some g):
    ∃ t,stF n gs i b (n + 1 + p)
      =(simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2:=by
  have hlt:=(hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩ :=split_at gs p g hp
  have hL:(zz10 n i b,([]:List Gate)).1.length=n + 1:=zz15 n i b
  refine ⟨(elim n pre (zz10 n i b,[])).2.length, ?_⟩
  have e1:stF n (pre ++ g ::post) i b (n + 1 + pre.length)
      =(zz4 n (elim n pre (zz10 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Sum.inl false):=
    zz17 n pre g post _ _ _ (by rw [hL])
  have e2:(zz4 n (elim n pre (zz10 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Sum.inl false)
      =(simplify g.op (n + (elim n pre (zz10 n i b,[])).2.length)
          (g.inputs.map fun a=> (elim n pre (zz10 n i b,[])).1.getD a (Sum.inl false))).2:=
    zz13 _ _ _ _ (by rw [elim_fst_len,hL])
  have e3:(g.inputs.map fun a=> (elim n pre (zz10 n i b,[])).1.getD a (Sum.inl false))
      =g.inputs.map (stF n (pre ++ g ::post) i b):=
    List.map_congr_left (fun a ha=>
      (zz16 n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1,e2,e3]

theorem simp_allconst (op:GateOp) (t:ℕ) (ins:List Stat)
    (hop:op=GateOp.and ∨ op=GateOp.or ∨ op=GateOp.not) (hlen:ins.length ≤ 2)
    (h: ∀ s ∈ ins, ∃ c,s=Sum.inl c): ∃ c,(simplify op t ins).2=Sum.inl c:=by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      obtain ⟨c',rfl⟩ :=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      obtain ⟨c',rfl⟩ :=h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩ :=h a (by simp)
      exact ⟨_,rfl⟩

theorem st_allconst (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g)
    (h: ∀ a ∈ g.inputs,IsC n gs i b a):IsC n gs i b (n + 1 + p):=by
  obtain ⟨t,ht⟩ :=st_gate n gs hcl i b p g hp
  have hn:=(hcl p g hp).nok
  obtain ⟨c,hc⟩ :=simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩ :=List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht]; exact hc⟩

theorem const_read (n:ℕ) (gs:List Gate) (hcl:zz3 (n + 1) gs) (i:Fin (n + 1))
    (b:Bool) (p:ℕ) (g:Gate) (hp:gs[p]? =some g) (a:ℕ) (ha:a ∈ g.inputs)
    (hc:stF n gs i b a=Sum.inl (zzf g)):IsC n gs i b (n + 1 + p):=by
  have hL:(zz10 n i b,([]:List Gate)).1.length=n + 1:=zz15 n i b
  have h:=const_of_read n gs (zz10 n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h

section

variable {n:ℕ} {gs:List Gate} {o:ℕ}

end

end PendantHelpers

-- Shared results from PEqualNP.MetaComplexity.Helpers.PermInputs.

namespace PendantHelpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m:ℕ) (π:Fin n → Fin m) (w:ℕ):ℕ:=
  if h:w < n then (π ⟨w,h⟩ :ℕ) else w - n + m

def relGate (n m:ℕ) (π:Fin n → Fin m) (g:Gate):Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩

def relabel (n m:ℕ) (π:Fin n → Fin m) (C:Circuit):Circuit:=
  ⟨C.gates.map (relGate n m π),wmap n m π C.output⟩

def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]

def Rel (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool):Prop:=
  n ≤ W.length ∧ W'.length + n=W.length + m ∧
    ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false

theorem rel_step (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool) (g:Gate)
    (h:Rel n m π W W'):Rel n m π (step W g) (step W' (relGate n m π g)):=by
  obtain ⟨h1,h2,h3⟩ :=h
  have hv:(relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i=> W'.getD i false)
      =g.op.eval (g.inputs.map fun i=> W.getD i false):=by
    simp only [relGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega,by simp [step]; omega, ?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt:wmap n m π w < W'.length:=by
      unfold wmap
      split
      · have:=(π ⟨w,by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he:wmap n m π w=W'.length:=by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,zzb,zzb]
  · have hge:W'.length + 1 ≤ wmap n m π w:=by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m:ℕ) (π:Fin n → Fin m) (gs:List Gate):
    ∀ W W':List Bool,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W'):=by
  induction gs with
  | nil=> intro W W' h; exact h
  | cons g gs ih=>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m:ℕ) (π:Fin n → Fin m) (x:Fin m → Bool):
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
  refine ⟨by simp,by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m:ℕ} (π:Fin n → Fin m) (h:(Fin n → Bool) → Bool) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=> h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ :=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _=h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:=(rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PendantHelpers.PermInputs

-- Shared results from PEqualNP.MetaComplexity.Helpers.Readers.

namespace PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers

open PendantHelpers.PermInputs

def Dep {m:ℕ} (f:(Fin m → Bool) → Bool) (p:Fin m):Prop:=
  ∃ x:Fin m → Bool,f (Function.update x p (!x p)) ≠ f x

abbrev set2 {m:ℕ} (x:Fin m → Bool) (p:Fin m) (a:Bool) (q:Fin m) (b:Bool):
    Fin m → Bool:=
  Function.update (Function.update x p a) q b

def PairFunnel {m:ℕ} (f:(Fin m → Bool) → Bool) (p q:Fin m):Prop:=
  ∃ a b:Bool, ∀ x:Fin m → Bool,
    f (set2 x p (!a) q b)=f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b))=f (set2 x p (!a) q (!b))

def Drop {m:ℕ} (f:(Fin m → Bool) → Bool) (y:Fin m) (b:Bool) (k s:ℕ):Prop:=
  ∃ s':ℕ,s' + k ≤ s ∧ HasCircuitSize m (fun x=> f (Function.update x y b)) s'

def Pays {m:ℕ} (f:(Fin m → Bool) → Bool) (y:Fin m) (s:ℕ):Prop:=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)

def Least (m:ℕ) (f:(Fin m → Bool) → Bool) (gs:List Gate) (o:ℕ):Prop:=
  (zz3 m gs) ∧
  (∀ x:Fin m → Bool,vl gs x o=f x) ∧
  (∀ (gs':List Gate) (o':ℕ),zz3 m gs' → (∀ x:Fin m → Bool,vl gs' x o'=f x) →
    gs.length ≤ gs'.length)

private theorem Least.hcl {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    zz3 m gs:=h.1

private theorem Least.hev {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    ∀ x:Fin m → Bool,vl gs x o=f x:=h.2.1

private theorem Least.hmin {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ} (h:Least m f gs o):
    ∀ (gs':List Gate) (o':ℕ),zz3 m gs' → (∀ x:Fin m → Bool,vl gs' x o'=f x) →
    gs.length ≤ gs'.length:=h.2.2

def Reads (gs:List Gate) (p w:ℕ):Prop:= ∃ g,gs[p]? =some g ∧ w ∈ g.inputs

theorem Drop.mono {m:ℕ} {f:(Fin m → Bool) → Bool} {y:Fin m} {b:Bool} {k s k' s':ℕ}
    (h:Drop f y b k s) (hk:k' ≤ k) (hs:s ≤ s'):Drop f y b k' s':=by
  obtain ⟨t,ht,hc⟩ :=h
  exact ⟨t,by omega,hc⟩

theorem has_of_clean (k:ℕ) (gs:List Gate) (o:ℕ) (hcl:zz3 k gs):
    HasCircuitSize k (fun y=> vl gs y o) gs.length:=by
  refine ⟨⟨gs,o⟩, ?_,le_refl _,fun y=> rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1

theorem reads_lt {k:ℕ} {gs:List Gate} (hcl:zz3 k gs) {q w:ℕ} (h:Reads gs q w):
    w < k + q:=by
  obtain ⟨g,hg,hw⟩ :=h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs:List Gate} {q w:ℕ} (h:Reads gs q w):q < gs.length:=by
  obtain ⟨g,hg,_⟩ :=h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem zz11 {k:ℕ} (gs:List Gate) (u:Fin k → Bool) (w:ℕ) (h:k + gs.length ≤ w):
    vl gs u w=false:=by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [zz5]; simp; omega)

theorem vl_not {k:ℕ} (gs:List Gate) (hcl:zz3 k gs) (u:Fin k → Bool) (q:ℕ) (g:Gate)
    (hq:gs[q]? =some g) (j:ℕ) (hop:g.op=GateOp.not) (hin:g.inputs=[j]):
    vl gs u (k + q)= !vl gs u j:=by
  rw [zza gs hcl u q g hq,hop,hin]
  rfl

theorem exists_least (m:ℕ) (f:(Fin m → Bool) → Bool) (s:ℕ)
    (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (h:HasCircuitSize m f s):
    ∃ (gs:List Gate) (o:ℕ),Least m f gs o ∧ gs.length ≤ s:=by
  classical
  have hc:=clean_of m f s hnc h
  have hex: ∃ t,HasClean m f t:= ⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩ :=Nat.find_spec hex
  have hfs:Nat.find hex ≤ s:=Nat.find_min' hex hc
  refine ⟨gs,o, ⟨hcl,hev, ?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:=Nat.find_min' hex ⟨gs',o',hc',le_refl _,he'⟩
  omega

theorem drop_dead (k:ℕ) (gs:List Gate) (hcl:zz3 k gs) (o p:ℕ) (hp:p < gs.length)
    (ho:o ≠ k + p) (hno: ∀ q, ¬ Reads gs q (k + p))
    (hnc: ∃ y y':Fin k → Bool,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',zz3 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y:Fin k → Bool,vl gs' y o'=vl gs y o:=by
  obtain ⟨g,hg⟩ : ∃ g,gs[p]? =some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  have hpos:0 < k + p:=by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩ <;> omega
  let g0:Gate:= ⟨GateOp.and,[0,0]⟩
  let gs':=gs.set p g0
  have hlen:gs'.length=gs.length:=by simp [gs']
  have hget_p:gs'[p]? =some g0:=by simp [gs',hp]
  have hget_ne: ∀ r,r ≠ p → gs'[r]? =gs[r]? :=by
    intro r hr
    simp [gs',Ne.symm hr]
  have hcl':zz3 k gs':=by
    intro r g' hr'
    by_cases hrp:r=p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl,0,0,hpos,hpos,rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree: ∀ y:Fin k → Bool, ∀ w,w ≠ k + p → vl gs' y w=vl gs y w:=by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih=>
      intro hw
      by_cases hwk:w < k
      · rw [zz8 gs' y w hwk,zz8 gs y w hwk]
      · obtain ⟨r,rfl⟩ : ∃ r,w=k + r:= ⟨w - k,by omega⟩
        have hrp:r ≠ p:=fun e=> hw (by rw [e])
        cases hr:gs[r]? with
        | none=>
          have hl:gs.length ≤ r:=List.getElem?_eq_none_iff.1 hr
          rw [zz11 gs' y _ (by omega),zz11 gs y _ (by omega)]
        | some g'=>
          have hr':gs'[r]? =some g':=by rw [hget_ne r hrp]; exact hr
          rw [zza gs' hcl' y r g' hr',zza gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:=(hcl r g' hr).lt a ha
          exact ih a hlt (fun e=> hno r ⟨g',hr,e ▸ ha⟩)
  have halias: ∀ y:Fin k → Bool,vl gs' y (k + p)=vl gs' y 0:=by
    intro y
    rw [zza gs' hcl' y p g0 hget_p]
    simp [g0,GateOp.eval]
  have hnc': ∃ y y':Fin k → Bool,vl gs' y o ≠ vl gs' y' o:=by
    obtain ⟨y,y',h⟩ :=hnc
    exact ⟨y,y',by rw [hagree y o ho,hagree y' o ho]; exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'',o'',hc'',by omega,fun y=> by rw [he'' y,hagree y o ho]⟩

section

variable {m:ℕ} {f:(Fin m → Bool) → Bool} {gs:List Gate} {o:ℕ}

theorem Least.ncv (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y):
    ∃ y y':Fin m → Bool,vl gs y o ≠ vl gs y' o:=by
  obtain ⟨x,y,h⟩ :=hnc
  exact ⟨x,y,by rw [L.hev,L.hev]; exact h⟩

theorem Least.no_const (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (c:Bool): ¬ ∀ u:Fin m → Bool,vl gs u (m + p)=c:=by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩ :=drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega

theorem Least.no_alias (L:Least m f gs o) (hnc: ∃ x y:Fin m → Bool,f x ≠ f y) (p:ℕ)
    (hp:p < gs.length) (j:ℕ) (hj:j < m + p):
    ¬ ∀ u:Fin m → Bool,vl gs u (m + p)=vl gs u j:=by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩ :=drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have:=L.hmin gs' o' hc' (fun x=> by rw [he' x]; exact L.hev x)
  omega

end
end PendantHelpers.Readers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PendantHelpers PendantHelpers.Readers
def face (x : Fin 9 → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)
def wire (C : Circuit) (x : Fin 9 → Bool) : Bool := (C.wires (List.ofFn x)).getD 9 false
def First (C : Circuit) (i : Fin 9) : Prop :=
 (∀ y, wire C y = !(y i)) ∨
 (∃ j : Fin 9, i < j ∧ ∀ y, wire C y = (y i && y j)) ∨
 (∃ j : Fin 9, i < j ∧ ∀ y, wire C y = (y i || y j))
def Leaf (i : Fin 9) := ∀ C : Circuit, FanInTwo C → First C i → circuitFun 9 C = face → 16 ≤ C.size
theorem no_raw (i : Fin 9) : ∃ x : Fin 9 → Bool, face x ≠ x i :=
 ⟨fun j => decide (j=i), by fin_cases i <;> decide⟩
theorem nc : ∃ x y : Fin 9 → Bool, face x ≠ face y := ⟨fun _ => false,fun _ => true,by decide⟩
theorem combine (rows : ∀ i, Leaf i) {s : ℕ} (h : HasCircuitSize 9 face s) : 16 ≤ s := by
 obtain ⟨gs,o,L,size⟩ := exists_least 9 face s nc h
 let C : Circuit := ⟨gs,o⟩
 have fan : FanInTwo C := fun g hg => (clean_nok 9 gs L.1 g hg).1
 have eq : circuitFun 9 C = face := funext L.2.1
 have pos : 0 < gs.length := by
  by_contra! hn
  have empty : gs=[] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  by_cases ho : o<9
  · obtain ⟨x,ne⟩ := no_raw ⟨o,ho⟩
    exact ne ((L.2.1 x).symm.trans (zz8 [] x o ho))
  · obtain ⟨x,y,ne⟩ := nc
    exact ne (by rw [←L.2.1 x,←L.2.1 y,zz11 [] x o (by simpa using Nat.le_of_not_gt ho),zz11 [] y o (by simpa using Nat.le_of_not_gt ho)])
 let g := gs[0]'pos
 have elem : gs[0]? = some g := List.getElem?_eq_getElem pos
 have current (y : Fin 9 → Bool) : wire C y = g.op.eval (g.inputs.map (vl gs y)) :=
  zza gs L.1 y 0 g elem
 have fin (i : Fin 9) (hi : First C i) : 16 ≤ s := by
  have a := rows i C fan hi eq
  exact a.trans size
 rcases L.1 0 g elem with ⟨op,j,hj,ins⟩ | ⟨op,j,k,hj,hk,ins⟩
 · apply fin ⟨j,hj⟩
   left; intro y
   simp [current y,op,ins,GateOp.eval,zz8 gs y j hj]
 · let a : Fin 9 := ⟨j,hj⟩
   let b : Fin 9 := ⟨k,hk⟩
   have ops : (∀ y, wire C y = (y a && y b)) ∨ (∀ y, wire C y = (y a || y b)) := by
    rcases op with u | u
    · left; intro y; simp [current y,u,ins,GateOp.eval,zz8 gs y j hj,zz8 gs y k hk,a,b]
    · right; intro y; simp [current y,u,ins,GateOp.eval,zz8 gs y j hj,zz8 gs y k hk,a,b]
   rcases lt_trichotomy a b with lt | same | gt
   · rcases ops with ands | ors
     · exact fin a (Or.inr (Or.inl ⟨b,lt,ands⟩))
     · exact fin a (Or.inr (Or.inr ⟨b,lt,ors⟩))
   · exfalso
     apply L.no_alias nc 0 pos j hj
     intro y
     change wire C y = vl gs y j
     rw [zz8 gs y j hj]
     rcases ops with u | u <;> simpa [←same,a] using u y
   · rcases ops with ands | ors
     · exact fin b (Or.inr (Or.inl ⟨a,gt,fun y => (ands y).trans (Bool.and_comm _ _)⟩))
     · exact fin b (Or.inr (Or.inr ⟨a,gt,fun y => (ors y).trans (Bool.or_comm _ _)⟩))
theorem nine (h0 : Leaf 0)
    (p1 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 1)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 && y j)) ∨ (∃ j : Fin 9, (1 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 1 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p2 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 2)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 && y j)) ∨ (∃ j : Fin 9, (2 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 2 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p3 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 3)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 && y j)) ∨ (∃ j : Fin 9, (3 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 3 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p4 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 4)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 && y j)) ∨ (∃ j : Fin 9, (4 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 4 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p5 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 5)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 && y j)) ∨ (∃ j : Fin 9, (5 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 5 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p6 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 6)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 && y j)) ∨ (∃ j : Fin 9, (6 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 6 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size))
    (p7 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 7)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 && y j)) ∨ (∃ j : Fin 9, (7 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 7 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    (p8 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → ((∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = !(y 8)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 && y j)) ∨ (∃ j : Fin 9, (8 : Fin 9) < j ∧ ∀ y : Fin 9 → Bool, (C.wires (List.ofFn y)).getD 9 false = (y 8 || y j))) → PEqualNP.MetaComplexity.circuitFun 9 C = (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)) → 16 ≤ C.size)
    {s : ℕ} (h : HasCircuitSize 9 face s) : 16 ≤ s := by
 apply combine _ h
 intro i
 fin_cases i
 · exact h0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
 · exact p8
end PEqualNP.Outside.Leaf136904
