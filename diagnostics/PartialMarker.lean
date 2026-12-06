import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167_aux.PartialMarker
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev L := V × Bool
def join (p n : C) (w : V) := p.erase (w,true) ∪ n.erase (w,false)
inductive Op
  | ax (c : C)
  | step (p n : C) (w : V)
  deriving DecidableEq
def output : Op → C
  | .ax c => c
  | .step p n w => join p n w
inductive Run (F : Set C) : List Op → Prop
  | nil : Run F []
  | ax {t : List Op} (h : Run F t) {c : C} (raw : c∈F) : Run F (.ax c::t)
  | step {t : List Op} (h : Run F t) {p n : C} {w : V}
      (pa : p∈t.map output) (na : n∈t.map output) (pos : (w,true)∈p) (neg : (w,false)∈n) :
      Run F (.step p n w::t)
theorem record {F : Set C} {p : List C} (h : IsDerivation F p) : ∃ t, Run F t ∧ t.map output=p := by
  induction h with
  | nil => exact ⟨[], Run.nil,rfl⟩
  | @ax p c h raw ih =>
    obtain ⟨t,run,rfl⟩ := ih
    exact ⟨.ax c::t,run.ax raw,rfl⟩
  | @res t p n c h mp mn rs ih =>
    obtain ⟨u,run,rfl⟩ := ih
    obtain ⟨w,pp,nn,rfl⟩ := rs
    exact ⟨.step p n w::u,run.step mp mn pp nn,rfl⟩
def col (h : Fin 4) : C := Finset.univ.image (fun i : Fin 4 => ((i.castSucc,h),true))
def unit (h : Fin 4) : C := {((4,h),false)}
def rawCore : Set C := {c | c∈PHP 5 4 ∧ ∀ l∈c, l.1.1 ≠ 4}
def cross (z : Fin 4 × Fin 4) : C := {((z.1.castSucc,z.2),false),((4,z.2),false)}
def marked (c : C) : Bool := decide (∃ z : Fin 4 × Fin 4, c=cross z)
def deleted : Set C := {c | c∈rawCore ∨ marked c=true}
def price : Op → Bool
  | .ax c => !marked c
  | .step _ n _ => !marked n
def clean (c : C) := ∀ j : Fin 4, ((4,j),true)∉c
theorem cross_mem {c : C} (h : marked c=true) : ∃ z, c=cross z := by
  simpa [marked] using h
theorem cross_clean (z : Fin 4 × Fin 4) : clean (cross z) := by
  intro j; simp [cross]
theorem all_clean {t : List Op} (r : Run deleted t) : ∀ c∈t.map output, clean c := by
  induction r with
  | nil => simp
  | @ax t old c hc ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl|prior
    · rcases hc with plain|tag
      · intro j m;exact plain.2 _ m rfl
      · obtain ⟨z,rfl⟩ := cross_mem tag;exact cross_clean z
    · exact ih _ prior
  | @step t old p n w mp mn pp nn ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl|prior
    · intro j m
      rcases Finset.mem_union.mp m with a|b
      · exact ih _ mp j (Finset.mem_erase.mp a).2
      · exact ih _ mn j (Finset.mem_erase.mp b).2
    · exact ih _ prior
def expansion (l : L) : C :=
  if l.1.1=4 ∧ l.2=false then col l.1.2 else {l}
def wide (c : C) := c.biUnion expansion
def taut (c : C) := ∃ w : V, (w,true)∈c ∧ (w,false)∈c
def rep (s : List C) (c : C) := taut c ∨ ∃ d∈s, d ⊆ c
theorem cross_taut (z : Fin 4 × Fin 4) : taut (wide (cross z)) := by
  rcases z with ⟨i,j⟩
  refine ⟨(i.castSucc,j), ?_, ?_⟩ <;> fin_cases i <;> fin_cases j <;> decide +kernel
theorem unit_wide (h : Fin 4) : wide (unit h)=col h := by fin_cases h <;> decide +kernel
theorem col_proper (h : Fin 4) : ¬ taut (col h) := by
  intro t
  obtain ⟨w,_,hn⟩ := t
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp hn
  cases e
theorem raw_wide {c : C} (h : c∈rawCore) : wide c=c := by
  ext l
  constructor
  · intro hm
    obtain ⟨a,ma,eq⟩ := Finset.mem_biUnion.mp hm
    have ne := h.2 _ ma
    have e : l=a := by simpa [expansion,ne] using eq
    exact e ▸ ma
  · intro m
    exact Finset.mem_biUnion.mpr ⟨l,m,by simp [expansion,h.2 l m]⟩

theorem taut_mono {a b : C} (sub : a⊆b) (h : taut a) : taut b := by
  obtain ⟨w,hp,hn⟩:=h;exact ⟨w,sub hp,sub hn⟩
theorem taut_extra {c d : C} {w : V} {s : Bool} (cleanC : ¬taut d)
    (sub : c⊆insert (w,s) d) (bad : taut c) : (w,!s)∈d := by
  obtain ⟨v,hp,hn⟩:=bad
  have p := Finset.mem_insert.mp (sub hp)
  have n := Finset.mem_insert.mp (sub hn)
  cases s
  · rcases n with e|nd
    · have eq : v=w := congrArg Prod.fst e
      subst v;exact p.resolve_left (by simp)
    · exact (cleanC ⟨v,p.resolve_left (by simp),nd⟩).elim
  · rcases p with e|pd
    · have eq : v=w := congrArg Prod.fst e
      subst v;exact n.resolve_left (by simp)
    · exact (cleanC ⟨v,pd,n.resolve_left (by simp)⟩).elim

theorem included {p n : C} {w : V} (nw : w.1 ≠ 4) :
    wide p ⊆ insert (w,true) (wide (join p n w)) ∧
    wide n ⊆ insert (w,false) (wide (join p n w)) := by
  constructor
  · intro l m
    obtain ⟨a,ma,inside⟩:=Finset.mem_biUnion.mp m
    by_cases e : a=(w,true)
    · subst a
      exact Finset.mem_insert.mpr (Or.inl (by simpa [expansion,nw] using inside))
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,ma⟩),inside⟩)
  · intro l m
    obtain ⟨a,ma,inside⟩:=Finset.mem_biUnion.mp m
    by_cases e : a=(w,false)
    · subst a
      exact Finset.mem_insert.mpr (Or.inl (by simpa [expansion,nw] using inside))
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,ma⟩),inside⟩)

theorem one {s : List C} {P N O : C} {w : V}
    (p : P⊆insert (w,true) O) (n : N⊆insert (w,false) O)
    (left : rep s P) (right : rep s N) :
    rep s O ∨ (¬taut N ∧ ∃ a∈s, ∃ b∈s, (w,true)∈a ∧ (w,false)∈b ∧ join a b w ⊆ O) := by
  classical
  by_cases t : taut O
  · exact Or.inl (Or.inl t)
  rcases left with tp|⟨a,ma,sa⟩
  · have m := taut_extra t p tp
    have sub : N⊆O := fun l h => (Finset.mem_insert.mp (n h)).elim (fun e => e ▸ m) id
    rcases right with tn|⟨b,mb,sb⟩
    · exact Or.inl (Or.inl (taut_mono sub tn))
    · exact Or.inl (Or.inr ⟨b,mb,sb.trans sub⟩)
  rcases right with tn|⟨b,mb,sb⟩
  · have m := taut_extra t n tn
    have sub : P⊆O := fun l h => (Finset.mem_insert.mp (p h)).elim (fun e => e ▸ m) id
    exact Or.inl (Or.inr ⟨a,ma,sa.trans sub⟩)
  by_cases ta : a⊆O
  · exact Or.inl (Or.inr ⟨a,ma,ta⟩)
  by_cases tb : b⊆O
  · exact Or.inl (Or.inr ⟨b,mb,tb⟩)
  have pa : (w,true)∈a := by
    by_contra miss
    exact ta (fun l h => (Finset.mem_insert.mp (p (sa h))).resolve_left (fun e=>miss (e ▸ h)))
  have nb : (w,false)∈b := by
    by_contra miss
    exact tb (fun l h => (Finset.mem_insert.mp (n (sb h))).resolve_left (fun e=>miss (e ▸ h)))
  have nt : ¬taut N := by
    intro ht
    have m := taut_extra t n ht
    exact ta (fun l h => (Finset.mem_insert.mp (p (sa h))).elim (fun e=>e ▸ m) id)
  refine Or.inr ⟨nt,a,ma,b,mb,pa,nb,?_⟩
  intro l mem
  rcases Finset.mem_union.mp mem with x|x
  · exact (Finset.mem_insert.mp (p (sa (Finset.mem_erase.mp x).2))).resolve_left (Finset.mem_erase.mp x).1
  · exact (Finset.mem_insert.mp (n (sb (Finset.mem_erase.mp x).2))).resolve_left (Finset.mem_erase.mp x).1
theorem rep_more {s : List C} {c d : C} (h : rep s c) : rep (d::s) c := by
  rcases h with t|⟨a,m,inc⟩
  · exact Or.inl t
  · exact Or.inr ⟨a,List.mem_cons_of_mem _ m,inc⟩

theorem compile {t : List Op} (hist : Run deleted t) :
    ∃ s : List C, IsDerivation rawCore s ∧ s.length ≤ (t.filter price).length ∧
      ∀ c∈t.map output, rep s (wide c) := by
  induction hist with
  | nil => exact ⟨[],IsDerivation.nil,by simp,by simp⟩
  | @ax t old c hc ih =>
    obtain ⟨s,der,len,ok⟩ := ih
    by_cases m : marked c=true
    · obtain ⟨z,rfl⟩ := cross_mem m
      refine ⟨s,der,by simpa [price,m] using len,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl|prior
      · exact Or.inl (cross_taut z)
      · exact ok _ prior
    · have h := hc.resolve_right m
      refine ⟨c::s,IsDerivation.ax der h,?_,?_⟩
      · have : marked c=false := Bool.eq_false_iff.mpr m
        simpa [price,this] using Nat.succ_le_succ len
      · intro q mem
        rcases List.mem_cons.mp mem with rfl|prior
        · exact Or.inr ⟨_,List.mem_cons_self,(raw_wide h).ge⟩
        · exact rep_more (ok _ prior)
  | @step t old p n w mp mn pp nn ih =>
    obtain ⟨s,der,len,ok⟩ := ih
    have nw : w.1 ≠ 4 := by
      rcases w with ⟨i,j⟩
      intro e
      change i=4 at e
      subst i
      exact all_clean old p mp j pp
    obtain ⟨lp,rn⟩ := included (p:=p) (n:=n) nw
    rcases one lp rn (ok _ mp) (ok _ mn) with stay|make
    · refine ⟨s,der,?_,?_⟩
      · cases q : marked n <;> simp [price,q] <;> omega
      · intro q mem
        rcases List.mem_cons.mp mem with rfl|prior
        · exact stay
        · exact ok _ prior
    · obtain ⟨notBad,a,ma,b,mb,pa,nb,sub⟩ := make
      have m : marked n=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨z,eq⟩ := cross_mem h
        exact notBad (eq ▸ cross_taut z)
      refine ⟨join a b w::s,.res der ma mb ⟨w,pa,nb,rfl⟩,?_,?_⟩
      · simpa [price,m] using Nat.succ_le_succ len
      · intro q mem
        rcases List.mem_cons.mp mem with rfl|prior
        · exact Or.inr ⟨_,List.mem_cons_self,sub⟩
        · exact rep_more (ok _ prior)

def board (z : Fin 4 × Fin 4) (v : V) : Bool :=
  decide (v.1.val<4 ∧ v.2.val=(v.1.val+4-z.1.val+z.2.val)%4)
def sat (f : V→Bool) (c : C) := ∃ l∈c, f l.1=l.2
theorem boardRow (z : Fin 4 × Fin 4) :
    (∀ i : Fin 5, i ≠ 4 → ∃ j, board z (i,j)=true) ∧
    (∀ i j : Fin 5, ∀ h : Fin 4, i≠j → board z (i,h)=false ∨ board z (j,h)=false) := by
  rcases z with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem models (z : Fin 4 × Fin 4) {c : C} (h : c∈rawCore) : sat (board z) c := by
  rcases h with ⟨raw,rows⟩
  rcases raw with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
  · have ne : i≠4 := rows ((i,(0 : Fin 4)),true) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨j,ok⟩ := (boardRow z).1 i ne
    exact ⟨((i,j),true),Finset.mem_image_of_mem _ (Finset.mem_univ _),ok⟩
  · rcases (boardRow z).2 i j h ne with f|f
    · exact ⟨((i,h),false),by simp,f⟩
    · exact ⟨((j,h),false),by simp,f⟩
theorem sound {s : List C} (d : IsDerivation rawCore s) (z : Fin 4 × Fin 4) :
    ∀ c∈s,sat (board z) c := by
  induction d with
  | nil => simp
  | @ax t c tder raw ih =>
    intro q m;rcases List.mem_cons.mp m with rfl|old
    · exact models z raw
    · exact ih _ old
  | @res t p n c tder mp mn rule ih =>
    intro q m;rcases List.mem_cons.mp m with rfl|old
    · obtain ⟨w,pp,nn,rfl⟩:=rule
      cases hw : board z w with
      | false =>
        obtain ⟨l,ml,e⟩:=ih p mp
        have ne : l≠(w,true) := by rintro rfl;simp [hw] at e
        exact ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,ml⟩),e⟩
      | true =>
        obtain ⟨l,ml,e⟩:=ih n mn
        have ne : l≠(w,false) := by rintro rfl;simp [hw] at e
        exact ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,ml⟩),e⟩
    · exact ih _ old
theorem alone (z : Fin 4 × Fin 4) (i : Fin 4)
    (h : board z (i.castSucc,z.2)=true) : i=z.1 := by
  revert h
  rcases z with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> decide +kernel
theorem col_exact {s : List C} (d : IsDerivation rawCore s) (h : Fin 4)
    (r : rep s (col h)) : col h∈s := by
  rcases r with bad|⟨q,mq,sq⟩
  · exact (col_proper h bad).elim
  have eq : q=col h := by
    apply Finset.Subset.antisymm sq
    intro l ml
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ml
    obtain ⟨u,mu,ok⟩:=sound d (i,h) q mq
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (sq mu)
    have same := alone (i,h) j ok
    simpa [same] using mu
  exact eq ▸ mq
def fails (s : V→Bool) (c : C) := ∀l∈c,s l.1 ≠ l.2
theorem chooseParent {p n : C} {w : V} {s : V→Bool} (bad : fails s (join p n w)) :
    fails s p ∨ fails s n := by
  cases h : s w with
  | false =>
    left;intro l m;by_cases e : l=(w,true)
    · subst l;simp [h]
    · exact bad l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,m⟩))
  | true =>
    right;intro l m;by_cases e : l=(w,false)
    · subst l;simp [h]
    · exact bad l (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,m⟩))
theorem trace {F : Set C} {t : List Op} (hist : Run F t) {s : V→Bool} {key : C}
    (only : ∀ c∈F, fails s c → c=key)
    (negative : ∀w:V,(w,true)∉key) :
    ∀ c∈t.map output, fails s c →
      (.ax key∈t ∧ (c=key ∨ ∃ p w, Op.step p key w ∈ t)) := by
  induction hist with
  | nil => simp
  | @ax t H a raw ih =>
    intro c mc bad
    rcases List.mem_cons.mp mc with head|old
    · change c=a at head
      have eq := only a raw (head ▸ bad)
      exact ⟨by rw [←eq];exact List.mem_cons_self,Or.inl (head.trans eq)⟩
    · obtain ⟨m,e|⟨q,v,mq⟩⟩ := ih _ old bad
      · exact ⟨List.mem_cons_of_mem _ m,Or.inl e⟩
      · exact ⟨List.mem_cons_of_mem _ m,Or.inr ⟨q,v,List.mem_cons_of_mem _ mq⟩⟩
  | @step t H p n w mp mn pp nn ih =>
    intro c mc bad
    have old {d : C} (md : d∈t.map output) (fd : fails s d) :
        Op.ax key∈Op.step p n w::t ∧ (d=key ∨ ∃ q v, Op.step q key v∈t) := by
      obtain ⟨m,e⟩ := ih d md fd
      exact ⟨List.mem_cons_of_mem _ m,e⟩
    rcases List.mem_cons.mp mc with rfl|m
    · rcases chooseParent bad with fp|fnn
      · obtain ⟨m,e|⟨q,v,mq⟩⟩ := old mp fp
        · exact (negative w (e ▸ pp)).elim
        · exact ⟨m,Or.inr ⟨q,v,List.mem_cons_of_mem _ mq⟩⟩
      · obtain ⟨m,e|⟨q,v,mq⟩⟩ := old mn fnn
        · subst n;exact ⟨m,Or.inr ⟨p,w,List.mem_cons_self⟩⟩
        · exact ⟨m,Or.inr ⟨q,v,List.mem_cons_of_mem _ mq⟩⟩
    · obtain ⟨q,e|⟨a,v,mm⟩⟩ := old m bad
      · exact ⟨q,Or.inl e⟩
      · exact ⟨q,Or.inr ⟨a,v,List.mem_cons_of_mem _ mm⟩⟩

def row (r : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((r,h),true))
def collision (p q : Fin 5) (h : Fin 4) : C := {((p,h),false),((q,h),false)}
def other (z : V) (i : Fin 4) : Fin 5 := ⟨(z.1.val+i.val+1)%5,Nat.mod_lt _ (by decide)⟩
def key (z : V) (i : Fin 4) : C := collision z.1 (other z i) z.2
def posboard (z : V) (v : V) :=
  v==z || ((List.finRange 4).any fun i => v.1==other z i && v.2.val==(z.2.val+i.val)%4)
def crt (z : V) (i : Fin 4) (v : V) :=
  v==z || v==(other z i,z.2) || ((List.finRange 4).any fun j =>
    v.1==other z j && v.2.val==(z.2.val+(j.val+4-i.val)%4)%4)
def bad (f : V→Bool) (c : C) := decide (∀ l∈c, f l.1≠l.2)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem lookup (z : V) (i : Fin 4) :
    (∀ p : Fin 5, bad (crt z i) (row p)=false) ∧
    (∀ p q h, p≠q → bad (crt z i) (collision p q h)=true → collision p q h=key z i) := by
  obtain ⟨a,b⟩ := z
  fin_cases a <;> fin_cases b <;> fin_cases i <;> decide +kernel
theorem onlyKey (z : V) (i : Fin 4) (c : C) (raw : c∈PHP 5 4) (f : fails (crt z i) c) : c=key z i := by
  have b : bad (crt z i) c=true := by simpa [bad,fails] using f
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩
  · have a := (lookup z i).1 p
    change bad (crt z i) (row p)=true at b
    rw [a] at b;contradiction
  · exact (lookup z i).2 p q h ne b
theorem keys (z : V) : Function.Injective (key z) := by
  obtain ⟨a,b⟩ := z;fin_cases a <;> fin_cases b <;> decide +kernel
theorem keyFacts (z : V) (i : Fin 4) :
    (z,false)∈key z i ∧ key z i≠{(z,false)} ∧ key z i≠∅ ∧ (∀w:V,(w,true)∉key z i) := by
  obtain ⟨a,b⟩ := z;fin_cases a <;> fin_cases b <;> fin_cases i <;> decide +kernel

theorem sameKey (z : Fin 4 × Fin 4) : key (4,z.2) z.1 = cross z := by
  rcases z with ⟨i,j⟩;fin_cases i <;> fin_cases j <;> decide +kernel
theorem crossRaw (z : Fin 4 × Fin 4) : cross z ∈ PHP 5 4 := by
  refine Or.inr ⟨z.1.castSucc,4,z.2,?_,rfl⟩
  rcases z with ⟨i,j⟩;fin_cases i <;> fin_cases j <;> decide +kernel
theorem asRaw {c : C} (h : c∈deleted) : c∈PHP 5 4 := by
  rcases h with q|q
  · exact q.1
  · obtain ⟨z,rfl⟩ := of_decide_eq_true q
    exact crossRaw z
theorem crossCodes : Function.Injective cross := by
  intro a b eq
  have look : ∀ a b : Fin 4 × Fin 4, cross a=cross b → a=b := by decide +kernel
  exact look _ _ eq
theorem cross_marked (z : Fin 4 × Fin 4) : marked (cross z)=true := by
  rcases z with ⟨i,j⟩;fin_cases i <;> fin_cases j <;> decide +kernel
theorem fees {t : List Op} (h : Run deleted t) (u : ∀ j, unit j∈t.map output) :
    32 ≤ (t.filter (fun v => !price v)).length := by
  classical
  have each (z : Fin 4 × Fin 4) :
      Op.ax (cross z)∈t ∧ ∃ q w, Op.step q (cross z) w∈t := by
    let v : V := (4,z.2)
    have bad : fails (crt v z.1) (unit z.2) := by
      intro l m
      have e : l=(v,false) := by simpa [unit,v] using m
      subst l;simp [crt,v]
    have no : ∀ w : V,(w,true)∉cross z := by intro w;simp [cross]
    have hit := trace h (fun c m d => (onlyKey v z.1 c (asRaw m) d).trans (sameKey z)) no _ (u z.2) bad
    have ne : unit z.2 ≠ cross z := by
      intro eq
      have a : ((z.1.castSucc,z.2),false)∈unit z.2 := eq ▸ (by simp [cross])
      rcases z with ⟨i,j⟩;fin_cases i <;> simp [unit] at a
    exact ⟨hit.1,hit.2.resolve_left ne⟩
  choose q w got using fun z => (each z).2
  let ops (a : (Fin 4 × Fin 4) × Bool) : Op :=
    if a.2 then .ax (cross a.1) else .step (q a.1) (cross a.1) (w a.1)
  have mem (a) : ops a ∈ t.filter (fun v => !price v) := by
    rcases a with ⟨z,b⟩
    cases b
    · exact List.mem_filter.mpr ⟨got z, by simp [ops,price,cross_marked]⟩
    · exact List.mem_filter.mpr ⟨(each z).1, by simp [ops,price,cross_marked]⟩
  have inj : Function.Injective ops := by
    rintro ⟨z,b⟩ ⟨v,c⟩ eq
    cases b <;> cases c <;> simp [ops,Op.step.injEq,Op.ax.injEq] at eq ⊢
    · exact crossCodes eq.2.1
    · exact crossCodes eq
  let L := t.filter (fun v => !price v)
  let f (z : (Fin 4 × Fin 4) × Bool) : ↑L.toFinset := ⟨ops z,List.mem_toFinset.mpr (mem z)⟩
  have fi : Function.Injective f := fun _ _ he => inj (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f fi
  have first : 32 ≤ L.toFinset.card := by
    rw [← Fintype.card_coe]
    exact hc
  exact first.trans (List.toFinset_card_le (l:=L))
theorem complement (t : List Op) :
    (t.filter price).length + (t.filter (fun v => !price v)).length=t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => cases h : price a <;> simp [h] <;> omega
theorem to_columns {π : List C} (der : IsDerivation deleted π)
    (u : ∀ j, unit j∈π) :
    ∃ s, IsDerivation rawCore s ∧ s.length+32≤π.length ∧ ∀ j, col j∈s := by
  obtain ⟨t,run,eq⟩:=record der
  have mu (j) : unit j∈t.map output := eq ▸ u j
  obtain ⟨s,ds,len,reps⟩:=compile run
  have charge:=fees run mu
  have total:=complement t
  have phys : t.length=π.length := by simpa using congrArg List.length eq
  refine ⟨s,ds,by omega,fun j=>col_exact ds j ?_⟩
  simpa only [unit_wide] using reps _ (mu j)
def c1 : C := {((0,0),false), ((4,0),false)}
def c2 : C := {((1,0),true), ((2,0),true), ((3,0),true), ((4,0),false)}
def c3 : C := {((1,0),false), ((4,0),false)}
def c4 : C := {((2,0),true), ((3,0),true), ((4,0),false)}
def c5 : C := {((2,0),false), ((4,0),false)}
def c6 : C := {((3,0),true), ((4,0),false)}
def c7 : C := {((3,0),false), ((4,0),false)}
def c8 : C := {((4,0),false)}
def c9 : C := {((0,1),false), ((4,1),false)}
def c10 : C := {((1,1),true), ((2,1),true), ((3,1),true), ((4,1),false)}
def c11 : C := {((1,1),false), ((4,1),false)}
def c12 : C := {((2,1),true), ((3,1),true), ((4,1),false)}
def c13 : C := {((2,1),false), ((4,1),false)}
def c14 : C := {((3,1),true), ((4,1),false)}
def c15 : C := {((3,1),false), ((4,1),false)}
def c16 : C := {((4,1),false)}
def c17 : C := {((0,2),false), ((4,2),false)}
def c18 : C := {((1,2),true), ((2,2),true), ((3,2),true), ((4,2),false)}
def c19 : C := {((1,2),false), ((4,2),false)}
def c20 : C := {((2,2),true), ((3,2),true), ((4,2),false)}
def c21 : C := {((2,2),false), ((4,2),false)}
def c22 : C := {((3,2),true), ((4,2),false)}
def c23 : C := {((3,2),false), ((4,2),false)}
def c24 : C := {((4,2),false)}
def c25 : C := {((0,3),false), ((4,3),false)}
def c26 : C := {((1,3),true), ((2,3),true), ((3,3),true), ((4,3),false)}
def c27 : C := {((1,3),false), ((4,3),false)}
def c28 : C := {((2,3),true), ((3,3),true), ((4,3),false)}
def c29 : C := {((2,3),false), ((4,3),false)}
def c30 : C := {((3,3),true), ((4,3),false)}
def c31 : C := {((3,3),false), ((4,3),false)}
def c32 : C := {((4,3),false)}
def suffix : List C := [c32, c31, c30, c29, c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]

theorem widen {π : List C} (d : IsDerivation rawCore π) : IsDerivation deleted π := by
  induction d with
  | nil => exact .nil
  | ax _ raw ih => exact .ax ih (Or.inl raw)
  | res _ mp mn rule ih => exact .res ih mp mn rule
set_option maxHeartbeats 3200000 in
theorem build (π : List C) (d : IsDerivation rawCore π) (cols : ∀ h, col h∈π) :
    IsDerivation deleted (suffix++π) := by
  have der:=widen d
  let l1 := c1 :: π
  have d1 : IsDerivation deleted l1 := .ax der (Or.inr (by decide +kernel))
  let l2 := c2 :: l1
  have d2 : IsDerivation deleted l2 := .res d1 (List.mem_cons_of_mem c1 (cols 0)) ((show c1 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l3 := c3 :: l2
  have d3 : IsDerivation deleted l3 := .ax d2 (Or.inr (by decide +kernel))
  let l4 := c4 :: l3
  have d4 : IsDerivation deleted l4 := .res d3 (List.mem_cons_of_mem c3 ((show c2 ∈ _ :: _ from List.mem_cons_self))) ((show c3 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l5 := c5 :: l4
  have d5 : IsDerivation deleted l5 := .ax d4 (Or.inr (by decide +kernel))
  let l6 := c6 :: l5
  have d6 : IsDerivation deleted l6 := .res d5 (List.mem_cons_of_mem c5 ((show c4 ∈ _ :: _ from List.mem_cons_self))) ((show c5 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l7 := c7 :: l6
  have d7 : IsDerivation deleted l7 := .ax d6 (Or.inr (by decide +kernel))
  let l8 := c8 :: l7
  have d8 : IsDerivation deleted l8 := .res d7 (List.mem_cons_of_mem c7 ((show c6 ∈ _ :: _ from List.mem_cons_self))) ((show c7 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l9 := c9 :: l8
  have d9 : IsDerivation deleted l9 := .ax d8 (Or.inr (by decide +kernel))
  let l10 := c10 :: l9
  have d10 : IsDerivation deleted l10 := .res d9 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 1)))))))))) ((show c9 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l11 := c11 :: l10
  have d11 : IsDerivation deleted l11 := .ax d10 (Or.inr (by decide +kernel))
  let l12 := c12 :: l11
  have d12 : IsDerivation deleted l12 := .res d11 (List.mem_cons_of_mem c11 ((show c10 ∈ _ :: _ from List.mem_cons_self))) ((show c11 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l13 := c13 :: l12
  have d13 : IsDerivation deleted l13 := .ax d12 (Or.inr (by decide +kernel))
  let l14 := c14 :: l13
  have d14 : IsDerivation deleted l14 := .res d13 (List.mem_cons_of_mem c13 ((show c12 ∈ _ :: _ from List.mem_cons_self))) ((show c13 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l15 := c15 :: l14
  have d15 : IsDerivation deleted l15 := .ax d14 (Or.inr (by decide +kernel))
  let l16 := c16 :: l15
  have d16 : IsDerivation deleted l16 := .res d15 (List.mem_cons_of_mem c15 ((show c14 ∈ _ :: _ from List.mem_cons_self))) ((show c15 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l17 := c17 :: l16
  have d17 : IsDerivation deleted l17 := .ax d16 (Or.inr (by decide +kernel))
  let l18 := c18 :: l17
  have d18 : IsDerivation deleted l18 := .res d17 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 2)))))))))))))))))) ((show c17 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l19 := c19 :: l18
  have d19 : IsDerivation deleted l19 := .ax d18 (Or.inr (by decide +kernel))
  let l20 := c20 :: l19
  have d20 : IsDerivation deleted l20 := .res d19 (List.mem_cons_of_mem c19 ((show c18 ∈ _ :: _ from List.mem_cons_self))) ((show c19 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l21 := c21 :: l20
  have d21 : IsDerivation deleted l21 := .ax d20 (Or.inr (by decide +kernel))
  let l22 := c22 :: l21
  have d22 : IsDerivation deleted l22 := .res d21 (List.mem_cons_of_mem c21 ((show c20 ∈ _ :: _ from List.mem_cons_self))) ((show c21 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l23 := c23 :: l22
  have d23 : IsDerivation deleted l23 := .ax d22 (Or.inr (by decide +kernel))
  let l24 := c24 :: l23
  have d24 : IsDerivation deleted l24 := .res d23 (List.mem_cons_of_mem c23 ((show c22 ∈ _ :: _ from List.mem_cons_self))) ((show c23 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l25 := c25 :: l24
  have d25 : IsDerivation deleted l25 := .ax d24 (Or.inr (by decide +kernel))
  let l26 := c26 :: l25
  have d26 : IsDerivation deleted l26 := .res d25 (List.mem_cons_of_mem c25 (List.mem_cons_of_mem c24 (List.mem_cons_of_mem c23 (List.mem_cons_of_mem c22 (List.mem_cons_of_mem c21 (List.mem_cons_of_mem c20 (List.mem_cons_of_mem c19 (List.mem_cons_of_mem c18 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 3)))))))))))))))))))))))))) ((show c25 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l27 := c27 :: l26
  have d27 : IsDerivation deleted l27 := .ax d26 (Or.inr (by decide +kernel))
  let l28 := c28 :: l27
  have d28 : IsDerivation deleted l28 := .res d27 (List.mem_cons_of_mem c27 ((show c26 ∈ _ :: _ from List.mem_cons_self))) ((show c27 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l29 := c29 :: l28
  have d29 : IsDerivation deleted l29 := .ax d28 (Or.inr (by decide +kernel))
  let l30 := c30 :: l29
  have d30 : IsDerivation deleted l30 := .res d29 (List.mem_cons_of_mem c29 ((show c28 ∈ _ :: _ from List.mem_cons_self))) ((show c29 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l31 := c31 :: l30
  have d31 : IsDerivation deleted l31 := .ax d30 (Or.inr (by decide +kernel))
  let l32 := c32 :: l31
  have d32 : IsDerivation deleted l32 := .res d31 (List.mem_cons_of_mem c31 ((show c30 ∈ _ :: _ from List.mem_cons_self))) ((show c31 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact d32

set_option maxHeartbeats 3200000 in
theorem from_columns {π : List C} (d : IsDerivation rawCore π) (c : ∀ j, col j∈π) :
    ∃ t, IsDerivation deleted t ∧ t.length=π.length+32 ∧ ∀ j, unit j∈t := by
  have size : suffix.length=32 := rfl
  refine ⟨suffix++π,build _ d c,by rw [List.length_append,size,Nat.add_comm],fun j=>?_⟩
  apply List.mem_append.mpr
  left
  fin_cases j <;> decide +kernel


theorem budgets (k : ℕ) :
    (∃ t, IsDerivation deleted t ∧ t.length≤k+32 ∧ ∀ j, unit j∈t) ↔
    (∃ s, IsDerivation rawCore s ∧ s.length≤k ∧ ∀ j, col j∈s) := by
  constructor
  · rintro ⟨t,d,l,u⟩
    obtain ⟨s,ds,ls,cols⟩:=to_columns d u
    exact ⟨s,ds,by omega,cols⟩
  · rintro ⟨s,d,l,cols⟩
    obtain ⟨t,dt,lt,u⟩:=from_columns d cols
    exact ⟨t,dt,by omega,u⟩


abbrev Z := Fin 4 × Fin 4
def partialRaw (S : Finset Z) : Set C := {c | c∈rawCore ∨ ∃ z∈S, c=cross z}
def fiber (S : Finset Z) (h : Fin 4) := univ.filter fun i : Fin 4 => (i,h) ∈ S
def part (h : Fin 4) (s : Finset (Fin 4)) : C :=
  ((univ \ s).image fun i : Fin 4 => ((i.castSucc,h),true)) ∪
  (if s.Nonempty then unit h else ∅)

private theorem unchanged {S : Finset Z} {z : Z} {h : Fin 4} (ne : h≠z.2) :
    fiber (insert z S) h = fiber S h := by
  ext i
  have n : (i,h) ≠ z := fun e => ne (congrArg Prod.snd e)
  simp [fiber,n]
private theorem updated (S : Finset Z) (z : Z) :
    fiber (insert z S) z.2 = insert z.1 (fiber S z.2) := by
  rcases z with ⟨i,h⟩
  ext k
  simp [fiber]
set_option maxRecDepth 12000 in
private theorem localStep : ∀ h i : Fin 4, ∀ s : Finset (Fin 4), i∉s →
    IsResolvent (part h s) (cross (i,h)) (part h (insert i s)) := by
  intro h i s ns
  refine ⟨(i.castSucc,h),?_,?_,?_⟩
  · have ok : ∀ h i : Fin 4, ∀ s : Finset (Fin 4), i∉s →
        ((i.castSucc,h),true) ∈ part h s := by decide +kernel
    exact ok h i s ns
  · simp [cross]
  · have ok : ∀ h i : Fin 4, ∀ s : Finset (Fin 4), i∉s →
        part h (insert i s) = join (part h s) (cross (i,h)) (i.castSucc,h) := by decide +kernel
    exact ok h i s ns

private theorem bump {F : Set C} {p : List C} {S : Finset Z}
    (d : IsDerivation F p) (outputs : ∀ h, part h (fiber S h) ∈ p)
    (z : Z) (nz : z∉S) (source : cross z ∈ F) :
    ∃ t, IsDerivation F t ∧ t.length=p.length+2 ∧
      ∀ h, part h (fiber (insert z S) h) ∈ t := by
  have n : z.1 ∉ fiber S z.2 := by simpa [fiber] using nz
  have rs := localStep z.2 z.1 (fiber S z.2) n
  let t := part z.2 (insert z.1 (fiber S z.2)) :: cross z :: p
  refine ⟨t,IsDerivation.res (IsDerivation.ax d source)
    (List.mem_cons_of_mem _ (outputs z.2)) List.mem_cons_self rs,by simp [t],?_⟩
  intro h
  by_cases e : h=z.2
  · subst h
    rw [updated]
    exact List.mem_cons_self
  · rw [unchanged e]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (outputs h))

theorem walk {F : Set C} (S E : Finset Z) (dis : ∀ z∈E, z∉S)
    (sources : ∀ z∈E, cross z ∈ F) {p : List C}
    (d : IsDerivation F p) (outputs : ∀ h, part h (fiber S h) ∈ p) :
    ∃ t, IsDerivation F t ∧ t.length=p.length+2*E.card ∧
      ∀ h, part h (fiber (S ∪ E) h) ∈ t := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨p,d,by simp,by simpa using outputs⟩
  | @insert z E nz ih =>
    have di : ∀ i∈E, i∉S := fun i hi => dis i (mem_insert_of_mem hi)
    have so : ∀ i∈E, cross i ∈ F := fun i hi => sources i (mem_insert_of_mem hi)
    obtain ⟨t,dt,len,ready⟩ := ih di so
    have fresh : z∉S∪E := by simp [dis z (mem_insert_self _ _),nz]
    obtain ⟨u,du,lu,outs⟩ := bump dt ready z fresh (sources z (mem_insert_self _ _))
    refine ⟨u,du,?_,?_⟩
    · rw [card_insert_of_notMem nz]
      omega
    · have eq : S ∪ insert z E = insert z (S ∪ E) := by ext a; simp <;> tauto
      simpa [eq] using outs

private theorem raise {F H : Set C} (sub : ∀ c∈F, c∈H) {p : List C}
    (d : IsDerivation F p) : IsDerivation H p := by
  induction d with
  | nil => exact .nil
  | ax _ h ih => exact .ax ih (sub _ h)
  | res _ a b r ih => exact .res ih a b r

private theorem endpoints : ∀ h : Fin 4, part h ∅=col h ∧ part h univ=unit h := by decide +kernel

theorem allPartialBudgets (S : Finset Z) (k : Nat) :
    (∃ t, IsDerivation (partialRaw S) t ∧ t.length≤k+2*S.card ∧
          ∀ h, part h (fiber S h)∈t) ↔
    (∃ p, IsDerivation rawCore p ∧ p.length≤k ∧ ∀ h, col h∈p) := by
  classical
  constructor
  · rintro ⟨t,dt,lt,puts⟩
    have sub : ∀ c∈partialRaw S, c∈deleted := by
      intro c hc
      rcases hc with rc|⟨z,_,rfl⟩
      · exact Or.inl rc
      · exact Or.inr (cross_marked z)
    have dt' := raise sub dt
    have sources : ∀ z∈(univ \ S), cross z ∈ deleted := fun z _ => Or.inr (cross_marked z)
    obtain ⟨u,du,lu,outs⟩ := walk S (univ \ S) (fun z hz => (mem_sdiff.mp hz).2) sources dt' puts
    have all : S ∪ (univ \ S) = univ := by ext z; simp <;> tauto
    have ends : ∀ h, unit h ∈ u := by
      intro h
      have hh := outs h
      simpa [all,fiber,(endpoints h).2] using hh
    have card : (univ \ S).card = 16-S.card := by
      rw [card_sdiff_of_subset (subset_univ S)]
      rfl
    have bound : S.card≤16 := by
      have h := card_le_card (subset_univ S)
      exact h
    apply (budgets k).mp
    refine ⟨u,du,?_,ends⟩
    omega
  · rintro ⟨p,dp,lp,cols⟩
    have dh : IsDerivation (partialRaw S) p := raise (fun _ h => Or.inl h) dp
    have puts : ∀ h, part h (fiber ∅ h) ∈ p := by
      intro h
      simpa [fiber,(endpoints h).1] using cols h
    obtain ⟨t,dt,lt,outs⟩ := walk ∅ S (by simp) (fun z hz=>Or.inr ⟨z,hz,rfl⟩) dh puts
    exact ⟨t,dt,by omega,by simpa using outs⟩

end PEqualNP.Outside.L_pcx_167_aux.PartialMarker
