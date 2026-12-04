import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_169_aux.Marker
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
def rawCore (c : C) := c∈PHP 5 4 ∧ ∀ l∈c, l.1.1 ≠ 4
def cross (z : Fin 4 × Fin 4) : C := {((z.1.castSucc,z.2),false),((4,z.2),false)}
def marked (c : C) : Bool := (Finset.univ : Finset (Fin 4 × Fin 4)).any fun z => c==cross z
def deleted (c : C) : Prop := rawCore c ∨ marked c=true
def price : Op → Bool
  | .ax c => !marked c
  | .step _ n _ => !marked n
def clean (c : C) := ∀ j : Fin 4, ((4,j),true)∉c
theorem cross_mem {c : C} (h : marked c=true) : ∃ z, c=cross z := by
  simpa [marked] using h
theorem cross_clean (z : Fin 4 × Fin 4) : clean (cross z) := by
  rcases z with ⟨i,j⟩;fin_cases i <;> fin_cases j <;> decide +kernel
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
theorem raw_wide {c : C} (h : rawCore c) : wide c=c := by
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
        · exact Or.inr ⟨c,List.mem_cons_self,(raw_wide h).ge⟩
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
theorem models (z : Fin 4 × Fin 4) {c : C} (h : rawCore c) : sat (board z) c := by
  rcases h with ⟨raw,rows⟩
  rcases raw with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
  · have ne : i≠4 := rows ((i,(0 : Fin 4)),true) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨j,ok⟩ := (boardRow z).1 i ne
    exact ⟨((i,j),true),Finset.mem_image_of_mem _ (Finset.mem_univ _),ok⟩
  · rcases (boardRow z).2 i j h ne with f|f
    · exact ⟨_,by simp,f⟩
    · exact ⟨_,by simp,f⟩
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
  rcases z with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> decide +revert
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
end PEqualNP.Outside.L_pcx_169_aux.Marker
