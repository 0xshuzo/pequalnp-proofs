import PEqualNP.Defs
namespace FinalFee
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def join (p n : C) (w : V) := p.erase (w,true) ∪ n.erase (w,false)
inductive Op
  | ax (c : C)
  | step (p n : C) (w : V)
  deriving DecidableEq
def output : Op → C
  | .ax c => c
  | .step p n w => join p n w
def keep (z : V) : Op → Bool
  | .ax c => decide ((z,false)∉c)
  | .step p n w => decide (w≠z ∧ (z,false)∉join p n w)
inductive Run : List Op → Prop
  | nil : Run []
  | ax {t : List Op} (h : Run t) {c : C} (raw : c∈PHP 5 4) : Run (.ax c::t)
  | step {t : List Op} (h : Run t) {p n : C} {w : V}
      (pa : p∈t.map output) (na : n∈t.map output) (pos : (w,true)∈p) (neg : (w,false)∈n) :
      Run (.step p n w::t)
theorem record {p : List C} (h : IsDerivation (PHP 5 4) p) : ∃ t, Run t ∧ t.map output=p := by
  induction h with
  | nil => exact ⟨[], Run.nil,rfl⟩
  | @ax p c h raw ih =>
    obtain ⟨t,run,rfl⟩ := ih
    exact ⟨.ax c::t,run.ax raw,rfl⟩
  | @res t p n c h mp mn rs ih =>
    obtain ⟨u,run,rfl⟩ := ih
    obtain ⟨w,pp,nn,rfl⟩ := rs
    exact ⟨.step p n w::u,run.step mp mn pp nn,rfl⟩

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
theorem trace {t : List Op} (hist : Run t) {s : V→Bool} {key : C}
    (only : ∀ c∈PHP 5 4, fails s c → c=key)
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

theorem emptyStep {t : List Op} (h : Run t) (f : (∅ : C)∈t.map output) :
    ∃ z, Op.step {(z,true)} {(z,false)} z∈t := by
  induction h with
  | nil => simp at f
  | @ax t h c hc ih =>
    rcases List.mem_cons.mp f with e|m
    · change ∅=c at e
      subst c
      rcases hc with ⟨i,hi⟩|⟨i,j,k,_,hk⟩
      · have : ((i,(0 : Fin 4)),true)∈(∅ : C) := by rw [hi];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp at this
      · have mm : ((i,k),false)∈(∅ : C) := by
          rw [hk]
          exact Finset.mem_insert_self _ _
        exact (Finset.notMem_empty _ mm).elim
    · obtain ⟨z,hz⟩ := ih m;exact ⟨z,List.mem_cons_of_mem _ hz⟩
  | @step t H p n w mp mn pp nn ih =>
    rcases List.mem_cons.mp f with e|m
    · change ∅=p.erase (w,true) ∪ n.erase (w,false) at e
      have ep : p={(w,true)} := by
        ext u
        by_cases h : u=(w,true)
        · subst u;simp [pp]
        · simp only [Finset.mem_singleton,h,iff_false]
          intro x
          have : u∈(∅ : C) := e.symm ▸ (Finset.mem_union_left (n.erase (w,false)) (Finset.mem_erase.mpr ⟨h,x⟩))
          exact Finset.notMem_empty _ this
      have en : n={(w,false)} := by
        ext u
        by_cases h : u=(w,false)
        · subst u;simp [nn]
        · simp only [Finset.mem_singleton,h,iff_false]
          intro x
          have : u∈(∅ : C) := e.symm ▸ (Finset.mem_union_right (p.erase (w,true)) (Finset.mem_erase.mpr ⟨h,x⟩))
          exact Finset.notMem_empty _ this
      subst p;subst n;exact ⟨w,List.mem_cons_self⟩
    · obtain ⟨z,hz⟩ := ih m;exact ⟨z,List.mem_cons_of_mem _ hz⟩
theorem nine {t : List Op} (h : Run t) (e : (∅ : C)∈t.map output) :
    ∃ z, 9 ≤ (t.filter fun v => !(keep z v)).length := by
  classical
  obtain ⟨z,root⟩ := emptyStep h e
  have mark (i : Fin 4) : .ax (key z i)∈t ∧ ∃ q w, Op.step q (key z i) w∈t := by
    obtain ⟨a,k⟩ := trace h (onlyKey z i) (keyFacts z i).2.2.2 _ e (by simp [fails])
    exact ⟨a,k.resolve_left (Ne.symm (keyFacts z i).2.2.1)⟩
  choose q w found using fun i => (mark i).2
  let ops : Fin 9 → Op := ![Op.ax (key z 0),.ax (key z 1),.ax (key z 2),.ax (key z 3),
    .step (q 0) (key z 0) (w 0),.step (q 1) (key z 1) (w 1),
    .step (q 2) (key z 2) (w 2),.step (q 3) (key z 3) (w 3),.step {(z,true)} {(z,false)} z]
  have killed (i : Fin 4) : keep z (.step (q i) (key z i) (w i))=false := by
    by_cases hz : w i=z
    · simp [keep,hz]
    · have m : (z,false)∈join (q i) (key z i) (w i) :=
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp [Ne.symm hz],(keyFacts z i).1⟩)
      simp [keep,m]
  have member : ∀i, ops i ∈ t.filter (fun v => !(keep z v)) := by
    intro i
    fin_cases i <;> simp only [ops, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      Finset.mem_singleton] <;> apply List.mem_filter.mpr <;>
      first | exact ⟨(mark _).1,by simp [keep,(keyFacts z _).1]⟩
            | exact ⟨found _,by simp [killed]⟩
            | exact ⟨root,by simp [keep]⟩
  have inj : Function.Injective ops := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | simp [ops, Op.ax.injEq, Op.step.injEq,
      (keys z).eq_iff, (keyFacts z _).2.1, Ne.symm (keyFacts z _).2.1] at eq
  let L := t.filter (fun v => !(keep z v))
  let f (i : Fin 9) : ↑L.toFinset := ⟨ops i,List.mem_toFinset.mpr (member i)⟩
  have fi : Function.Injective f := fun _ _ he => inj (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f fi
  have a : 9 ≤ L.toFinset.card := by
    calc
      9 = Fintype.card (Fin 9) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card ↥L.toFinset := hc
      _ = L.toFinset.card := Fintype.card_coe _
  exact ⟨z,a.trans (List.toFinset_card_le (l:=L))⟩

def clean (z : V) : Set C := {c | c∈PHP 5 4 ∧ (z,false)∉c}
def covers (z : V) (s : List C) (c : C) := (z,false)∉c → ∃ d∈s,d ⊆ insert (z,true) c
theorem compile (z : V) {t : List Op} (r : Run t) :
    ∃ s : List C, IsDerivation (clean z) s ∧ s.length ≤ (t.filter (keep z)).length ∧
      ∀ c∈t.map output,covers z s c := by
  induction r with
  | nil => exact ⟨[],IsDerivation.nil,by simp,by simp⟩
  | @ax t H c raw ih =>
    obtain ⟨s,der,len,rep⟩ := ih
    by_cases vis : (z,false)∉c
    · refine ⟨c::s,IsDerivation.ax der ⟨raw,vis⟩,by simpa [keep,vis] using len,?_⟩
      intro q m good
      rcases List.mem_cons.mp m with rfl|old
      · exact ⟨_,List.mem_cons_self,Finset.subset_insert _ _⟩
      · obtain ⟨d,hd,inc⟩ := rep _ old good
        exact ⟨d,List.mem_cons_of_mem _ hd,inc⟩
    · refine ⟨s,der,by simpa [keep,vis] using len,?_⟩
      intro q m good
      rcases List.mem_cons.mp m with rfl|old
      · exact (vis good).elim
      · exact rep _ old good
  | @step t H p n w mp mn pp nn ih =>
    obtain ⟨s,der,len,rep⟩ := ih
    let out := join p n w
    have oldSize : s.length ≤ ((Op.step p n w::t).filter (keep z)).length := by
      by_cases fee : keep z (Op.step p n w)=true <;> simp [List.filter_cons,fee] <;> omega
    have copy (head : covers z s out) : ∃ v : List C, IsDerivation (clean z) v ∧
        v.length ≤ ((Op.step p n w::t).filter (keep z)).length ∧
        ∀ c∈(Op.step p n w::t).map output,covers z v c := by
      refine ⟨s,der,oldSize,?_⟩
      intro c m;rcases List.mem_cons.mp m with rfl|old
      · exact head
      · exact rep _ old
    by_cases visible : (z,false)∉out
    · have hpos : (z,false)∉p := by
        intro hp
        exact visible (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,hp⟩))
      obtain ⟨l,ml,il⟩ := rep _ mp hpos
      by_cases same : w=z
      · apply copy;intro _;refine ⟨l,ml,?_⟩
        intro u hu
        rcases Finset.mem_insert.mp (il hu) with e|m
        · exact Finset.mem_insert.mpr (Or.inl e)
        · by_cases e : u=(w,true)
          · exact Finset.mem_insert.mpr (Or.inl (same ▸ e))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,m⟩))
      · have hneg : (z,false)∉n := by
          intro h
          exact visible (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp [Ne.symm same],h⟩))
        obtain ⟨b,mb,ib⟩ := rep _ mn hneg
        have left : l.erase (w,true) ⊆ insert (z,true) out := by
          intro u hu
          obtain ⟨ne,h⟩ := Finset.mem_erase.mp hu
          rcases Finset.mem_insert.mp (il h) with e|m
          · exact Finset.mem_insert.mpr (Or.inl e)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩))
        have right : b.erase (w,false) ⊆ insert (z,true) out := by
          intro u hu
          obtain ⟨ne,h⟩ := Finset.mem_erase.mp hu
          rcases Finset.mem_insert.mp (ib h) with e|m
          · exact Finset.mem_insert.mpr (Or.inl e)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,m⟩))
        by_cases lp : (w,true)∈l
        · by_cases bn : (w,false)∈b
          · let c := join l b w
            have step : IsDerivation (clean z) (c::s) := IsDerivation.res der ml mb ⟨w,lp,bn,rfl⟩
            have fee : keep z (.step p n w)=true := by simpa [keep,out] using And.intro same visible
            refine ⟨c::s,step,by simpa [List.filter_cons,fee] using len,?_⟩
            intro a m g
            rcases List.mem_cons.mp m with rfl|old
            · exact ⟨c,List.mem_cons_self,Finset.union_subset left right⟩
            · obtain ⟨v,mv,i⟩ := rep _ old g
              exact ⟨v,List.mem_cons_of_mem _ mv,i⟩
          · apply copy
            intro _
            exact ⟨b,mb,by simpa [Finset.erase_eq_of_notMem bn] using right⟩
        · apply copy
          intro _
          exact ⟨l,ml,by simpa [Finset.erase_eq_of_notMem lp] using left⟩
    · exact copy (fun g => (visible g).elim)

theorem cleanSat (z : V) (c : C) (raw : c∈clean z) : ¬ fails (posboard z) c := by
  rcases raw with ⟨hc,vis⟩
  rcases hc with ⟨i,rfl⟩|⟨i,j,h,ne,rfl⟩
  · have all : ∀z : V,∀i : Fin 5,bad (posboard z) (row i)=false := by decide +kernel
    simpa [bad,fails,row] using all z i
  · have all : ∀z : V,∀i j : Fin 5,∀h : Fin 4, i≠j → (z,false)∉collision i j h →
        bad (posboard z) (collision i j h)=false := by decide +kernel
    simpa [bad,fails,collision] using all z i j h ne vis

theorem noneEmpty (z : V) {s : List C} (der : IsDerivation (clean z) s) :
    ∀ c∈s,¬fails (posboard z) c := by
  induction der with
  | nil => simp
  | @ax p c h raw ih =>
    intro d m;rcases List.mem_cons.mp m with rfl|old
    · exact cleanSat z _ raw
    · exact ih _ old
  | @res s p n c h mp mn rs ih =>
    intro d m;rcases List.mem_cons.mp m with rfl|old
    · obtain ⟨w,_,_,rfl⟩ := rs
      intro bad
      exact (chooseParent bad).elim (ih _ mp) (ih _ mn)
    · exact ih _ old

theorem unitAt (z : V) {t : List Op} (r : Run t) (e : (∅ : C)∈t.map output) :
    ∃ s : List C, IsDerivation (clean z) s ∧ {(z,true)}∈s ∧ s.length≤(t.filter (keep z)).length := by
  obtain ⟨s,der,len,rep⟩ := compile z r
  obtain ⟨d,md,inc⟩ := rep _ e (by simp)
  have no : d ≠ ∅ := by intro eq;exact noneEmpty z der _ md (eq ▸ (by simp [fails]))
  have a : d={(z,true)} := by
    have sub : d ⊆ {(z,true)} := by simpa using inc
    have m := Finset.nonempty_iff_ne_empty.mpr no
    obtain ⟨v,hv⟩ := m
    have eq := Finset.mem_singleton.mp (sub hv)
    exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ hv))
  exact ⟨s,der,a ▸ md,len⟩

theorem keepPartition (z : V) (t : List Op) :
    (t.filter (keep z)).length + (t.filter (fun v => !(keep z v))).length = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => cases ha : keep z a <;> simp [List.filter_cons,ha] at * <;> omega

theorem positivePrice {p : List C} (ref : IsRefutation (PHP 5 4) p) :
    ∃ z, ∃ s : List C, IsDerivation (clean z) s ∧ {(z,true)}∈s ∧ s.length+9≤p.length := by
  obtain ⟨t,r,eq⟩ := record ref.1
  have e : (∅ : C)∈t.map output := by rw [eq]; exact ref.2
  obtain ⟨z,lost⟩ := nine r e
  obtain ⟨s,h,unit,price⟩ := unitAt z r e
  have both := keepPartition z t
  have hl : t.length=p.length := by simpa using congrArg List.length eq
  exact ⟨z,s,h,unit,by omega⟩

theorem budget120 {p : List C} (ref : IsRefutation (PHP 5 4) p) (budget : p.length≤129) :
    ∃ z, ∃ s : List C, IsDerivation (clean z) s ∧ {(z,true)}∈s ∧ s.length≤120 := by
  obtain ⟨z,s,h,m,b⟩ := positivePrice ref
  exact ⟨z,s,h,m,by omega⟩
end FinalFee
