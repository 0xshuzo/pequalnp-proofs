import PEqualNP.Defs

namespace ShortSquare
open PEqualNP.ProofComplexity Finset
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := Clause V
def hasSub (π : List (C V)) (c : C V) := ∃ d ∈ π, d ⊆ c
def extendsTape (π τ : List (C V)) := ∀ c ∈ π, c ∈ τ

theorem carry {π τ : List (C V)} {c : C V} (s : extendsTape π τ)
    (h : hasSub π c) : hasSub τ c := by
  obtain ⟨d,mem,sub⟩ := h
  exact ⟨d,s _ mem,sub⟩

theorem one {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    {p n z : C V} (hp : hasSub π p) (hn : hasSub π n) (v : V)
    (pos : p.erase (v,true) ⊆ z) (neg : n.erase (v,false) ⊆ z) :
    ∃ τ, IsDerivation F τ ∧ extendsTape π τ ∧ τ.length ≤ π.length+1 ∧ hasSub τ z := by
  obtain ⟨a,ma,sa⟩ := hp
  obtain ⟨b,mb,sb⟩ := hn
  by_cases pa : (v,true) ∈ a
  · by_cases nb : (v,false) ∈ b
    · let c := a.erase (v,true) ∪ b.erase (v,false)
      refine ⟨c::π, IsDerivation.res d ma mb ⟨v,pa,nb,rfl⟩,
        fun j hj => List.mem_cons_of_mem _ hj, by simp,
        c, List.mem_cons_self, ?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with hl | hl
      · exact pos (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sa (Finset.mem_erase.mp hl).2⟩)
      · exact neg (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sb (Finset.mem_erase.mp hl).2⟩)
    · refine ⟨π,d,fun _ h => h,by omega,b,mb,?_⟩
      intro l hl
      exact neg (Finset.mem_erase.mpr ⟨fun eq => nb (eq ▸ hl),sb hl⟩)
  · refine ⟨π,d,fun _ h => h,by omega,a,ma,?_⟩
    intro l hl
    exact pos (Finset.mem_erase.mpr ⟨fun eq => pa (eq ▸ hl),sa hl⟩)

def demand (x y : V) : C V := {(x,true),(y,true)}
def guardWord (x y : V) : C V := {(x,false),(y,false)}
def unitWord (x : V) : C V := {(x,false)}

theorem cutRow {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    (x y z : V) (dy : hasSub π (demand y z))
    (gy : hasSub π (guardWord x y)) (gz : hasSub π (guardWord x z)) :
    ∃ τ, IsDerivation F τ ∧ extendsTape π τ ∧ τ.length ≤ π.length+2 ∧ hasSub τ (unitWord x) := by
  let middle : C V := {(z,true),(x,false)}
  obtain ⟨τ,dt,st,lt,mid⟩ := one d dy gy y (z:=middle)
    (by intro l h; simp_all [demand,middle] <;> aesop)
    (by intro l h; simp_all [guardWord,middle] <;> aesop)
  obtain ⟨υ,du,su,lu,hu⟩ := one dt mid (carry st gz) z (z:=unitWord x)
    (by intro l h; simp_all [middle,unitWord] <;> aesop)
    (by intro l h; simp_all [guardWord,unitWord] <;> aesop)
  exact ⟨υ,du,fun i hi => su i (st i hi),by omega,hu⟩

theorem finish {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    (x w y z : V) (dx : hasSub π (demand x w)) (dy : hasSub π (demand y z))
    (gxy : hasSub π (guardWord x y)) (gxz : hasSub π (guardWord x z))
    (gwy : hasSub π (guardWord w y)) (gwz : hasSub π (guardWord w z)) :
    ∃ ρ, IsRefutation F ρ ∧ ρ.length ≤ π.length + 6 := by
  obtain ⟨τ,dt,st,lt,ux⟩ := cutRow d x y z dy gxy gxz
  obtain ⟨υ,du,su,lu,uw⟩ := cutRow dt w y z (carry st dy) (carry st gwy) (carry st gwz)
  obtain ⟨η,de,se,le,hw⟩ := one du (carry su (carry st dx)) (carry su ux) x
    (z:={(w,true)}) (by intro l h; simp_all [demand] <;> aesop) (by simp [unitWord])
  obtain ⟨ρ,dr,sr,lr,empty⟩ := one de hw (carry se uw) w
    (z:=∅) (by simp) (by simp [unitWord])
  obtain ⟨c,mc,sc⟩ := empty
  have ec : c=∅ := Finset.Subset.antisymm sc (Finset.empty_subset _)
  exact ⟨ρ,⟨dr,ec ▸ mc⟩,by omega⟩

end ShortSquare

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

end FinalFee

namespace Triangle165
open PEqualNP.ProofComplexity Finset FinalFee ShortSquare
abbrev Pin := Fin 5 × Fin 4
abbrev Cl := Clause Pin

def shape (s : List Cl) (z v : Pin) (b : Bool) :=
  hasSub s ({(z,!b)} : Cl) ∧ hasSub s ({(v,true),(z,b)} : Cl) ∧ hasSub s ({(v,false),(z,b)} : Cl)

theorem noRaw (z : Pin) (b : Bool) : ({(z,b)} : Cl) ∉ PHP 5 4 := by
  rintro (⟨r,eq⟩|⟨i,j,k,ne,eq⟩)
  · have get (k : Fin 4) : ((r,k),true) ∈ ({(z,b)} : Cl) := by rw [eq]; exact mem_image_of_mem _ (mem_univ _)
    have bad := (Finset.mem_singleton.mp (get 0)).trans (Finset.mem_singleton.mp (get 1)).symm
    have absurd := congrArg (fun l : Literal Pin => l.1.2.val) bad
    exact (by decide : (0 : Nat) ≠ 1) absurd
  · have hi : ((i,k),false) ∈ ({(z,b)} : Cl) := by rw [eq]; exact mem_insert_self _ _
    have hj : ((j,k),false) ∈ ({(z,b)} : Cl) := by rw [eq]; simp
    have same := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    have e : i=j := congrArg (fun l : Literal Pin => l.1.1) same
    subst j; simp at ne

theorem actual {t : List Op} (run : Run t) : IsDerivation (PHP 5 4) (t.map output) := by
  induction run with
  | nil => exact .nil
  | ax _ ax ih => exact .ax ih ax
  | @step _ _ p n v hp hn pp nn ih => exact .res ih hp hn ⟨v,pp,nn,rfl⟩

theorem expose {p n : Cl} {z v : Pin} {b : Bool} {s : List Cl} (hp : p∈s) (hn : n∈s)
    (other : ({(z,!b)} : Cl) ∈s) (eq : FinalFee.join p n v = {(z,b)}) : shape s z v b := by
  refine ⟨⟨_,other,Finset.Subset.refl _⟩,⟨p,hp,?_⟩,⟨n,hn,?_⟩⟩
  · intro l hl
    by_cases e : l=(v,true)
    · simp [e]
    · exact Finset.mem_insert_of_mem (eq ▸ (Finset.mem_union_left (n.erase (v,false)) (Finset.mem_erase.mpr ⟨e,hl⟩)))
  · intro l hl
    by_cases e : l=(v,false)
    · simp [e]
    · exact Finset.mem_insert_of_mem (eq ▸ (Finset.mem_union_right (p.erase (v,true)) (Finset.mem_erase.mpr ⟨e,hl⟩)))

theorem units {t : List Op} (run : Run t) (z : Pin) (pos : ({(z,true)} : Cl) ∈ t.map output)
    (neg : ({(z,false)} : Cl) ∈ t.map output) :
    ∃ s, IsDerivation (PHP 5 4) s ∧ s.length+1≤t.length ∧ ∃ v b, shape s z v b := by
  induction run with
  | nil => simp at pos
  | @ax t r c raw ih =>
    have hp : ({(z,true)} : Cl) ∈ t.map output := (List.mem_cons.mp pos).resolve_left (fun e => noRaw z true (e.symm ▸ raw))
    have hn : ({(z,false)} : Cl) ∈ t.map output := (List.mem_cons.mp neg).resolve_left (fun e => noRaw z false (e.symm ▸ raw))
    obtain ⟨s,hs,ls,rest⟩ := ih hp hn
    exact ⟨s,hs,by simp only [List.length_cons]; omega,rest⟩
  | @step t r p n v hp hn _ _ ih =>
    rcases List.mem_cons.mp pos with ep|mp
    · have diff : ({(z,false)} : Cl) ≠ {(z,true)} := by simp
      have old := (List.mem_cons.mp neg).resolve_left (fun e => diff (e.trans ep.symm))
      exact ⟨t.map output,actual r,by simp,v,true,expose hp hn old ep.symm⟩
    · rcases List.mem_cons.mp neg with en|mn
      · exact ⟨t.map output,actual r,by simp,v,false,expose hp hn mp en.symm⟩
      · obtain ⟨s,hs,ls,rest⟩ := ih mp mn
        exact ⟨s,hs,by simp only [List.length_cons]; omega,rest⟩

theorem atLast {t : List Op} (run : Run t) (z : Pin)
    (hit : Op.step {(z,true)} {(z,false)} z ∈ t) :
    ∃ s, IsDerivation (PHP 5 4) s ∧ s.length+2≤t.length ∧ ∃ v b, shape s z v b := by
  induction run with
  | nil => simp at hit
  | @ax t r c raw ih =>
    obtain ⟨s,hs,ls,rest⟩ := ih (by simpa using hit)
    exact ⟨s,hs,by simp only [List.length_cons]; omega,rest⟩
  | @step t r p n w hp hn pp nn ih =>
    rcases List.mem_cons.mp hit with e|old
    · cases e
      obtain ⟨s,hs,ls,rest⟩ := units r z hp hn
      exact ⟨s,hs,by simp only [List.length_cons]; omega,rest⟩
    · obtain ⟨s,hs,ls,rest⟩ := ih old
      exact ⟨s,hs,by simp only [List.length_cons]; omega,rest⟩

theorem complete {s : List Cl} (h : IsDerivation (PHP 5 4) s) {z v b} (sh : shape s z v b) :
    ∃ p, IsRefutation (PHP 5 4) p ∧ p.length ≤ s.length+2 := by
  obtain ⟨oppo,plus,minus⟩ := sh
  obtain ⟨t,ht,mem,sz,unit⟩ := ShortSquare.one h plus minus v (z:=({(z,b)} : Cl))
    (by intro l hl; simp_all) (by intro l hl; simp_all)
  have op := ShortSquare.carry mem oppo
  have last : ∃ p, IsDerivation (PHP 5 4) p ∧ ShortSquare.extendsTape t p ∧ p.length ≤ t.length+1 ∧ hasSub p (∅ : Cl) := by
    cases b with
    | true => exact ShortSquare.one ht unit op z (by simp) (by simp)
    | false => exact ShortSquare.one ht op unit z (by simp) (by simp)
  obtain ⟨p,hp,_,bound,d,hd,sub⟩ := last
  have de := Finset.Subset.antisymm sub (Finset.empty_subset d)
  exact ⟨p,⟨hp,de ▸ hd⟩,by omega⟩

theorem exact127 : (∃ p, IsRefutation (PHP 5 4) p ∧ p.length ≤ 129) ↔
    ∃ s, IsDerivation (PHP 5 4) s ∧ s.length ≤ 127 ∧ ∃ z v b, shape s z v b := by
  constructor
  · rintro ⟨p,⟨hp,empty⟩,len⟩
    obtain ⟨t,run,eq⟩ := FinalFee.record hp
    obtain ⟨z,hit⟩ := FinalFee.emptyStep run (by rw [eq]; exact empty)
    obtain ⟨s,hs,ls,v,b,sh⟩ := atLast run z hit
    have ll : t.length = p.length := by simpa using congrArg List.length eq
    exact ⟨s,hs,by omega,z,v,b,sh⟩
  · rintro ⟨s,h,ln,z,v,b,sh⟩
    obtain ⟨p,hp,hb⟩ := complete h sh
    exact ⟨p,hp,by omega⟩
end Triangle165
