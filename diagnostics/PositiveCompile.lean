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
def row (r : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((r,h),true))
def collision (p q : Fin 5) (h : Fin 4) : C := {((p,h),false),((q,h),false)}
def other (z : V) (i : Fin 4) : Fin 5 := ⟨(z.1.val+i.val+1)%5,Nat.mod_lt _ (by decide)⟩
def key (z : V) (i : Fin 4) : C := collision z.1 (other z i) z.2
def posboard (z : V) (v : V) :=
  v==z || ((List.finRange 4).any fun i => v.1==other z i && v.2.val==(z.2.val+i.val)%4)
def bad (f : V→Bool) (c : C) := decide (∀ l∈c, f l.1≠l.2)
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
      · exact ⟨c,List.mem_cons_self,Finset.subset_insert _ _⟩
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
    have m := Finset.Nonempty.of_ne_empty no
    obtain ⟨v,hv⟩ := m
    have eq := Finset.mem_singleton.mp (sub hv)
    exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ hv))
  exact ⟨s,der,a ▸ md,len⟩
end FinalFee
