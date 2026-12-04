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
  rcases z with ⟨i,j⟩;fin_cases i <;> decide
theorem asRaw {c : C} (h : deleted c) : c∈PHP 5 4 := by
  rcases h with q|q
  · exact q.1
  · obtain ⟨z,_,e⟩ := Finset.any_eq_true.mp q
    exact (beq_iff_eq.mp e) ▸ crossRaw z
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
  have first : 32 ≤ L.toFinset.card := by simpa using hc
  exact first.trans (List.toFinset_card_le (l:=L))

end PEqualNP.Outside.L_pcx_169_aux.Marker
