import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.Stable

abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)

def Proper (c : C) : Prop := ∀ l∈c, negLit l∉c
def Dead (s : Val) (c : C) : Prop := ∀ l∈c, Holds s (negLit l)

theorem negneg (l : L) : negLit (negLit l)=l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem capture {G : Set C} {c : C} (ok : Proper c) (bad : ¬ IsRUP G c) :
    ∃ s : Val, (∀ d∈G, Safe s d) ∧ Dead s c := by
  classical
  let A := negLit '' (↑c : Set L)
  let F := UPForces G A
  have fromAssum {l : L} (hl : F l) (hn : F (negLit l)) : l∈A := by
    cases hl with
    | hyp a => exact a
    | @unit d p hd hp other =>
      exfalso
      apply bad
      refine ⟨d,hd,?_⟩
      intro u hu
      by_cases e : u=l
      · subst u
        exact hn
      · exact other u hu e
  have noPair {l : L} (hl : F l) (hn : F (negLit l)) : False := by
    obtain ⟨a,ha,ra⟩ := fromAssum hl hn
    obtain ⟨b,hb,rb⟩ := fromAssum hn (by simpa only [negneg] using hl)
    have eq : b=l := by simpa only [negneg] using congrArg negLit rb
    exact ok a ha ((ra.trans eq.symm).symm ▸ hb)
  let s : Val := fun i => if F (i,true) then some true else if F (i,false) then some false else none
  have same (l : L) : Holds s l ↔ F l := by
    rcases l with ⟨v,b⟩
    have imp : F (v,true) → ¬ F (v,false) := fun x y => noPair x y
    cases b <;> by_cases ht : F (v,true) <;> by_cases hf : F (v,false) <;>
      simp_all [Holds,s]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have live : ¬Dead s d := fun dead => bad ⟨d,hd,fun l hl => (same _).1 (dead l hl)⟩
    by_contra ns
    obtain ⟨l,hl,unknown,rest⟩ := single_of_not_safe ns live
    have h : Holds s l := (same l).2 (.unit hd hl (fun k hk ne => (same _).1 (rest k hk ne)))
    simp [Holds,unknown] at h
  · intro l hl
    exact (same _).2 (.hyp ⟨l,hl,rfl⟩)

def Ordered (s : Val) : List C → Prop
  | [] => True
  | c::cs => Ordered s cs ∧ ((∀ d∈cs, Safe s d) → ¬Dead s c)

theorem simulate {G : Set C} {cs} (h : IsRUPRun G cs) (s : Val)
    (base : ∀ c∈G, Safe s c) : Ordered s cs := by
  induction h with
  | nil => trivial
  | learn _ learn ih =>
    refine ⟨ih,fun old => rup_not_dead ?_ learn⟩
    rintro d (hd|hd)
    · exact base d hd
    · exact old d hd

theorem reconstruct (G : Set C) (cs : List C) (proper : ∀ c∈cs, Proper c)
    (test : ∀ s : Val,(∀ d∈G, Safe s d) → Ordered s cs) : IsRUPRun G cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine .learn (ih (fun d hd => proper d (List.mem_cons_of_mem _ hd))
      (fun s base => (test s base).1)) ?_
    by_contra bad
    obtain ⟨s,all,dead⟩ := capture (proper c List.mem_cons_self) bad
    exact (test s (fun d hd => all d (Or.inl hd))).2 (fun d hd => all d (Or.inr hd)) dead

theorem taut_safe (s : Val) (c : C) (nt : ¬ Proper c) : Safe s c := by
  classical
  unfold Proper at nt
  push Not at nt
  obtain ⟨l,hl,hn⟩ := nt
  cases val : s l.1 with
  | none =>
    refine Or.inr ⟨l,hl,negLit l,hn,?_,val,val⟩
    intro e
    have off := congrArg Prod.snd e
    cases b : l.2 <;> simp [negLit,b] at off
  | some b =>
    by_cases yes : b=l.2
    · exact Or.inl ⟨l,hl,by simp [Holds,val,yes]⟩
    · refine Or.inl ⟨negLit l,hn,?_⟩
      cases b <;> cases h : l.2 <;> simp_all [Holds,negLit]

noncomputable section
open Classical
def scrub : List C → List C
  | [] => []
  | c::cs => if Proper c then c::scrub cs else scrub cs

theorem scrubbed (cs : List C) :
    (∀ c, c∈scrub cs ↔ c∈cs ∧ Proper c) ∧ (scrub cs).length≤cs.length := by
  induction cs with
  | nil => simp [scrub]
  | cons c cs ih =>
    by_cases q : Proper c
    · constructor
      · intro d
        simp only [scrub,if_pos q,List.mem_cons,ih.1]
        aesop
      · simpa [scrub,q] using ih.2
    · constructor
      · intro d
        simp only [scrub,if_neg q,ih.1,List.mem_cons]
        aesop
      · simp only [scrub,if_neg q,List.length_cons]
        exact ih.2.trans (Nat.le_succ _)

theorem removeTaut (s : Val) (cs : List C) (h : Ordered s cs) : Ordered s (scrub cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    by_cases q : Proper c
    · simp only [scrub,if_pos q,Ordered]
      refine ⟨ih h.1,fun good => h.2 ?_⟩
      intro d hd
      by_cases p : Proper d
      · exact good d (((scrubbed cs).1 d).2 ⟨hd,p⟩)
      · exact taut_safe s d p
    · simpa only [scrub,if_neg q] using ih h.1

end
end PEqualNP.Outside.L_meta_9246.Stable
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.PrimeColumn

variable {V : Type} [DecidableEq V]
abbrev assumptions (c : Clause V) := negLit '' (↑c : Set (Literal V))
def clashes (G : Set (Clause V)) (B : Set (Literal V)) :=
  ∃ d∈G, ∀ l∈d, UPForces G B (negLit l)

theorem simulate {G H : Set (Clause V)} {A B : Set (Literal V)}
    (shrinks : ∀ d∈G, ∃ e∈H, e⊆d)
    (hypotheses : ∀ l∈A, UPForces H B l)
    (clean : ¬clashes H B) {l} (old : UPForces G A l) : UPForces H B l := by
  induction old with
  | hyp m => exact hypotheses _ m
  | @unit d k md hk other ih =>
    obtain ⟨e,he,sub⟩ := shrinks d md
    by_cases member : k∈e
    · exact .unit he member (fun z hz ne => ih z (sub hz) ne)
    · exact False.elim (clean ⟨e,he,fun z hz => ih z (sub hz) (fun eq => member (eq ▸ hz))⟩)

theorem shortenClause {G H : Set (Clause V)} {c e : Clause V}
    (shrinks : ∀ d∈G, ∃ f∈H, f⊆d)
    (reconstruct : ∀ l∈c, UPForces H (assumptions e) (negLit l))
    (old : IsRUP G c) : IsRUP H e := by
  change clashes H (assumptions e)
  by_contra clean
  obtain ⟨d,hd,dead⟩ := old
  obtain ⟨f,hf,sub⟩ := shrinks d hd
  apply clean
  refine ⟨f,hf,fun l hl => simulate shrinks ?_ clean (dead l (sub hl))⟩
  rintro _ ⟨z,hz,rfl⟩
  exact reconstruct z hz

theorem transform {G : Set (Clause V)} (f : Clause V → Clause V)
    (sub : ∀ c, f c⊆c)
    (reconstruct : ∀ H : Set (Clause V), G⊆H → ∀ c, ∀ l∈c,
      UPForces H (assumptions (f c)) (negLit l))
    {cs} (run : IsRUPRun G cs) : IsRUPRun G (cs.map f) := by
  induction run with
  | nil => exact IsRUPRun.nil
  | @learn cs c prev step ih =>
    apply IsRUPRun.learn ih (shortenClause ?_ (reconstruct _ (fun _ hg => Or.inl hg) c) step)
    rintro d (base|learned)
    · exact ⟨d,Or.inl base,fun _ m => m⟩
    · exact ⟨f d,Or.inr (List.mem_map.mpr ⟨d,learned,rfl⟩),sub d⟩

end PEqualNP.Outside.L_meta_9246.PrimeColumn
namespace PEqualNP.Outside.L_meta_9246.PrimeColumn
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]
abbrev pool (G : Set (Clause V)) (cs : List (Clause V)) := G ∪ {d | d∈cs}
abbrev prime (G : Set (Clause V)) (c : Clause V) := ∀ d, d⊂c → ¬ IsRUP G d

theorem minSub (G : Set (Clause V)) (c : Clause V) (valid : IsRUP G c) :
    ∃ b, b⊆c ∧ IsRUP G b ∧ prime G b := by
  classical
  let P (n : Nat) : Prop := ∃ b : Clause V, b⊆c ∧ IsRUP G b ∧ b.card=n
  have nonempty : ∃ n, P n := ⟨c.card,c,Finset.Subset.rfl,valid,rfl⟩
  obtain ⟨b,sub,good,num⟩ := Nat.find_spec nonempty
  refine ⟨b,sub,good,?_⟩
  intro d proper small
  have atLeast : Nat.find nonempty ≤ d.card :=
    Nat.find_min' nonempty ⟨d,Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp proper).1 sub,small,rfl⟩
  have lt := Finset.card_lt_card proper
  omega

inductive PrimeRun (G : Set (Clause V)) : List (Clause V) → Prop
  | nil : PrimeRun G []
  | learn {cs c} (prior : PrimeRun G cs) (step : IsRUP (pool G cs) c)
      (tight : prime (pool G cs) c) (fresh : ∀ b ∈ pool G cs, ¬ b⊆c) : PrimeRun G (c::cs)

theorem PrimeRun.run {G : Set (Clause V)} {cs} (pr : PrimeRun G cs) : IsRUPRun G cs := by
  induction pr with
  | nil => exact .nil
  | learn _ s _ _ ih => exact .learn ih s

end PEqualNP.Outside.L_meta_9246.PrimeColumn
namespace PEqualNP.Outside.L_meta_9248.Trim
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev C := Clause (Fin 5 × Fin 4)
theorem properSub {a b : C} (ha : Stable.Proper a) (sub : b⊆a) : Stable.Proper b := by
  intro l m n
  exact ha l (sub m) (sub n)

theorem restoreProper {cs : List C} (old : IsRUPRun (PHP 5 4) cs)
    (clean : ∀ c∈cs,Stable.Proper c) :
    ∃ ds, PrimeRun (PHP 5 4) ds ∧ ds.length ≤ cs.length ∧ (∀ c∈ds,Stable.Proper c) ∧
      ∀ d ∈ pool (PHP 5 4) cs, ∃ b ∈ pool (PHP 5 4) ds, b⊆d := by
  classical
  induction old with
  | nil => exact ⟨[],.nil,by simp,by simp,fun d m => ⟨d,m,Finset.Subset.rfl⟩⟩
  | @learn cs c prev step ih =>
    obtain ⟨ds,pr,len,proper,shrink⟩ := ih (fun q mq => clean q (List.mem_cons_of_mem _ mq))
    by_cases seen : ∃ b∈pool (PHP 5 4) ds, b⊆c
    · refine ⟨ds,pr,by simp; omega,proper,?_⟩
      rintro d (hg|hl)
      · exact shrink d (Or.inl hg)
      · rcases List.mem_cons.mp hl with rfl|hm
        · exact seen
        · exact shrink d (Or.inr hm)
    · have feasible : IsRUP (pool (PHP 5 4) ds) c :=
        shortenClause shrink (fun l m => UPForces.hyp ⟨l,m,rfl⟩) step
      obtain ⟨b,bc,valid,tight⟩ := minSub _ c feasible
      have fresh : ∀ q∈pool (PHP 5 4) ds, ¬q⊆b := by
        intro q hq qs
        exact seen ⟨q,hq,Finset.Subset.trans qs bc⟩
      refine ⟨b::ds,.learn pr valid tight fresh,by simpa using len,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact properSub (clean _ List.mem_cons_self) bc
        · exact proper _ hw
      · rintro d (hg|hl)
        · exact ⟨d,Or.inl hg,Finset.Subset.rfl⟩
        · rcases List.mem_cons.mp hl with rfl|hm
          · exact ⟨b,Or.inr (by simp),bc⟩
          · obtain ⟨e,he,ed⟩ := shrink d (Or.inr hm)
            refine ⟨e,?_,ed⟩
            rcases he with h|h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

theorem baseNonempty : (∅ : C)∉PHP 5 4 := by
  rintro (⟨p,e⟩|⟨p,q,h,ne,e⟩)
  · have m : ((p,(0 : Fin 4)),true) ∈ (∅ : C) := e ▸ Finset.mem_image.mpr ⟨0,by simp,rfl⟩
    exact Finset.notMem_empty _ m
  · have m : ((p,h),false) ∈ (∅ : C) := by rw [e]; simp
    exact Finset.notMem_empty _ m

theorem oldest {G : Set C} {cs : List C} (r : PrimeRun G cs) (ne : cs≠[]) :
    ∃ rest c, cs=rest++[c] ∧ IsRUP G c ∧ prime G c ∧ ∀ b∈G,¬ b⊆c := by
  induction r with
  | nil => contradiction
  | @learn cs c prev step tight fresh ih =>
    by_cases n : cs=[]
    · subst cs
      have eq : pool G []=G := by ext d; simp [pool]
      rw [eq] at step tight fresh
      exact ⟨[],c,rfl,step,tight,fresh⟩
    · obtain ⟨s,w,e,r,p,f⟩ := ih n
      exact ⟨c::s,w,by simp [e],r,p,f⟩

theorem firstProperPrime {cs : List C} (old : IsRUPRun (PHP 5 4) cs) (empty : (∅ : C)∈cs) :
    ∃ rest c, IsRUPRun (PHP 5 4) (rest++[c]) ∧ (∅ : C)∈rest++[c] ∧
      (rest++[c]).length≤cs.length ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ b∈PHP 5 4,¬b⊆c := by
  classical
  let ss := Stable.scrub cs
  have good : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have live : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ good
    (fun s base => Stable.removeTaut s cs (Stable.simulate old s base))
  have emp : (∅ : C)∈ss := ((Stable.scrubbed cs).1 _).2 ⟨empty,by simp [Stable.Proper]⟩
  obtain ⟨ds,ready,len,pr,sub⟩ := restoreProper live good
  obtain ⟨b,db,bc⟩ := sub ∅ (Or.inr emp)
  have eb : b=∅ := Finset.Subset.antisymm bc (Finset.empty_subset _)
  subst b
  have em := db.resolve_left baseNonempty
  have non : ds≠[] := by rintro rfl; exact List.not_mem_nil em
  obtain ⟨rs,c,e,r,pm,f⟩ := oldest ready non
  have clean := pr c (by simp [e])
  rw [e] at em len
  exact ⟨rs,c,e ▸ ready.run,em,len.trans (Stable.scrubbed cs).2,clean,r,pm,f⟩

end PEqualNP.Outside.L_meta_9248.Trim

namespace PEqualNP.Outside.L_meta_9248.Trim
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246
open PEqualNP.Outside.L_meta_9246.PrimeColumn
def extendRup {G D : Set C} (inc : G⊆D) {a : C} (old : IsRUP G a) : IsRUP D a :=
  shortenClause (fun q mq => ⟨q,inc mq,Finset.Subset.rfl⟩) (fun l ml => .hyp ⟨l,ml,rfl⟩) old

theorem append_prior {G : Set C} {xs ys} (later : IsRUPRun G xs) (early : IsRUPRun G ys) :
    IsRUPRun G (xs++ys) := by
  induction later with
  | nil => exact early
  | @learn cs c prev step ih =>
    apply IsRUPRun.learn ih (extendRup _ step)
    rintro d (given|m)
    · exact Or.inl given
    · exact Or.inr (List.mem_append.mpr (Or.inl m))

def rawAt (S : Set C) : Prop := ∀ (cs : List C) (c : C),
  (∀ a∈cs,a∈S) → Stable.Proper c → IsRUP (pool (PHP 5 4) cs) c → IsRUP (PHP 5 4) c

theorem putLast (a : C) (xs : List C) : List.Perm (a::xs) (xs++[a]) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b ys ih =>
    have step : List.Perm (a::b::ys) (b::a::ys) := List.Perm.swap _ _ _
    exact step.trans (ih.cons b)

theorem move_front {S : Set C} (raw : rawAt S) {cs} (p : PrimeRun (PHP 5 4) cs)
    (clean : ∀ a∈cs,Stable.Proper a) :
    (∀ a∈cs,a∈S) ∨ ∃ rest c, c∉S ∧ IsRUPRun (PHP 5 4) (rest++[c]) ∧
       List.Perm cs (rest++[c]) ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧ prime (PHP 5 4) c ∧
       ∀ b∈PHP 5 4,¬b⊆c := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @learn qs a pp step minA fresh ih =>
    have cl : Stable.Proper a := clean a List.mem_cons_self
    rcases ih (fun q mq => clean q (List.mem_cons_of_mem _ mq)) with all|⟨rs,c,no,run,perm,pr,base,tight,fr⟩
    · by_cases trivial : a∈S
      · exact Or.inl (by intro w mw; rcases List.mem_cons.mp mw with rfl|hw; exact trivial; exact all _ hw)
      · have early := raw qs a all cl step
        have pure : IsRUPRun (PHP 5 4) [a] := .learn .nil (by simpa [pool] using early)
        have lower : prime (PHP 5 4) a := by
          intro d de le
          exact minA d de (extendRup (fun q h => Or.inl h) le)
        exact Or.inr ⟨qs,a,trivial,append_prior pp.run pure,
          putLast a qs,cl,early,lower,fun b hb => fresh b (Or.inl hb)⟩
    · refine Or.inr ⟨a::rs,c,no,.learn run (extendRup ?_ step),perm.cons a,pr,base,tight,fr⟩
      rintro d (hd|hd)
      · exact Or.inl hd
      · exact Or.inr (perm.mem_iff.mp hd)

theorem rotated {S : Set C} (raw : rawAt S) (ne : (∅ : C)∉S) {cs : List C}
    (old : IsRUPRun (PHP 5 4) cs) (empty : (∅ : C)∈cs) :
    ∃ rest c, c∉S ∧ IsRUPRun (PHP 5 4) (rest++[c]) ∧ (∅ : C)∈rest++[c] ∧
      (rest++[c]).length≤cs.length ∧ Stable.Proper c ∧ IsRUP (PHP 5 4) c ∧
      prime (PHP 5 4) c ∧ ∀ b∈PHP 5 4,¬b⊆c := by
  classical
  let ss := Stable.scrub cs
  have good : ∀ c∈ss,Stable.Proper c := fun c h => (((Stable.scrubbed cs).1 c).1 h).2
  have live : IsRUPRun (PHP 5 4) ss := Stable.reconstruct _ _ good
    (fun s base => Stable.removeTaut s cs (Stable.simulate old s base))
  have emp : (∅ : C)∈ss := ((Stable.scrubbed cs).1 _).2 ⟨empty,by simp [Stable.Proper]⟩
  obtain ⟨ds,ready,len,pr,sub⟩ := restoreProper live good
  obtain ⟨b,db,bc⟩ := sub ∅ (Or.inr emp)
  have eb : b=∅ := Finset.Subset.antisymm bc (Finset.empty_subset _)
  subst b
  have em := db.resolve_left baseNonempty
  rcases move_front raw ready pr with all|⟨rs,c,no,run,perm,cl,rup,t,fr⟩
  · exact (ne (all _ em)).elim
  · exact ⟨rs,c,no,run,perm.mem_iff.mp em,perm.length_eq ▸ len.trans (Stable.scrubbed cs).2,cl,rup,t,fr⟩
end PEqualNP.Outside.L_meta_9248.Trim
