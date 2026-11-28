import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9471.Restriction
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := Clause V
abbrev Val (V : Type) := V → Option Bool
def satisfied (s : Val V) (d : C V) := ∃ l ∈ d, s l.1 = some l.2
def residue (s : Val V) (d : C V) := d.filter fun l => s l.1 = none
def kept (s : Val V) (d : C V) : Option (C V) := restrictClause s d
theorem yes_keep {s : Val V} {d : C V} (h : ¬satisfied s d) :
    kept s d = some (residue s d) := by
  unfold satisfied at h
  simp [kept,restrictClause,residue,h]
theorem no_keep {s : Val V} {d : C V} (h : satisfied s d) : kept s d=none := by
  unfold satisfied at h
  simp [kept,restrictClause,h]
def faithful (s : Val V) (G H : Set (C V)) := ∀ d ∈ G, ¬satisfied s d → residue s d ∈ H
def consistent (s : Val V) (H : Set (C V)) (B : Set (Literal V)) (l : Literal V) :=
  (∀ b, s l.1=some b → l.2=b) ∧ (s l.1=none → UPForces H B l)

theorem transfer_forces {s : Val V} {G H : Set (C V)} {A B : Set (Literal V)}
    (pass : faithful s G H) (prem : ∀ l∈A, consistent s H B l)
    (noConflict : ¬ ∃ d ∈ H, ∀ l∈d, UPForces H B (negLit l))
    {l : Literal V} (der : UPForces G A l) : consistent s H B l := by
  induction der with
  | hyp h => exact prem _ h
  | @unit d l hd hl other ih =>
    by_cases alive : satisfied s d
    · obtain ⟨a,ha,holds⟩ := alive
      by_cases eq : a=l
      · subst a
        constructor
        · intro b e
          exact Option.some.inj (holds.symm.trans e)
        · intro e
          rw [holds] at e
          contradiction
      · have bad := (ih a ha eq).1 a.2 holds
        change (!a.2)=a.2 at bad
        cases a.2 <;> simp_all
    · have mem := pass d hd alive
      constructor
      · intro b eh
        by_contra diff
        apply noConflict
        refine ⟨residue s d,mem,?_⟩
        intro a ha
        obtain ⟨hm,unk⟩ := Finset.mem_filter.mp ha
        have ne : a≠l := by intro e; subst a; rw [eh] at unk; contradiction
        exact (ih a hm ne).2 unk
      · intro un
        apply UPForces.unit mem (Finset.mem_filter.mpr ⟨hl,un⟩)
        intro a ha ne
        obtain ⟨hm,unk⟩ := Finset.mem_filter.mp ha
        exact (ih a hm ne).2 unk

theorem transfer_clause {s : Val V} {G H : Set (C V)} {c : C V}
    (pass : faithful s G H) (openC : ¬satisfied s c) (r : IsRUP G c) :
    IsRUP H (residue s c) := by
  classical
  by_contra no
  let A := negLit '' (↑c : Set (Literal V))
  let B := negLit '' (↑(residue s c) : Set (Literal V))
  have pr : ∀ l∈A, consistent s H B l := by
    rintro _ ⟨a,ha,rfl⟩
    constructor
    · intro b e
      change (!a.2)=b
      have neq : a.2≠b := by intro q; exact openC ⟨a,ha,q.symm ▸ e⟩
      exact (by decide : ∀ x y : Bool, x≠y → (!x)=y) a.2 b neq
    · intro un
      apply UPForces.hyp
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,un⟩,rfl⟩
  obtain ⟨d,hd,die⟩ := r
  have force (a) (ha : a∈d) := transfer_forces pass pr no (die a ha)
  by_cases sat : satisfied s d
  · obtain ⟨a,ha,yes⟩ := sat
    have bad := (force a ha).1 a.2 yes
    change (!a.2)=a.2 at bad
    cases a.2 <;> simp_all
  · apply no
    refine ⟨residue s d,pass d hd sat,?_⟩
    intro a ha
    obtain ⟨hm,un⟩ := Finset.mem_filter.mp ha
    exact (force a hm).2 un

theorem transfer_run {s : Val V} {G H : Set (C V)} (pass : faithful s G H)
    {rs : List (C V)} (run : IsRUPRun G rs) : IsRUPRun H (rs.filterMap (kept s)) := by
  classical
  induction run with
  | nil => exact IsRUPRun.nil
  | @learn rs c earlier curr ih =>
    by_cases sat : satisfied s c
    · simpa [List.filterMap_cons,no_keep sat] using ih
    · rw [List.filterMap_cons,yes_keep sat]
      apply IsRUPRun.learn ih
      apply transfer_clause _ sat curr
      intro d hd free
      rcases hd with raw|old
      · exact Or.inl (pass d raw free)
      · apply Or.inr
        exact List.mem_filterMap.mpr ⟨d,old,yes_keep free⟩

theorem transfer_empty (s : Val V) {rs : List (C V)} (m : (∅ : C V) ∈ rs) :
    (∅ : C V) ∈ rs.filterMap (kept s) := by
  apply List.mem_filterMap.mpr
  exact ⟨∅,m,by simp [kept,restrictClause]⟩

end PEqualNP.Outside.L_meta_9471.Restriction
namespace PEqualNP.Outside.L_meta_9471.Restriction
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V W : Type} [DecidableEq V] [DecidableEq W]
def pushLit (f : V → W) (l : Literal V) : Literal W := (f l.1,l.2)
def push (f : V → W) (c : C V) := c.image (pushLit f)
theorem push_forces {G : Set (C V)} {H : Set (C W)} {A B} (f : V → W)
    (pass : ∀c∈G, push f c∈H) (hyp : ∀ l∈A, pushLit f l∈B) {l}
    (h : UPForces G A l) : UPForces H B (pushLit f l) := by
  induction h with
  | hyp h => exact UPForces.hyp (hyp _ h)
  | @unit d l hd hl oth ih =>
    apply UPForces.unit (pass d hd) (Finset.mem_image_of_mem (pushLit f) hl)
    rintro _ hm ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact ih a ha (fun eq => ne (congrArg (pushLit f) eq))
theorem push_clause {G : Set (C V)} {H : Set (C W)} (f : V → W)
    (pass : ∀c∈G, push f c∈H) {c} (h : IsRUP G c) : IsRUP H (push f c) := by
  obtain ⟨d,hd,die⟩ := h
  refine ⟨push f d,pass d hd,?_⟩
  intro a ha
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
  apply push_forces f pass _ (die l hl)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨pushLit f v,Finset.mem_image_of_mem (pushLit f) hv,rfl⟩
theorem push_run {G : Set (C V)} {H : Set (C W)} (f : V → W)
    (pass : ∀c∈G, push f c∈H) {rs} (run : IsRUPRun G rs) :
    IsRUPRun H (rs.map (push f)) := by
  induction run with
  | nil => exact IsRUPRun.nil
  | @learn rs c good step ih =>
    apply IsRUPRun.learn ih (push_clause f _ step)
    intro d hd
    rcases hd with a|b
    · exact Or.inl (pass d a)
    · exact Or.inr (List.mem_map.mpr ⟨d,b,rfl⟩)

abbrev Cell := Fin 6 × Fin 5
abbrev SmallCell := Fin 5 × Fin 4
def pin (p : Fin 6) (h : Fin 5) (v : Cell) : Option Bool :=
  if v.1=p ∨ v.2=h then some (decide (v.1=p ∧ v.2=h)) else none
def compress {n : Nat} (p x : Fin (n+2)) : Fin (n+1) :=
  ⟨(if x<p then x.val else x.val-1) % (n+1),Nat.mod_lt _ (by omega)⟩
def label (p : Fin 6) (h : Fin 5) (v : Cell) : SmallCell := (compress p v.1,compress h v.2)
def smallRow (p : Fin 5) : C SmallCell := Finset.univ.image (fun j : Fin 4 => ((p,j),true))
def row (p : Fin 6) : C Cell := Finset.univ.image (fun j : Fin 5 => ((p,j),true))
def collide {m n : Nat} (p q : Fin m) (j : Fin n) : C (Fin m × Fin n) :=
  {((p,j),false),((q,j),false)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem row_table : ∀p h i, ¬satisfied (pin p h) (row i) →
    push (label p h) (residue (pin p h) (row i))=smallRow (compress p i) := by
  unfold satisfied
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem pair_table : ∀p h i j a, i≠j → ¬satisfied (pin p h) (collide i j a) →
    compress p i ≠ compress p j ∧
    push (label p h) (residue (pin p h) (collide i j a))=
      collide (compress p i) (compress p j) (compress h a) := by
  unfold satisfied
  decide +kernel

def projected (p : Fin 6) (h : Fin 5) (rs : List (C Cell)) :=
  (rs.filterMap (kept (pin p h))).map (push (label p h))
theorem raw_tiny (p : Fin 6) (h : Fin 5) (c : C Cell) (hc : c∈PHP 6 5)
    (alive : ¬satisfied (pin p h) c) : push (label p h) (residue (pin p h) c)∈PHP 5 4 := by
  rcases hc with ⟨i,rfl⟩|⟨i,j,a,ij,rfl⟩
  · exact Or.inl ⟨compress p i,row_table p h i alive⟩
  · obtain ⟨ne,eq⟩ := pair_table p h i j a ij alive
    exact Or.inr ⟨compress p i,compress p j,compress h a,ne,eq⟩
theorem project_php (p : Fin 6) (h : Fin 5) {rs : List (C Cell)}
    (run : IsRUPRun (PHP 6 5) rs) : IsRUPRun (PHP 5 4) (projected p h rs) := by
  let H : Set (C Cell) := {d | ∃ c∈PHP 6 5, ¬satisfied (pin p h) c ∧ residue (pin p h) c=d}
  have bridge : faithful (pin p h) (PHP 6 5) H := fun d hd openD => ⟨d,hd,openD,rfl⟩
  apply push_run (label p h) _ (transfer_run bridge run)
  rintro _ ⟨c,hc,hs,rfl⟩
  exact raw_tiny p h c hc hs

end PEqualNP.Outside.L_meta_9471.Restriction

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.BoundedFamilies

abbrev V := Fin 6 × Fin 5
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
def BaseSafe (s : Val) := ∀ c ∈ PHP 6 5, Safe s c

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


/-- A purely positive first RUP clause avoiding one column nearly fills a row. -/
theorem firstShape (c : C) (learn : IsRUP (PHP 6 5) c) (h : Fin 5) :
    (∃ z : V, (z,false) ∈ c) ∨
    (∃ i : Fin 6, ((i,h),true) ∈ c) ∨
    ∃ i : Fin 6, ∀ j : Fin 5, j ≠ h → ((i,j),true) ∈ c := by
  classical
  by_contra wrong
  push_neg at wrong
  obtain ⟨negative,column,spare⟩ := wrong
  let s : Val := fun z => if (z,true) ∈ c then some false else none
  have dead : ∀l ∈ c,Holds s (negLit l) := by
    rintro ⟨z,b⟩ mem
    cases b with
    | false => exact (negative z mem).elim
    | true => simp [Holds,negLit,s,mem]
  apply (rup_not_dead (s:=s) (G:=PHP 6 5) ?_ learn) dead
  rintro d (⟨i,rfl⟩|⟨a,b,j,ab,rfl⟩)
  · obtain ⟨j,ne,miss⟩ := spare i
    right
    exact ⟨((i,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,
      ((i,j),true),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      fun e => ne (congrArg (fun x : L => x.1.2) e).symm,
      by simp [s,column i],by simp [s,miss]⟩
  · by_cases x : ((a,j),true) ∈ c
    · exact Or.inl ⟨((a,j),false),by simp,by simp [Holds,s,x]⟩
    by_cases y : ((b,j),true) ∈ c
    · exact Or.inl ⟨((b,j),false),by simp,by simp [Holds,s,y]⟩
    exact Or.inr ⟨((a,j),false),by simp,((b,j),false),by simp,
      fun e => ab (congrArg (fun x : L => x.1.1) e),
      by simp [s,x],by simp [s,y]⟩
end PEqualNP.Outside.L_meta_9471.BoundedFamilies

namespace PEqualNP.Outside.L_meta_9471.Restriction
open PEqualNP.ProofComplexity PEqualNP.Search
def Fixed (p : Fin 6) (h : Fin 5) (v : Cell) := ∃ b : Bool, pin p h v = some b
def Absorbed (p : Fin 6) (h : Fin 5) (c : C Cell) :=
    satisfied (pin p h) c ∨ ∃ d ∈ PHP 5 4, d ⊆ push (label p h) (residue (pin p h) c)

theorem negAnchor (v t : Cell) :
    ∃ p h, Fixed p h v ∧ pin p h t = some false := by
  revert v t
  unfold Fixed
  decide +kernel

theorem almostRow {c : C Cell} {p i : Fin 6} {h : Fin 5} (ne : i ≠ p)
    (whole : ∀ j : Fin 5, j ≠ h → ((i,j),true)∈c) :
    Absorbed p h c := by
  classical
  right
  have alive : ¬satisfied (pin p h) (row i) := by
    rintro ⟨l,mem,sat⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    by_cases hj : j=h <;> simp_all [pin]
  refine ⟨smallRow (compress p i),Or.inl ⟨_,rfl⟩,?_⟩
  rw [←row_table p h i alive]
  apply Finset.image_mono
  intro l hl
  obtain ⟨mem,un⟩ := Finset.mem_filter.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  refine Finset.mem_filter.mpr ⟨whole j ?_,un⟩
  intro eq
  subst j
  simp [pin] at un

theorem firstMove (c : C Cell) (hc : IsRUP (PHP 6 5) c) (v : Cell) :
    ∃ p h, Fixed p h v ∧ Absorbed p h c := by
  obtain ⟨r,h⟩ := v
  rcases BoundedFamilies.firstShape c hc h with ⟨t,ht⟩|⟨i,hi⟩|⟨i,all⟩
  · obtain ⟨p,j,fixed,e⟩ := negAnchor (r,h) t
    exact ⟨p,j,fixed,Or.inl ⟨(t,false),ht,e⟩⟩
  · exact ⟨i,h,⟨decide (r=i),by simp [pin]⟩,Or.inl ⟨((i,h),true),hi,by simp [pin]⟩⟩
  · by_cases e : i=r
    · subst i
      have other : ∀ q : Fin 5, ∃ j : Fin 5, j ≠ q := by decide
      obtain ⟨j,hj⟩ := other h
      exact ⟨r,j,⟨decide (h=j),by simp [pin]⟩,
        Or.inl ⟨((r,j),true),all j hj,by simp [pin]⟩⟩
    · exact ⟨r,h,⟨true,by simp [pin]⟩,almostRow e all⟩
end PEqualNP.Outside.L_meta_9471.Restriction

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.Subsumed
variable {V : Type}

abbrev C (V : Type) := Clause V
def Extends (H G : Set (C V)) : Prop := ∀ c ∈ G, ∃ d ∈ H, d ⊆ c
def Conflict (H : Set (C V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ H, ∀ l ∈ d, UPForces H A (negLit l)

theorem forces_of_cover {H G : Set (C V)} {A : Set (Literal V)} {u : Literal V}
    (cov : Extends H G) (clean : ¬ Conflict H A) (p : UPForces G A u) :
    UPForces H A u := by
  induction p with
  | hyp ha => exact .hyp ha
  | @unit c v hc hv others ih =>
    obtain ⟨d,hd,sub⟩ := cov c hc
    by_cases keep : v∈d
    · exact .unit hd keep (fun l hl ne => ih l (sub hl) ne)
    · exact (clean ⟨d,hd,fun l hl => ih l (sub hl) (fun eq => keep (eq ▸ hl))⟩).elim

theorem rup_of_cover {H G : Set (C V)} {c : C V}
    (cov : Extends H G) (r : IsRUP G c) : IsRUP H c := by
  classical
  by_contra bad
  obtain ⟨d,hd,v⟩ := r
  obtain ⟨e,he,sub⟩ := cov d hd
  exact bad ⟨e,he,fun l hl => forces_of_cover cov bad (v l (sub hl))⟩

def bank (F : Set (C V)) (xs : List (C V)) : Set (C V) := F ∪ {c | c∈xs}
def skip (F : Set (C V)) (xs : List (C V)) (c : C V) : Prop :=
  c ≠ ∅ ∧ ∃ d ∈ bank F xs, d ⊆ c

noncomputable def thin (F : Set (C V)) : List (C V) → List (C V) := by
  classical
  exact fun xs => xs.rec [] fun c tail previous => if skip F tail c then previous else c::previous

@[simp] theorem thin_nil (F : Set (C V)) : thin F []=[] := rfl
open Classical in
theorem thin_cons (F : Set (C V)) (c : C V) (xs : List (C V)) :
    thin F (c::xs) = if _ : skip F xs c then thin F xs else c::thin F xs := by
  classical
  by_cases h : skip F xs c <;> simp [thin,h]

theorem extThin (F : Set (C V)) (xs : List (C V)) : Extends (bank F (thin F xs)) (bank F xs) := by
  classical
  induction xs with
  | nil => exact fun c hc => ⟨c,hc,(fun _ h => h)⟩
  | cons c xs ih =>
    rw [thin_cons]
    by_cases z : skip F xs c
    · rw [dif_pos z]
      intro p hp
      rcases hp with hp|hp
      · exact ih p (Or.inl hp)
      · rcases List.mem_cons.mp hp with rfl|inOld
        · obtain ⟨_,d,hd,dc⟩ := z
          obtain ⟨e,he,ed⟩ := ih d hd
          exact ⟨e,he,fun l hl => dc (ed hl)⟩
        · exact ih p (Or.inr inOld)
    · rw [dif_neg z]
      intro p hp
      have lift {d : C V} : d∈bank F (thin F xs) → d∈bank F (c::thin F xs) := by
        rintro (hf|hl)
        · exact Or.inl hf
        · exact Or.inr (List.mem_cons_of_mem _ hl)
      rcases hp with hf|hl
      · exact ⟨p,Or.inl hf,(fun _ h => h)⟩
      · rcases List.mem_cons.mp hl with rfl|old
        · exact ⟨_,Or.inr List.mem_cons_self,(fun _ h => h)⟩
        · obtain ⟨d,hd,sub⟩ := ih p (Or.inr old)
          exact ⟨d,lift hd,sub⟩

theorem runThin (F : Set (C V)) {xs : List (C V)} (r : IsRUPRun F xs) :
    IsRUPRun F (thin F xs) := by
  classical
  induction r with
  | nil => exact .nil
  | @learn xs c prev step ih =>
    rw [thin_cons]
    split
    · exact ih
    · exact .learn ih (rup_of_cover (extThin F xs) step)

theorem emptyThin (F : Set (C V)) (xs : List (C V)) (e : (∅ : C V)∈xs) :
    (∅ : C V)∈thin F xs := by
  classical
  induction xs with
  | nil => simp at e
  | cons c xs ih =>
    rw [thin_cons]
    rcases List.mem_cons.mp e with eq|earlier
    · subst c
      simp [skip]
    · split
      · exact ih earlier
      · exact List.mem_cons_of_mem _ (ih earlier)

end PEqualNP.Outside.L_meta_9471.Subsumed

namespace PEqualNP.Outside.L_meta_9471.PaidTerminal
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type} [DecidableEq V]

abbrev BoardClause (V : Type) := Clause V
def conflict (G : Set (Clause V)) (A : Set (Literal V)) : Prop :=
  ∃ d ∈ G, ∀ l ∈ d, UPForces G A (negLit l)
def db (F : Set (Clause V)) (cs : List (Clause V)) := F ∪ {d | d ∈ cs}

@[simp] theorem inv (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

theorem not_inv (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [negLit]

theorem carry {G H : Set (Clause V)} {A B : Set (Literal V)}
    (sub : G ⊆ H) (initial : ∀ l ∈ A, UPForces H B l)
    {l} (force : UPForces G A l) : UPForces H B l := by
  induction force with
  | hyp h => exact initial _ h
  | unit hd hl _ ih => exact .unit (sub hd) hl ih

theorem substitute {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (learn : IsRUP G c) (assumeC : ∀ l ∈ c, UPForces G B (negLit l)) : conflict G B := by
  obtain ⟨d,hd,h⟩ := learn
  refine ⟨d, hd, fun l hl => carry (fun _ hs => hs) ?_ (h l hl)⟩
  rintro _ ⟨m,hm,rfl⟩
  exact assumeC _ hm

theorem splitClause {G : Set (Clause V)} {c : Clause V} {B : Set (Literal V)}
    (extra : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (force : UPForces (G ∪ {c}) ∅ l) : UPForces G B l := by
  induction force with
  | hyp h => simp at h
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact extra k hk ih

theorem terminalPair {G : Set (Clause V)} {c : Clause V}
    (base : ¬ conflict G ∅) (learn : IsRUP G c) (finish : conflict (G ∪ {c}) ∅) :
    ∃ l ∈ c, IsRUP G {l} ∧ IsRUP G {negLit l} := by
  classical
  have unitExists : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G ∅ (negLit m) := by
    by_contra missing
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G ∅ z :=
      splitClause (fun k hk other => False.elim (missing ⟨k,hk,other⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact base (substitute learn (fun k hk => pass (dead k hk)))
  obtain ⟨l,ml,other⟩ := unitExists
  refine ⟨l,ml,?_,?_⟩
  · have bad : conflict G {negLit l} := by
      apply substitute learn
      intro m hm
      by_cases eq : m = l
      · subst m
        exact .hyp (by simp)
      · exact carry (fun _ h => h) (by simp) (other m hm eq)
    simpa [IsRUP,conflict] using bad
  · suffices bad : conflict G {l} by simpa [IsRUP,conflict] using bad
    by_contra clean
    have notOpp (h : UPForces G {l} (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        have eq : _ = l := hz
        exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (by simp)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) ∅ z) : UPForces G {l} z := by
      apply splitClause (c:=c) (B:={l}) _ h
      intro k hk other'
      by_cases eq : k = l
      · subst k
        exact .hyp (by simp)
      · exact False.elim (notOpp (other' l ml (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l ml))

theorem dbCons (F : Set (Clause V)) (c : Clause V) (cs : List (Clause V)) :
    db F (c :: cs) = db F cs ∪ {c} := by
  ext d
  simp [db,or_comm,or_left_comm,or_assoc]

theorem preceding {F : Set (Clause V)} {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧ conflict (db F ps) ∅ := by
  induction run with
  | nil => simp at member
  | @learn ps c prev learn ih =>
    rcases List.mem_cons.mp member with eq | inTail
    · subst c
      exact ⟨ps,prev,by simp,by simpa [db,conflict,IsRUP] using learn⟩
    · obtain ⟨ts,tv,tl,tc⟩ := ih inTail
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,tc⟩

theorem pairFromRoot {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (root : conflict (db F cs) ∅) :
    ∃ ps, IsRUPRun F ps ∧ ps.length < cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  induction run with
  | nil => exact False.elim (clean (by simpa [db] using root))
  | @learn ps c prev learn ih =>
    by_cases earlier : conflict (db F ps) ∅
    · obtain ⟨ts,tv,tl,more⟩ := ih earlier
      exact ⟨ts,tv,by simp only [List.length_cons]; omega,more⟩
    · rw [dbCons] at root
      obtain ⟨l,_,a,b⟩ := terminalPair earlier learn root
      exact ⟨ps,prev,by simp,l,a,b⟩

theorem pairPrefix {F : Set (Clause V)} (clean : ¬conflict F ∅) {cs : List (Clause V)}
    (run : IsRUPRun F cs) (member : (∅ : Clause V) ∈ cs) :
    ∃ ps, IsRUPRun F ps ∧ ps.length + 2 ≤ cs.length ∧
      ∃ l : Literal V, IsRUP (db F ps) {l} ∧ IsRUP (db F ps) {negLit l} := by
  obtain ⟨qs,qv,ql,qc⟩ := preceding run member
  obtain ⟨ps,pv,pl,goal⟩ := pairFromRoot clean qv qc
  exact ⟨ps,pv,by omega,goal⟩



end PEqualNP.Outside.L_meta_9471.PaidTerminal

namespace PEqualNP.Outside.L_meta_9471.Restriction
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev Floor {V : Type} (G : Set (Clause V)) (n : Nat) := ∀ xs : List (Clause V),
  IsRUPRun G xs → (∅ : Clause V)∈xs → n ≤ xs.length

theorem firstInRun {V : Type} {G : Set (Clause V)} {xs} (r : IsRUPRun G xs) :
    xs=[] ∨ ∃ q c, xs=q++[c] ∧ IsRUP G c := by
  induction r with
  | nil => exact Or.inl rfl
  | @learn xs c prev ok ih =>
    right
    rcases ih with eq|⟨q,d,e,hd⟩
    · subst xs
      exact ⟨[],c,rfl,by simpa using ok⟩
    · exact ⟨c::q,d,by simp [e],hd⟩

theorem thinAppend {V : Type} (G : Set (Clause V)) (xs ys : List (Clause V)) :
    (Subsumed.thin G (xs++ys)).length ≤ xs.length + (Subsumed.thin G ys).length := by
  classical
  induction xs with
  | nil => simp
  | cons c xs ih =>
    simp only [List.cons_append,Subsumed.thin_cons,List.length_cons]
    split
    · omega
    · change (Subsumed.thin G (xs ++ ys)).length + 1 ≤
          xs.length + 1 + (Subsumed.thin G ys).length
      omega

theorem pinUnit (v : Cell) (p : Fin 6) (h : Fin 5) (b : Bool)
    (fixed : pin p h v = some b) :
    projected p h [{(v,!b)}] = [∅] := by
  have no : ¬satisfied (pin p h) {(v,!b)} := by
    simp [satisfied,fixed]
  have gone : residue (pin p h) {(v,!b)} = ∅ := by
    ext l
    simp [residue]
    intro e
    subst l
    simp [fixed]
  simp [projected,yes_keep no,gone,push]

theorem projAppend (p : Fin 6) (h : Fin 5) (xs ys : List (C Cell)) :
    projected p h (xs++ys) = projected p h xs ++ projected p h ys := by
  simp [projected]

theorem smallPush (p : Fin 6) (h : Fin 5) (xs : List (C Cell)) :
    (projected p h xs).length ≤ xs.length := by
  simpa [projected] using List.length_filterMap_le (f:=kept (pin p h)) (l:=xs)

theorem skipFirst {p : Fin 6} {h : Fin 5} {c : C Cell}
    (taken : Absorbed p h c) :
    Subsumed.thin (PHP 5 4) (projected p h [c])=[] := by
  classical
  by_cases yes : satisfied (pin p h) c
  · simp [projected,no_keep yes]
  · obtain sat|⟨d,hd,sub⟩ := taken
    · contradiction
    let e := push (label p h) (residue (pin p h) c)
    have non : e ≠ ∅ := by
      intro eq
      have he : d=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have bad : z ∈ e := sub hz
        simp [eq] at bad
      rcases hd with ⟨i,hi⟩|⟨i,j,k,ij,hi⟩
      · have hz : ((i,0),true) ∈ d := hi ▸ Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
        simp [he] at hz
      · have hz : ((i,k),false) ∈ d := by rw [hi]; simp
        simp [he] at hz
    have skip : Subsumed.skip (PHP 5 4) [] e := ⟨non,d,Or.inl hd,sub⟩
    have projectedOne : projected p h [c]=[e] := by simp [projected,yes_keep yes,e]
    rw [projectedOne,Subsumed.thin_cons,dif_pos skip,Subsumed.thin_nil]

theorem suffixLower {xs : List (C Cell)} (p : Fin 6) (h : Fin 5) (v : Cell)
    (b : Bool) (fixed : pin p h v = some b) {n : Nat} (low : Floor (PHP 5 4) n)
    (r : IsRUPRun (PHP 6 5) ({(v,!b)}::xs)) :
    n ≤ 1 + (projected p h xs).length := by
  have tail := project_php p h r
  change IsRUPRun _ (projected p h ([{(v,!b)}]++xs)) at tail
  rw [projAppend,pinUnit v p h b fixed] at tail
  exact (low _ tail (by simp)).trans (by simp)

theorem rootJump (n : Nat) (two : 2≤n) (low : Floor (PHP 5 4) n)
    (clean : ¬PaidTerminal.conflict (PHP 6 5) ∅) :
    Floor (PHP 6 5) (n+2) := by
  intro run valid empty
  obtain ⟨ps,ok,room,⟨v,t⟩,pos,neg⟩ := PaidTerminal.pairPrefix clean valid empty
  have both (b : Bool) : IsRUPRun (PHP 6 5) ({(v,!b)}::ps) := by
    apply IsRUPRun.learn ok
    cases b <;> cases t <;> first | exact pos | exact neg
  rcases firstInRun ok with short|⟨q,c,eq,hc⟩
  · have fp : pin v.1 v.2 v=some true := by simp [pin]
    have void := suffixLower v.1 v.2 v true fp low (both true)
    simp [short,projected] at void
    omega
  · obtain ⟨p,h,⟨b,fixed⟩,taken⟩ := firstMove c hc v
    have moved := project_php p h (both b)
    change IsRUPRun _ (projected p h ([{(v,!b)}]++ps)) at moved
    rw [projAppend,pinUnit v p h b fixed,eq,projAppend] at moved
    have lower := low _ (Subsumed.runThin _ moved)
      (Subsumed.emptyThin _ _ (by simp))
    have sz := thinAppend (PHP 5 4) ([∅]++projected p h q) (projected p h [c])
    rw [skipFirst taken] at sz
    have bound := smallPush p h q
    rw [eq] at room
    simp only [List.length_append,List.length_cons,List.length_nil] at sz room
    simp only [List.append_assoc] at sz
    omega
theorem clean65 : ¬PaidTerminal.conflict (PHP 6 5) ∅ := by
  have rows : ∀ p : Fin 6, 1 < (Finset.univ.image
      (fun h : Fin 5 => (((p,h),true) : Literal Cell))).card := by decide +kernel
  have cols : ∀ p q : Fin 6, ∀ h : Fin 5, p ≠ q →
      1 < ({((p,h),false),((q,h),false)} : Clause Cell).card := by decide +kernel
  have wide : ∀ d ∈ PHP 6 5, 1 < d.card := by
    rintro d (⟨p,rfl⟩|⟨p,q,h,ne,rfl⟩)
    · exact rows p
    · exact cols p q h ne
  have impossible {l : Literal Cell} (f : UPForces (PHP 6 5) ∅ l) : False := by
    induction f with
    | hyp h => simp at h
    | @unit d k hd hk rest ih =>
      obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (wide d hd)
      by_cases e : a=k
      · subst k
        exact ih b hb (Ne.symm ne)
      · exact ih a ha e
  rintro ⟨d,hd,dead⟩
  obtain ⟨k,hk,_,_,_⟩ := Finset.one_lt_card.mp (wide d hd)
  exact impossible (dead k hk)

theorem floor_jump (n : Nat) (two : 2 ≤ n) (low : Floor (PHP 5 4) n) :
    Floor (PHP 6 5) (n+2) := rootJump n two low clean65
end PEqualNP.Outside.L_meta_9471.Restriction
