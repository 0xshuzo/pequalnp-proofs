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
