import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.StableOrder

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

def quiet (s : Val) (xs : List C) := ∀ d ∈ xs, Safe s d

-- The physical run is newest-first. This inductive predicate identifies the
-- first chronological event, ignoring all later purchases on that board.
inductive Won (s : Val) : List C → Prop
  | start {d : C} {xs : List C} : quiet s xs → Single s d → Won s (d::xs)
  | later {d : C} {xs : List C} : Won s xs → Won s (d::xs)

def Seen (s : Val) (xs : List C) := quiet s xs ∨ Won s xs

theorem single_not_safe {s : Val} {c : C} (event : Single s c) : ¬ Safe s c := by
  obtain ⟨l,hl,ul,other⟩ := event
  rintro (⟨a,ha,yes⟩ | ⟨a,ha,b,hb,ab,ua,ub⟩)
  · by_cases eq : a=l
    · subst a; simp [Holds,ul] at yes
    · exact clash_holds yes (other _ ha eq)
  · by_cases eq : a=l
    · have h := other b hb (by intro h; exact ab (eq.trans h.symm))
      simp [Holds,negLit,ub] at h
    · have h := other a ha eq
      simp [Holds,negLit,ua] at h

theorem won_loud {s : Val} {xs : List C} (h : Won s xs) : ¬ quiet s xs := by
  induction h with
  | @start d xs ready event => exact fun q => single_not_safe event (q d (by simp))
  | later _ ih => exact fun q => ih (fun d hd => q d (List.mem_cons_of_mem _ hd))

theorem safe_not_dead {s : Val} {c : C} (h : Safe s c) : ¬ Dead s c := by
  intro dead
  rcases h with ⟨a,ha,e⟩ | ⟨a,ha,b,hb,ab,ua,ub⟩
  · exact clash_holds e (dead a ha)
  · have x := dead a ha
    simp [Holds,negLit,ua] at x

theorem single_not_dead {s : Val} {c : C} (h : Single s c) : ¬ Dead s c := by
  obtain ⟨a,ha,u,_⟩ := h
  intro dead
  have x := dead a ha
  simp [Holds,negLit,u] at x

theorem seen_cons (s : Val) (c : C) (xs : List C) :
    Seen s (c::xs) ↔ Seen s xs ∧ (quiet s xs → ¬ Dead s c) := by
  constructor
  · rintro (q|w)
    · exact ⟨Or.inl (fun d hd => q d (List.mem_cons_of_mem _ hd)),
        fun _ => safe_not_dead (q c (by simp))⟩
    · cases w with
      | start q single => exact ⟨Or.inl q,fun _ => single_not_dead single⟩
      | later old => exact ⟨Or.inr old,fun q => (won_loud old q).elim⟩
  · rintro ⟨q|w,nd⟩
    · by_cases sc : Safe s c
      · left; intro d hd
        rcases List.mem_cons.mp hd with rfl|e
        · exact sc
        · exact q _ e
      · exact Or.inr (.start q (single_of_not_safe sc (nd q)))
    · exact Or.inr (.later w)

theorem exact_chronology {F : Set C} {xs : List C} (normal : ∀ c ∈ xs, Proper c) :
    IsRUPRun F xs ↔ ∀ s : Val, (∀ d ∈ F, Safe s d) → Seen s xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ _ => Or.inl (by simp [quiet]),fun _ => .nil⟩
  | cons c xs ih =>
    have hp : Proper c := normal c (by simp)
    have rest : ∀ d ∈ xs, Proper d := fun d hd => normal d (List.mem_cons_of_mem _ hd)
    constructor
    · intro run s raw
      cases run with
      | learn old pay =>
        apply (seen_cons s c xs).2
        refine ⟨(ih rest).1 old s raw,?_⟩
        intro q
        exact rup_not_dead (G := F ∪ {d | d∈xs}) (fun d hd => hd.elim (raw d) (q d)) pay
    · intro cert
      have prior : IsRUPRun F xs := (ih rest).2 (fun s r => ((seen_cons s c xs).1 (cert s r)).1)
      apply IsRUPRun.learn prior
      by_contra bad
      obtain ⟨s,stable,dead⟩ := capture hp bad
      have raw : ∀ d ∈ F, Safe s d := fun d hd => stable d (Or.inl hd)
      have q : quiet s xs := fun d hd => stable d (Or.inr hd)
      exact ((seen_cons s c xs).1 (cert s raw)).2 q dead

theorem refutation {F : Set C} {xs : List C} (normal : ∀ c ∈ xs, Proper c)
    (empty : (∅ : C) ∈ xs) :
    IsRUPRun F xs ↔ ∀ s : Val, (∀ d ∈ F, Safe s d) → Won s xs := by
  rw [exact_chronology normal]
  constructor
  · intro cert s h
    rcases cert s h with q|w
    · exact (safe_not_dead (q ∅ empty) (by simp [Dead])).elim
    · exact w
  · exact fun cert s h => Or.inr (cert s h)

def Eventful (F : Set C) (c : C) := c=∅ ∨ ∃ s : Val, (∀ d∈F, Safe s d) ∧ Single s c

theorem trim {F : Set C} {xs : List C} (run : IsRUPRun F xs) (proper : ∀ c ∈ xs, Proper c)
    (empty : (∅ : C) ∈ xs) :
    ∃ ys : List C, IsRUPRun F ys ∧ (∅ : C) ∈ ys ∧ ys.length ≤ xs.length ∧
      (∀ c ∈ ys, c ∈ xs ∧ Eventful F c) := by
  classical
  let keep : C → Bool := fun c => decide (Eventful F c)
  have carry (s : Val) (raw : ∀ d ∈ F, Safe s d) {ts : List C} (w : Won s ts) :
      Won s (ts.filter keep) := by
    induction w with
    | @start d ts q one =>
      have k : keep d=true := decide_eq_true (Or.inr ⟨s,raw,one⟩ : Eventful F d)
      simp only [List.filter_cons,k,if_true]
      exact Won.start (fun a ha => q a (List.mem_filter.mp ha).1) one
    | @later d ts old ih =>
      by_cases k : keep d=true
      · simpa only [List.filter_cons,k,if_true] using (Won.later (d:=d) ih)
      · simpa [List.filter_cons,k] using ih
  have em : (∅ : C) ∈ xs.filter keep := List.mem_filter.mpr ⟨empty,decide_eq_true (Or.inl rfl : Eventful F ∅)⟩
  have eligible : ∀ c ∈ xs.filter keep, Proper c := fun c hc => proper c (List.mem_filter.mp hc).1
  refine ⟨xs.filter keep,(refutation eligible em).2 (fun s raw =>
    carry s raw ((refutation proper empty).1 run s raw)),em, List.length_filter_le _ _,?_⟩
  intro c hc
  obtain ⟨m,k⟩ := List.mem_filter.mp hc
  exact ⟨m,of_decide_eq_true k⟩

end PEqualNP.Outside.L_meta_9246.StableOrder
