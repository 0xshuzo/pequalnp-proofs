import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.BoundedFamilies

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

/-- One conclusion guard may replace arbitrarily many paid antecedents. Every
removed antecedent needs a literal opposite to some member of the same guard. -/
theorem dischargeShared {G : Set C} {P Q : Finset C} {c guard : C}
    (step : IsRUP (G ∪ (P : Set C)) c) (clean : Proper (c ∪ guard))
    (hit : ∀ p ∈ P, p ∉ Q → ∃ u ∈ guard, negLit u ∈ p) :
    IsRUP (G ∪ (Q : Set C)) (c ∪ guard) := by
  classical
  by_contra no
  obtain ⟨s,safe,dead⟩ := capture clean no
  have raw : ∀ p ∈ G, Safe s p := fun d h => safe d (Or.inl h)
  have kept : ∀ p ∈ P, Safe s p := by
    intro p hp
    by_cases hq : p ∈ Q
    · exact safe p (Or.inr hq)
    · obtain ⟨u,hu,flip⟩ := hit p hp hq
      exact Or.inl ⟨negLit u,flip,dead u (Finset.mem_union_right c hu)⟩
  apply rup_not_dead (G := G ∪ (P : Set C)) (s := s) (fun d h => h.elim (raw d) (kept d)) step
  intro l hl
  exact dead l (Finset.mem_union_left _ hl)

/-- A physical query with a forced pivot can use any learned guarded
conclusion immediately, including other literals shared with earlier guards. -/
theorem redeem {G : Set C} {c guard : C} (paid : c ∪ guard ∈ G)
    (pivot : ∀ u ∈ guard, UPForces G (negLit '' (↑c : Set L)) (negLit u)) :
    IsRUP G c := by
  refine ⟨c ∪ guard,paid,?_⟩
  intro l hl
  rcases Finset.mem_union.mp hl with old | fresh
  · exact .hyp ⟨l,old,rfl⟩
  · exact pivot l fresh


/-- Clauses already satisfied by the branch literal disappear. The other
entries retain the complement as a guard and cost at most one each. -/
def guarded (u : L) : List C → List C
  | [] => []
  | d :: ds => if u ∈ d then guarded u ds else insert (negLit u) d :: guarded u ds

theorem safeRemove {s : Val} {u : L} {d : C} (yes : Holds s u)
    (h : Safe s (insert (negLit u) d)) : Safe s d := by
  have notH : ¬Holds s (negLit u) := fun z => clash_holds yes z
  have known : s (negLit u).1 ≠ none := by
    change s u.1 ≠ none
    rw [show s u.1 = some u.2 from yes]
    simp
  rcases h with ⟨x,hx,t⟩ | ⟨x,hx,y,hy,ne,ux,uy⟩
  · rcases Finset.mem_insert.mp hx with eq|xd
    · exact (notH (eq ▸ t)).elim
    · exact Or.inl ⟨x,xd,t⟩
  · have mx : x ∈ d := (Finset.mem_insert.mp hx).resolve_left (fun eq => known (eq ▸ ux))
    have my : y ∈ d := (Finset.mem_insert.mp hy).resolve_left (fun eq => known (eq ▸ uy))
    exact Or.inr ⟨x,mx,y,my,ne,ux,uy⟩

theorem originalSafe {s : Val} {u : L} {cs : List C} (yes : Holds s u)
    (all : ∀ d ∈ guarded u cs, Safe s d) : ∀ d ∈ cs, Safe s d := by
  induction cs with
  | nil => simp
  | cons h t ih =>
    by_cases hit : u ∈ h
    · simp only [guarded,if_pos hit] at all
      intro d m
      rcases List.mem_cons.mp m with rfl|early
      · exact Or.inl ⟨u,hit,yes⟩
      · exact ih all d early
    · simp only [guarded,if_neg hit] at all
      intro d m
      rcases List.mem_cons.mp m with rfl|early
      · exact safeRemove yes (all _ List.mem_cons_self)
      · exact ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) d early

theorem paidLift {G : Set C} {u : L} {xs : List C}
    (hp : ∀ c ∈ xs, u ∉ c → Proper (insert (negLit u) c))
    (run : IsRUPRun (G ∪ {({u} : C)}) xs) : IsRUPRun G (guarded u xs) := by
  induction run with
  | nil => exact .nil
  | @learn cs c old step ih =>
    have prev := ih (fun d m => hp d (List.mem_cons_of_mem _ m))
    by_cases hit : u ∈ c
    · simpa only [guarded,if_pos hit] using prev
    · simp only [guarded,if_neg hit]
      apply IsRUPRun.learn prev
      by_contra failed
      obtain ⟨s,safe,dead⟩ := capture (hp c List.mem_cons_self hit) failed
      have yes : Holds s u := by
        simpa only [negneg] using dead (negLit u) (Finset.mem_insert_self _ _)
      have raw : ∀ d ∈ G, Safe s d := fun d h => safe d (Or.inl h)
      have earlier : ∀ d ∈ cs, Safe s d :=
        originalSafe yes (fun d m => safe d (Or.inr m))
      have db : ∀ d ∈ (G ∪ {({u} : C)}) ∪ {v | v ∈ cs}, Safe s d := by
        intro d hd
        rcases hd with (h | eq) | h
        · exact raw _ h
        · have e : d = ({u} : C) := eq
          subst d
          exact Or.inl ⟨u,Finset.mem_singleton_self _,yes⟩
        · exact earlier _ h
      exact rup_not_dead db step (fun l hl => dead l (Finset.mem_insert_of_mem hl))

theorem liftPrice (u : L) (xs : List C) :
    (guarded u xs).length = (xs.filter (fun c => decide (u ∉ c))).length := by
  induction xs with
  | nil => rfl
  | cons c cs ih => by_cases h : u ∈ c <;> simp [guarded,h,ih]

end PEqualNP.Outside.L_meta_9246.BoundedFamilies
