import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9246.RUP54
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

end PEqualNP.Outside.L_meta_9246.RUP54
namespace PEqualNP.Outside.L_meta_9248.Once
open PEqualNP.ProofComplexity PEqualNP.Search
open PEqualNP.Outside.L_meta_9246.RUP54
variable {V : Type} [DecidableEq V]
abbrev L := Literal V
abbrev C := Clause V

theorem simulateOne {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)}
    (hyp : ∀ l∈A,UPForces G B l)
    (extra : ∀ k∈c,(∀ m∈c,m≠k → UPForces G B (negLit m)) → UPForces G B k) {l}
    (old : UPForces (G ∪ {c}) A l) : UPForces G B l := by
  induction old with
  | hyp h => exact hyp _ h
  | @unit d k hd hk other ih =>
    rcases hd with hd|hd
    · exact .unit hd hk ih
    · obtain rfl : d=c := hd
      exact extra k hk ih

theorem oneHelper {G : Set (Clause V)} (c : Clause V) (A : Set (Literal V)) :
    conflict (G ∪ {c}) A ↔ conflict G A ∨ (∀ m∈c,UPForces G A (negLit m)) ∨
      ∃ k∈c,(∀ m∈c,m≠k → UPForces G A (negLit m)) ∧ conflict G (insert k A) := by
  classical
  constructor
  · intro done
    by_cases already : conflict G A
    · exact Or.inl already
    by_cases dead : ∀ m∈c,UPForces G A (negLit m)
    · exact Or.inr (Or.inl dead)
    right; right
    have unit : ∃ k∈c,∀ m∈c,m≠k → UPForces G A (negLit m) := by
      by_contra no
      have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G A z :=
        simulateOne (fun _ hz => .hyp hz) (fun k hk other => (no ⟨k,hk,other⟩).elim) h
      obtain ⟨d,hd,fail⟩ := done
      rcases hd with base|added
      · exact already ⟨d,base,fun m hm => pass (fail m hm)⟩
      · obtain rfl : d=c := added
        exact dead (fun m hm => pass (fail m hm))
    obtain ⟨k,hk,others⟩ := unit
    refine ⟨k,hk,others,?_⟩
    by_contra clean
    have initial : ∀ z∈A,UPForces G (insert k A) z := fun _ hz => .hyp (Set.mem_insert_of_mem _ hz)
    have notOpp (h : UPForces G (insert k A) (negLit k)) : False := by
      generalize e : negLit k=z at h
      cases h with
      | hyp hz =>
        rcases Set.mem_insert_iff.mp hz with t|t
        · exact not_inv k (e.trans t)
        · apply dead
          intro m hm
          by_cases eq : m=k
          · subst m
            exact .hyp (e ▸ t)
          · exact others m hm eq
      | @unit d w hd hw rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m=negLit k
        · subst m
          rw [inv]
          exact .hyp (Set.mem_insert _ _)
        · exact rest m hm (fun h => eq (h.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G (insert k A) z := by
      apply simulateOne initial _ h
      intro m hm pay
      by_cases eq : m=k
      · subst m; exact .hyp (Set.mem_insert _ _)
      · exact (notOpp (pay k hk (Ne.symm eq))).elim
    obtain ⟨d,hd,fail⟩ := done
    rcases hd with base|added
    · exact clean ⟨d,base,fun m hm => pass (fail m hm)⟩
    · obtain rfl : d=c := added
      exact notOpp (pass (fail k hk))
  · have lift {l} (f : UPForces G A l) : UPForces (G ∪ {c}) A l :=
      carry (fun _ m => Or.inl m) (fun _ m => .hyp m) f
    rintro (⟨d,hd,fail⟩|dead|⟨k,hk,other,d,hd,fail⟩)
    · exact ⟨d,Or.inl hd,fun l ml => lift (fail l ml)⟩
    · exact ⟨c,Or.inr rfl,fun l ml => lift (dead l ml)⟩
    · have fired : UPForces (G ∪ {c}) A k :=
        .unit (Or.inr rfl) hk (fun l ml ne => lift (other l ml ne))
      refine ⟨d,Or.inl hd,?_⟩
      intro m hm
      apply carry (fun _ h => Or.inl h) _ (fail m hm)
      intro l ml
      rcases Set.mem_insert_iff.mp ml with rfl|a
      · exact fired
      · exact .hyp a

theorem boughtOnce {G : Set (Clause V)} {c d : Clause V} (bought : IsRUP G c) :
    IsRUP (G ∪ {c}) d ↔ IsRUP G d ∨
      ∃ k∈c,(∀ m∈c,m≠k → UPForces G (negLit '' (↑d : Set (Literal V))) (negLit m)) ∧
        conflict G (insert k (negLit '' (↑d : Set (Literal V)))) := by
  change conflict (G ∪ {c}) _ ↔ _
  rw [oneHelper]
  constructor
  · rintro (a|b|t)
    · exact Or.inl a
    · exact Or.inl (substitute bought b)
    · exact Or.inr t
  · rintro (a|b)
    · exact Or.inl a
    · exact Or.inr (Or.inr b)
end PEqualNP.Outside.L_meta_9248.Once
