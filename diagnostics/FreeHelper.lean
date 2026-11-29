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

/-- In a consistent terminal arm one new learned clause can introduce only one
new forced literal before the old database itself refutes the extension. -/
theorem transferOne {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)}
    (keep : ∀ a ∈ A, UPForces G B a)
    (newRule : ∀ k ∈ c, (∀ m ∈ c, m ≠ k → UPForces G B (negLit m)) → UPForces G B k)
    {l} (h : UPForces (G ∪ {c}) A l) : UPForces G B l := by
  induction h with
  | hyp ha => exact keep _ ha
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d = c := hd
      subst d
      exact newRule k hk ih

theorem freeHelper {G : Set (Clause V)} {c : Clause V} {A : Set (Literal V)}
    (paid : IsRUP G c) :
    conflict (G ∪ {c}) A ↔ conflict G A ∨
      ∃ l ∈ c, (∀ m ∈ c, m ≠ l → UPForces G A (negLit m)) ∧
        conflict G (A ∪ {l}) := by
  classical
  constructor
  · intro finish
    by_cases base : conflict G A
    · exact Or.inl base
    right
    have get : ∃ l ∈ c, ∀ m ∈ c, m ≠ l → UPForces G A (negLit m) := by
      by_contra none
      have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G A z :=
        transferOne (fun _ m => .hyp m) (fun k hk oth => False.elim (none ⟨k,hk,oth⟩)) h
      obtain ⟨d,hd,dead⟩ := finish
      rcases hd with hd | hd
      · exact base ⟨d,hd,fun k hk => pass (dead k hk)⟩
      · have e : d = c := hd
        subst d
        exact base (substitute paid (fun k hk => pass (dead k hk)))
    obtain ⟨l,hl,others⟩ := get
    refine ⟨l,hl,others,?_⟩
    by_contra clean
    have unassigned : negLit l ∉ A := by
      intro ha
      apply base (substitute paid ?_)
      intro m hm
      by_cases e : m = l
      · subst m
        exact .hyp ha
      · exact others m hm e
    have notOpp (h : UPForces G (A ∪ {l}) (negLit l)) : False := by
      generalize e : negLit l = z at h
      cases h with
      | hyp hz =>
        rcases hz with ha | ha
        · exact unassigned (e.symm ▸ ha)
        · have eq : _ = l := ha
          exact not_inv l (e.trans eq)
      | @unit d k hd hk rest =>
        apply clean
        refine ⟨d,hd,?_⟩
        intro m hm
        by_cases eq : m = negLit l
        · subst m
          rw [inv]
          exact .hyp (Or.inr rfl)
        · exact rest m hm (fun hk => eq (hk.trans e.symm))
    have pass {z} (h : UPForces (G ∪ {c}) A z) : UPForces G (A ∪ {l}) z := by
      apply transferOne (fun _ m => .hyp (Or.inl m)) _ h
      intro k hk oth
      by_cases e : k = l
      · subst k
        exact .hyp (Or.inr rfl)
      · exact False.elim (notOpp (oth l hl (Ne.symm e)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact clean ⟨d,hd,fun k hk => pass (dead k hk)⟩
    · have e : d = c := hd
      subst d
      exact notOpp (pass (dead l hl))
  · intro h
    have inc : G ⊆ G ∪ {c} := fun _ m => Or.inl m
    have same {k} (h : UPForces G A k) : UPForces (G ∪ {c}) A k :=
      carry inc (fun _ m => .hyp m) h
    rcases h with old | ⟨l,hl,oth,bad⟩
    · obtain ⟨d,hd,dead⟩ := old
      exact ⟨d,inc hd,fun k hk => same (dead k hk)⟩
    · have unit : UPForces (G ∪ {c}) A l :=
        .unit (Or.inr (rfl : c = c)) hl (fun k hk ne => same (oth k hk ne))
      have initial : ∀ a ∈ A ∪ {l}, UPForces (G ∪ {c}) A a := by
        intro a ha
        rcases ha with ha | ha
        · exact .hyp ha
        · have e : a = l := ha
          exact e.symm ▸ unit
      obtain ⟨d,hd,dead⟩ := bad
      exact ⟨d,inc hd,fun k hk => carry inc initial (dead k hk)⟩
end PEqualNP.Outside.L_meta_9246.RUP54
