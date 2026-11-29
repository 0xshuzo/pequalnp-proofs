import PEqualNP.Defs
open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9471.BothBranches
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


def clash (G : Set (Clause V)) (A : Set (Literal V)) := conflict G A ∨
  ∃ l : Literal V, UPForces G A l ∧ UPForces G A (negLit l)

theorem pass {G : Set (Clause V)} {c : Clause V} {A B : Set (Literal V)} (ab : A⊆B)
    (extra : ∀ k∈c, (∀ m∈c, m≠k → UPForces G B (negLit m)) → UPForces G B k)
    {l : Literal V} (h : UPForces (G ∪ {c}) A l) : UPForces G B l := by
  induction h with
  | hyp z => exact .hyp (ab z)
  | @unit d k hd hk _ ih =>
    rcases hd with hd | hd
    · exact .unit hd hk ih
    · have e : d=c := hd
      subst d
      exact extra k hk ih

theorem splitOnPrior {G : Set (Clause V)} {c : Clause V} {A : Set (Literal V)}
    (learn : IsRUP G c) (finish : conflict (G ∪ {c}) A) :
    conflict G A ∨ ∃ l∈c, clash G (insert l A) ∧ clash G (insert (negLit l) A) := by
  classical
  by_cases immediate : conflict G A
  · exact Or.inl immediate
  right
  have next : ∃ l∈c,∀ m∈c,m≠l → UPForces G A (negLit m) := by
    by_contra missing
    have keep {z : Literal V} (h : UPForces (G ∪ {c}) A z) : UPForces G A z :=
      pass (fun _ h=>h) (fun k hk others=>False.elim (missing ⟨k,hk,others⟩)) h
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact immediate ⟨d,hd,fun k hk=>keep (dead k hk)⟩
    · have e : d=c := hd
      subst d
      exact immediate (substitute learn (fun k hk=>keep (dead k hk)))
  obtain ⟨l,hl,others⟩ := next
  refine ⟨l,hl,?_,?_⟩
  · by_contra no
    have yes : UPForces G (insert l A) l := .hyp (Set.mem_insert _ _)
    have notOpp (z : UPForces G (insert l A) (negLit l)) : False := no (Or.inr ⟨l,yes,z⟩)
    have keep {z : Literal V} (h : UPForces (G ∪ {c}) A z) : UPForces G (insert l A) z := by
      apply pass (Set.subset_insert _ _) _ h
      intro k hk other
      by_cases eq : k=l
      · exact eq.symm ▸ yes
      · exact False.elim (notOpp (other l hl (Ne.symm eq)))
    obtain ⟨d,hd,dead⟩ := finish
    rcases hd with hd | hd
    · exact no (Or.inl ⟨d,hd,fun k hk=>keep (dead k hk)⟩)
    · have e : d=c := hd
      subst d
      exact notOpp (keep (dead l hl))
  · apply Or.inl
    apply substitute learn
    intro m hm
    by_cases eq : m=l
    · subst m
      exact .hyp (Set.mem_insert _ _)
    · exact carry (fun _ h=>h) (fun q h=>UPForces.hyp (Set.mem_insert_of_mem _ h)) (others m hm eq)

theorem secondPayment {G : Set (Clause V)} {a b : Clause V} (first : IsRUP G a)
    (second : IsRUP (G ∪ {a}) b) :
    let B := negLit '' (↑b : Set (Literal V))
    conflict G B ∨ ∃ l∈a, clash G (insert l B) ∧ clash G (insert (negLit l) B) :=
  splitOnPrior first second

end PEqualNP.Outside.L_meta_9471.BothBranches
