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
namespace PEqualNP.Outside.L_meta_9471.Guarded
open BothBranches
variable {V : Type} [DecidableEq V]

def negAssume (c : Clause V) : Set (Literal V) := negLit '' (↑c : Set (Literal V))
def falseAt (x : V → Bool) (c : Clause V) : Prop := ∀ k∈c, x k.1 ≠ k.2
def rawOrEmpty (G : Set (Clause V)) (c : Clause V) : Prop :=
  IsRUP G c ∨ (∀ x : V → Bool, ¬ falseAt x c)

theorem forcedOrRaw {G : Set (Clause V)} {A : Set (Literal V)} {k : Literal V}
    (yes : UPForces G A k) (no : UPForces G A (negLit k)) :
    k∈A ∨ conflict G A := by
  cases yes with
  | hyp h => exact Or.inl h
  | @unit d l hd hl rest =>
    right
    exact ⟨d, hd, fun m hm => by
      by_contra absent
      apply absent
      apply rest m hm
      intro eq
      subst m
      exact absent no⟩

theorem clashOrEmpty {G : Set (Clause V)} {c : Clause V}
    (cl : clash G (negAssume c)) : rawOrEmpty G c := by
  rcases cl with h | ⟨k,pos,neg⟩
  · exact Or.inl h
  rcases forcedOrRaw pos neg with hp | h
  · have double : UPForces G (negAssume c) (negLit (negLit k)) := by simpa using pos
    rcases forcedOrRaw neg double with hn | h
    · right
      intro x falsified
      have sat (l : Literal V) (mem : l∈negAssume c) : x l.1=l.2 := by
        obtain ⟨m,hm,rfl⟩ := mem
        have different := falsified m hm
        change x m.1 = !m.2
        cases z : x m.1 <;> cases b : m.2 <;> simp_all
      have one := sat k hp
      have two := sat (negLit k) hn
      change x k.1 = !k.2 at two
      rw [one] at two
      cases b : k.2 <;> simp [b] at two
    · exact Or.inl h
  · exact Or.inl h

theorem negInsert (b : Clause V) (k : Literal V) :
    negAssume (insert k b) = insert (negLit k) (negAssume b) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases Finset.mem_insert.mp hz with e | h
    · subst z; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨z,h,rfl⟩
  · intro hy
    rcases Set.mem_insert_iff.mp hy with e | ⟨z,hz,rfl⟩
    · subst y; exact ⟨k,Finset.mem_insert_self _ _,rfl⟩
    · exact ⟨z,Finset.mem_insert_of_mem hz,rfl⟩

theorem guards {G : Set (Clause V)} {a b : Clause V}
    (pa : IsRUP G a) (pb : IsRUP (G ∪ {a}) b) :
    IsRUP G b ∨ ∃ k∈a, rawOrEmpty G (insert k b) ∧
      rawOrEmpty G (insert (negLit k) b) := by
  rcases secondPayment pa pb with h | ⟨k,hk,pos,neg⟩
  · exact Or.inl h
  · right
    refine ⟨k,hk,clashOrEmpty ?_,clashOrEmpty ?_⟩
    · rw [negInsert]; exact neg
    · rw [negInsert,inv]; exact pos

theorem guard_partition (x : V→Bool) (k : Literal V) (c : Clause V) :
    falseAt x c ↔ falseAt x (insert k c) ∨ falseAt x (insert (negLit k) c) := by
  rcases k with ⟨v,b⟩
  cases e : x v <;> cases b <;> simp [falseAt, negLit, e]
end PEqualNP.Outside.L_meta_9471.Guarded

namespace PEqualNP.Outside.L_meta_9471.ExactSplit
open BothBranches Guarded
variable {V : Type} [DecidableEq V]

theorem payBack {G : Set (Clause V)} {c : Clause V} (k : Literal V)
    (pos : IsRUP G (insert k c)) (neg : IsRUP G (insert (negLit k) c)) :
    ∃ a, IsRUP G a ∧ IsRUP (G ∪ {a}) c := by
  refine ⟨insert k c,pos,?_⟩
  let H := G ∪ {insert k c}
  have fromOld : G ⊆ H := fun _ hd => Or.inl hd
  have hyp (l : Literal V) (hl : l ∈ c) : UPForces H (negAssume c) (negLit l) :=
    UPForces.hyp ⟨l,hl,rfl⟩
  have forced : UPForces H (negAssume c) k := by
    refine UPForces.unit (D := insert k c) (Or.inr rfl) (Finset.mem_insert_self _ _) ?_
    intro l hl ne
    exact hyp l ((Finset.mem_insert.mp hl).resolve_left ne)
  obtain ⟨d,hd,dead⟩ := neg
  refine ⟨d,fromOld hd,fun m hm => ?_⟩
  apply carry fromOld _ (dead m hm)
  rintro _ ⟨l,hl,rfl⟩
  rcases Finset.mem_insert.mp hl with eq | hc
  · subst l; simpa only [inv] using forced
  · exact hyp l hc

theorem freshFalse {c : Clause V} {k : Literal V} (h : k ∉ c) (hn : negLit k ∉ c)
    {x : V → Bool} (bad : falseAt x c) : ∃ y, falseAt y (insert k c) := by
  rcases k with ⟨v,b⟩
  refine ⟨fun t=>if t=v then !b else x t,?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with e | hc
  · subst l; cases b <;> simp
  · obtain ⟨w,s⟩ := l
    have ne : w ≠ v := by
      rintro rfl
      cases b <;> cases s <;> simp_all [negLit]
    simpa [ne] using bad (w,s) hc

theorem singleHelper {G : Set (Clause V)} {c : Clause V}
    (proper : ∃ x, falseAt x c) :
    (∃ a, IsRUP G a ∧ IsRUP (G ∪ {a}) c) ↔
      IsRUP G c ∨ ∃ k : Literal V, IsRUP G (insert k c) ∧ IsRUP G (insert (negLit k) c) := by
  obtain ⟨x,hx⟩ := proper
  constructor
  · rintro ⟨a,ha,hc⟩
    rcases guards ha hc with raw | ⟨k,_,p,n⟩
    · exact Or.inl raw
    by_cases hk : k ∈ c
    · rw [Finset.insert_eq_of_mem hk] at p
      exact Or.inl (p.resolve_right (fun f=>f x hx))
    by_cases hn : negLit k ∈ c
    · rw [Finset.insert_eq_of_mem hn] at n
      exact Or.inl (n.resolve_right (fun f=>f x hx))
    obtain ⟨u,hu⟩ := freshFalse hk hn hx
    obtain ⟨v,hv⟩ := freshFalse hn (by simpa only [inv] using hk) hx
    exact Or.inr ⟨k,p.resolve_right (fun f=>f u hu),n.resolve_right (fun f=>f v hv)⟩
  · rintro (h | ⟨k,p,n⟩)
    · refine ⟨c,h,?_⟩
      obtain ⟨d,hd,z⟩ := h
      exact ⟨d,Or.inl hd,fun l hl=>carry (fun _ m=>Or.inl m)
        (fun _ j=>UPForces.hyp j) (z l hl)⟩
    · exact payBack k p n
end PEqualNP.Outside.L_meta_9471.ExactSplit
