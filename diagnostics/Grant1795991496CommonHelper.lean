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
namespace PEqualNP.Outside.L_meta_9471.SharedHelper
open BothBranches
variable {V : Type} [DecidableEq V]
abbrev L := Literal V
def assumptions (b : Clause V) : Set (Literal V) := negLit '' (↑b : Set (Literal V))
def dead (G : Set (Clause V)) (b : Clause V) (m : Literal V) :=
  UPForces G (assumptions b) (negLit m)

theorem dbGrow {G H : Set (Clause V)} {a : Clause V} (sub : G ⊆ H)
    (learn : IsRUP G a) : IsRUP H a := by
  obtain ⟨d,hd,f⟩ := learn
  exact ⟨d,sub hd,fun l hl => carry sub (fun _ h => .hyp h) (f l hl)⟩

theorem weaken {G : Set (Clause V)} {a t : Clause V} (sub : a⊆t)
    (learn : IsRUP G a) : IsRUP G t := by
  obtain ⟨d,hd,f⟩ := learn
  refine ⟨d,hd,fun l hl => carry (fun _ h=>h) ?_ (f l hl)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact .hyp ⟨k,sub hk,rfl⟩

theorem exposes {G : Set (Clause V)} {a b : Clause V} (first : IsRUP G a)
    (second : IsRUP (G ∪ {a}) b) (needed : ¬ IsRUP G b) :
    ∃ k∈a, ∀ m∈a, m≠k → dead G b m := by
  by_contra missing
  have keep {l : Literal V} (h : UPForces (G ∪ {a}) (assumptions b) l) :
      UPForces G (assumptions b) l :=
    pass (fun _ h=>h) (fun k hk others=>False.elim (missing ⟨k,hk,others⟩)) h
  obtain ⟨d,hd,f⟩ := second
  rcases hd with hg | ha
  · exact needed ⟨d,hg,fun l hl=>keep (f l hl)⟩
  · have eq : d=a := ha
    subst d
    exact needed (substitute first (fun k hk=>keep (f k hk)))

theorem padding {G : Set (Clause V)} {a t b : Clause V} (sub : a⊆t)
    (extra : ∀m∈t, m∉a → dead G b m) (paid : IsRUP (G ∪ {a}) b) :
    IsRUP (G ∪ {t}) b := by
  let A := assumptions b
  have mono {l : Literal V} (h : UPForces G A l) : UPForces (G ∪ {t}) A l :=
    carry (fun _ h=>Or.inl h) (fun _ h=>.hyp h) h
  have keep {l : Literal V} (h : UPForces (G ∪ {a}) A l) : UPForces (G ∪ {t}) A l := by
    induction h with
    | hyp f => exact .hyp f
    | @unit d k hd hk _ ih =>
      rcases hd with fg | fa
      · exact .unit (Or.inl fg) hk ih
      · have eq : d=a := fa
        subst d
        refine .unit (D:=t) (Or.inr rfl) (sub hk) ?_
        intro m hm ne
        by_cases used : m∈a
        · exact ih m used ne
        · exact mono (extra m hm used)
  obtain ⟨d,hd,f⟩ := paid
  rcases hd with fg | fa
  · exact ⟨d,Or.inl fg,fun l hl => keep (f l hl)⟩
  · have eq : d=a := fa
    subst d
    refine ⟨t,Or.inr rfl,?_⟩
    intro m hm
    by_cases kept : m∈a
    · exact keep (f m kept)
    · exact mono (extra m hm kept)
end PEqualNP.Outside.L_meta_9471.SharedHelper
namespace PEqualNP.Outside.L_meta_9471.SharedHelper
open Classical
attribute [local instance] propDecidable
variable {V I : Type} [DecidableEq V]

noncomputable def ceiling (u : Clause V) (G : I → Set (Clause V))
    (b : I → Clause V) (key : I → Option (Literal V)) : Clause V :=
  u.filter (fun m => ∀ i, key i = none ∨ key i = some m ∨ dead (G i) (b i) m)

theorem common {F : Set (Clause V)} {a u : Clause V}
    (G : I → Set (Clause V)) (b : I → Clause V) (base : ∀i,F⊆G i)
    (sub : a⊆u) (first : IsRUP F a) (uses : ∀i,IsRUP (G i ∪ {a}) (b i)) :
    ∃ key : I → Option (Literal V),
      (∀i,key i=none → IsRUP (G i) (b i)) ∧
      (∀i k,key i=some k → k∈a) ∧
      a⊆ceiling u G b key ∧ IsRUP F (ceiling u G b key) ∧
      ∀i, IsRUP (G i ∪ {ceiling u G b key}) (b i) := by
  classical
  have localKey (i : I) : ∃ z : Option (Literal V),
      (z=none → IsRUP (G i) (b i)) ∧
      (∀k,z=some k → k∈a) ∧
      ∀m∈a,z=none ∨ z=some m ∨ dead (G i) (b i) m := by
    by_cases independent : IsRUP (G i) (b i)
    · exact ⟨none,fun _=>independent,by simp,fun _ _=>Or.inl rfl⟩
    · obtain ⟨k,hk,others⟩ := exposes (dbGrow (base i) first) (uses i) independent
      refine ⟨some k,by simp,?_,?_⟩
      · intro m e; exact Option.some.inj e ▸ hk
      · intro m hm
        by_cases e : m=k
        · exact Or.inr (Or.inl (congrArg some e.symm))
        · exact Or.inr (Or.inr (others m hm e))
  choose key h using localKey
  have keep : a⊆ceiling u G b key := by
    intro m hm
    exact Finset.mem_filter.mpr ⟨sub hm,fun i=>(h i).2.2 m hm⟩
  refine ⟨key,fun i=>(h i).1,fun i=>(h i).2.1,keep,weaken keep first,?_⟩
  intro i
  cases eq : key i with
  | none =>
    exact dbGrow (fun _ mem=>Or.inl mem) ((h i).1 eq)
  | some k =>
    apply padding keep _ (uses i)
    intro m hm outside
    rcases (Finset.mem_filter.mp hm).2 i with off | chosen | d
    · simp [eq] at off
    · exact False.elim (outside ((h i).2.1 m chosen))
    · exact d

theorem exactTest {F : Set (Clause V)} (u : Clause V) (G : I → Set (Clause V))
    (b : I → Clause V) (base : ∀i,F⊆G i) :
    (∃ a⊆u, IsRUP F a ∧ ∀i,IsRUP (G i ∪ {a}) (b i)) ↔
    ∃ key : I → Option (Literal V), IsRUP F (ceiling u G b key) ∧
      ∀i,IsRUP (G i ∪ {ceiling u G b key}) (b i) := by
  constructor
  · rintro ⟨a,sub,first,uses⟩
    obtain ⟨k,_,_,_,p,q⟩ := common G b base sub first uses
    exact ⟨k,p,q⟩
  · rintro ⟨k,p,q⟩
    exact ⟨ceiling u G b k,Finset.filter_subset _ _,p,q⟩
end PEqualNP.Outside.L_meta_9471.SharedHelper
