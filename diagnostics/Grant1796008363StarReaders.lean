import Mathlib
namespace PriorityBank
variable {V : Type}
structure Sig (V : Type) where
  raw : Set V
  tag : Bool

def merge (p q : Sig V) : Sig V := ⟨p.raw ∪ q.raw, p.tag || q.tag⟩

noncomputable def proj (r : Set V) (u : V) (mark : Bool) (p : Sig V) : Set V := by
  classical
  exact if (p.raw ∩ r).Nonempty then p.raw ∩ r
    else p.raw ∪ {v | v = u ∧ mark = true ∧ p.tag = true}

variable (R : Set V) (u : V) (edge : V → V → Prop)
variable (ports : Sig V → Sig V → Prop)

def oriented (p q : Sig V) : Prop := ports p q ∧ (q.raw ∩ R).Nonempty

theorem left_shape {p q : Sig V} (hr : (q.raw ∩ R).Nonempty)
    (sep : ∀ a ∈ p.raw, ∀ b ∈ q.raw, a ∈ R → b ∈ R → False) :
    ¬ (p.raw ∩ R).Nonempty := by
  rintro ⟨a,ha,ra⟩
  obtain ⟨b,hb,rb⟩ := hr
  exact sep a ha b hb ra rb

theorem safe_reader
    (sep : ∀ p q, ports p q → ∀ a ∈ p.raw, ∀ b ∈ q.raw, a ∈ R → b ∈ R → False)
    (direct : ∀ p q, ports p q → ∀ a ∈ p.raw, ∀ b ∈ q.raw, edge a b)
    (marked : ∀ p q, ports p q → p.tag = true → ∀ b ∈ q.raw, b ∈ R → edge u b)
    {p q : Sig V} (used : oriented R ports p q) :
    ∀ a ∈ proj R u true p, ∀ b ∈ proj R u true q, edge a b := by
  classical
  obtain ⟨h,hr⟩ := used
  have no := left_shape R hr (sep p q h)
  intro a ha b hb
  simp only [proj, if_pos hr, Set.mem_inter_iff] at hb
  simp only [proj, if_neg no, Set.mem_union, Set.mem_setOf_eq] at ha
  rcases ha with old | ⟨rfl,_,tagged⟩
  · exact direct p q h a old b hb.1
  · exact marked p q h tagged b hb.1 hb.2

theorem retained
    (sep : ∀ p q, ports p q → ∀ a ∈ p.raw, ∀ b ∈ q.raw, a ∈ R → b ∈ R → False)
    {a b : V} (rb : b ∈ R)
    (read : ∃ p q, ports p q ∧ (a ∈ p.raw ∨ a = u ∧ p.tag = true) ∧ b ∈ q.raw) :
    ∃ p q, oriented R ports p q ∧ a ∈ proj R u true p ∧ b ∈ proj R u true q := by
  classical
  obtain ⟨p,q,h,ha,hb⟩ := read
  have right : (q.raw ∩ R).Nonempty := ⟨b,hb,rb⟩
  have left := left_shape R right (sep p q h)
  refine ⟨p,q,⟨h,right⟩,?_,?_⟩
  · simpa [proj,left] using ha
  · simpa [proj,right] using And.intro hb rb

/-- If all missing edges form one star and every external reader of a tagged
port on the opposite shore is a neighbor, use that center as the tag value.
All terminals are selected from the original bank, with either orientation. -/
theorem star_model
    (sep : ∀ p q, ports p q → ∀ a ∈ p.raw, ∀ b ∈ q.raw, a ∈ R → b ∈ R → False)
    (direct : ∀ p q, ports p q → ∀ a ∈ p.raw, ∀ b ∈ q.raw, edge a b)
    (marked : ∀ p q, ports p q → p.tag = true → ∀ b ∈ q.raw, b ∈ R → edge u b)
    (cover : ∀ a b, edge a b → b ∈ R →
      (∃ p q, ports p q ∧ a ∈ p.raw ∧ b ∈ q.raw) ∨
      (a = u ∧ ∃ p q, ports p q ∧ p.tag = true ∧ b ∈ q.raw)) :
    ∀ a b, b ∈ R → (edge a b ↔
      ∃ p q, oriented R ports p q ∧ a ∈ proj R u true p ∧ b ∈ proj R u true q) := by
  intro a b rb
  constructor
  · intro ab
    apply retained R u ports sep rb
    rcases cover a b ab rb with ⟨p,q,h,ha,hb⟩ | ⟨hu,p,q,h,tag,hb⟩
    · exact ⟨p,q,h,Or.inl ha,hb⟩
    · exact ⟨p,q,h,Or.inr ⟨hu,tag⟩,hb⟩
  · rintro ⟨p,q,h,ha,hb⟩
    exact safe_reader R u edge ports sep direct marked h a ha b hb
end PriorityBank
