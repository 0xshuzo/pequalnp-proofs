import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737.GuardedGraph

variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Set (V × V)
def hits (E : Edges V) (x : V → Bool) : Prop :=
  ∃ a b, (a,b) ∈ E ∧ x a = true ∧ x b = true
def guard (U : Set V) (x : V → Bool) : Prop := ∃ g ∈ U, x g = true
def triple (a b g : V) (v : V) : Bool := decide (v=a ∨ v=b ∨ v=g)
def dyad (a b : V) (v : V) : Bool := decide (v=a ∨ v=b)

theorem growing (E : Edges V) {x y : V → Bool}
    (inc : ∀ v, x v = true → y v = true) : hits E x → hits E y := by
  rintro ⟨a,b,ab,ha,hb⟩
  exact ⟨a,b,ab,inc a ha,inc b hb⟩

theorem safe_iff (F G : Edges V) (U : Set V) :
    (∀ x, guard U x → hits G x → hits F x) ↔
    ∀ a b, (a,b) ∈ G → ∀ g ∈ U, hits F (triple a b g) := by
  constructor
  · intro h a b ab g hg
    exact h _ ⟨g,hg,by simp [triple]⟩ ⟨a,b,ab,by simp [triple],by simp [triple]⟩
  · rintro h x ⟨g,hg,hx⟩ ⟨a,b,ab,ha,hb⟩
    apply growing F _ (h a b ab g hg)
    intro v hv
    have eq : v=a ∨ v=b ∨ v=g := by simpa [triple] using hv
    rcases eq with e|e|e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb
    · exact e.symm ▸ hx

theorem exact_iff (F G D : Edges V) (U : Set V) (sub : D ⊆ F) :
    (∀ x, hits F x ↔ hits D x ∨ (guard U x ∧ hits G x)) ↔
    (∀ a b, (a,b) ∈ G → ∀ g ∈ U, hits F (triple a b g)) ∧
    (∀ a b, (a,b) ∈ F → hits D (dyad a b) ∨ (guard U (dyad a b) ∧ hits G (dyad a b))) := by
  constructor
  · intro h
    refine ⟨(safe_iff F G U).mp (fun x hu hg => (h x).mpr (Or.inr ⟨hu,hg⟩)), ?_⟩
    intro a b ab
    exact (h _).mp ⟨a,b,ab,by simp [dyad],by simp [dyad]⟩
  · rintro ⟨safe,allEdges⟩ x
    constructor
    · rintro ⟨a,b,ab,ha,hb⟩
      have inc (v : V) (h : dyad a b v = true) : x v = true := by
        rcases (show v=a ∨ v=b by simpa [dyad] using h) with e|e
        · exact e.symm ▸ ha
        · exact e.symm ▸ hb
      rcases allEdges a b ab with hd|⟨⟨g,hg,one⟩,hG⟩
      · exact Or.inl (growing D inc hd)
      · exact Or.inr ⟨⟨g,hg,inc g one⟩,growing G inc hG⟩
    · rintro (⟨a,b,ab,ha,hb⟩|⟨hu,hg⟩)
      · exact ⟨a,b,sub ab,ha,hb⟩
      · exact (safe_iff F G U).mpr safe x hu hg

end PEqualNP.Outside.L_meta_9737.GuardedGraph
