import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.IncomparableOutputs
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def hit (s x : Finset V) : Prop := ∃ i ∈ s, i ∈ x

theorem incomparable (s t : Finset V) (p q : V) (hp : p ∈ s) (hpt : p ∉ t)
    (hq : q ∈ t) (hqs : q ∉ s) :
    (¬ ∀ x, hit s x → hit t x) ∧ (¬ ∀ x, hit t x → hit s x) ∧
    (¬ ∀ x, hit s x → ¬hit t x) ∧ (¬ ∀ x, ¬hit t x → hit s x) := by
  have sp : hit s {p} := ⟨p,hp,mem_singleton_self _⟩
  have tq : hit t {q} := ⟨q,hq,mem_singleton_self _⟩
  have nt : ¬ hit t {p} := by
    rintro ⟨i,hi,e⟩
    exact hpt ((mem_singleton.mp e) ▸ hi)
  have ns : ¬ hit s {q} := by
    rintro ⟨i,hi,e⟩
    exact hqs ((mem_singleton.mp e) ▸ hi)
  refine ⟨fun h => nt (h _ sp), fun h => ns (h _ tq), ?_, ?_⟩
  · intro h
    exact h univ ⟨p,hp,mem_univ _⟩ ⟨q,hq,mem_univ _⟩
  · intro h
    have e : ¬hit t ∅ := by rintro ⟨i,_,hi⟩; exact notMem_empty i hi
    obtain ⟨i,_,hi⟩ := h _ e
    exact notMem_empty i hi

theorem noDirectOperand (s t : Finset V) (p q : V) (hp : p ∈ s) (hpt : p ∉ t)
    (hq : q ∈ t) (hqs : q ∉ s) (u : Finset V → Prop) :
    (¬ ∀ x, hit s x ↔ hit t x ∧ u x) ∧
    (¬ ∀ x, hit s x ↔ hit t x ∨ u x) ∧
    (¬ ∀ x, hit s x ↔ ¬hit t x ∧ u x) ∧
    (¬ ∀ x, hit s x ↔ ¬hit t x ∨ u x) := by
  obtain ⟨a,b,c,d⟩ := incomparable s t p q hp hpt hq hqs
  exact ⟨fun h => a fun x e => ((h x).mp e).1,
         fun h => b fun x e => (h x).mpr (Or.inl e),
         fun h => c fun x e => ((h x).mp e).1,
         fun h => d fun x e => (h x).mpr (Or.inl e)⟩

end PEqualNP.Outside.L_meta_9838.IncomparableOutputs
