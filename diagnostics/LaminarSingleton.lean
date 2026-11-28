import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.LaminarSingleton

variable {α ι : Type} [DecidableEq α]

/-- Two overlapping neighborhood tests can only share this point. Nested
eligible bank supports must expose the point as a singleton wire. -/
theorem shared_point (P Q : Finset α) (v : α) (S : ι → Finset α)
    (only : ∀ x ∈ P, x ∈ Q → x = v) {i j : ι}
    (vi : v ∈ S i) (vj : v ∈ S j) (ip : S i ⊆ P) (jq : S j ⊆ Q)
    (nest : S i ⊆ S j ∨ S j ⊆ S i) :
    S i = {v} ∨ S j = {v} := by
  rcases nest with a | b
  · left; ext x
    constructor
    · exact fun h => Finset.mem_singleton.mpr (only x (ip h) (jq (a h)))
    · intro h
      exact (Finset.mem_singleton.mp h) ▸ vi
  · right; ext x
    constructor
    · exact fun h => Finset.mem_singleton.mpr (only x (ip (b h)) (jq h))
    · intro h
      exact (Finset.mem_singleton.mp h) ▸ vj

/-- On the assignment containing all points outside P, a shore OR can change
when v is added only when its support lies in P and contains v. -/
theorem probe_support (P S X : Finset α) (v : α)
    (allOutside : ∀ x ∈ S, x ∉ P → x ∈ X)
    (quiet : ¬ ∃ x ∈ S, x ∈ X)
    (live : ∃ x ∈ S, x ∈ insert v X) :
    v ∈ S ∧ S ⊆ P := by
  classical
  obtain ⟨x,hx,h⟩ := live
  rcases Finset.mem_insert.mp h with eq | rest
  · constructor
    · simpa [eq] using hx
    · intro y hy
      by_contra hp
      exact quiet ⟨y,hy,allOutside y hy hp⟩
  · exact (quiet ⟨x,hx,rest⟩).elim

end PEqualNP.Outside.L_meta_9838.LaminarSingleton
