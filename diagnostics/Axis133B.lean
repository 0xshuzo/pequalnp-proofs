import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_133.Axis
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
def raw (C : LinClause V) := ∀ e ∈ C, ∃ i : V, e.1 = {i}

theorem atom (x : V → Bool) (i : V) (s : Bool) : LinEqSat x ({i},s) ↔ x i = s := by
  cases h : x i <;> cases s <;> simp [LinEqSat,Finset.filter_singleton,h]

theorem raw_weak_subset {A B : LinClause V} (ha : raw A) (hb : raw B)
    (ent : ∀ x, LinClauseSat x A → LinClauseSat x B) (negB : ∃ z, ¬LinClauseSat z B) : A ⊆ B := by
  classical
  obtain ⟨z,hz⟩ := negB
  rintro ⟨u,s⟩ mem
  obtain ⟨i,hi⟩ := ha _ mem
  change u = {i} at hi
  subst u
  let y (j : V) := if j = i then s else z j
  have yes : LinClauseSat y A := ⟨({i},s),mem,(atom y i s).mpr (by simp [y])⟩
  obtain ⟨⟨w,t⟩,ht,hyt⟩ := ent y yes
  obtain ⟨j,hj⟩ := hb _ ht
  change w = {j} at hj
  subst w
  have h := (atom y j t).mp hyt
  by_cases same : j = i
  · subst j
    have eq : s = t := by simpa [y] using h
    simpa [eq] using ht
  · have eq : z j = t := by simpa [y,same] using h
    exact (hz ⟨({j},t),ht,(atom z j t).mpr eq⟩).elim

theorem simulate {C D A B : LinClause V} (ha : A ⊆ C) (hb : B ⊆ D) (f : Finset V) :
    let R := C.erase (f,false) ∪ D.erase (f,true)
    A ⊆ R ∨ B ⊆ R ∨
       ((f,false) ∈ A ∧ (f,true) ∈ B ∧ A.erase (f,false) ∪ B.erase (f,true) ⊆ R) := by
  classical
  dsimp only
  by_cases a : (f,false) ∈ A
  · by_cases b : (f,true) ∈ B
    · right; right
      refine ⟨a,b,?_⟩
      intro e he
      rcases Finset.mem_union.mp he with l|r
      · obtain ⟨nd,hit⟩ := Finset.mem_erase.mp l
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨nd,ha hit⟩)
      · obtain ⟨nd,hit⟩ := Finset.mem_erase.mp r
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨nd,hb hit⟩)
    · right; left
      intro e he
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => b (eq ▸ he),hb he⟩)
  · left
    intro e he
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun eq => a (eq ▸ he),ha he⟩)
end PEqualNP.Outside.L_pcx_133.Axis
