import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.FacePacking
open PEqualNP.ProofComplexity

variable {V I : Type} [DecidableEq V] [Fintype I]

def Between (a b z : V → Bool) : Prop := ∀ v, a v = b v → z v = a v

theorem falsifies {a b z : V → Bool} {C : Clause V} (hz : Between a b z)
    (ha : ¬ClauseSat a C) (hb : ¬ClauseSat b C) : ¬ClauseSat z C := by
  rintro ⟨⟨v,s⟩,hv,ev⟩
  change z v = s at ev
  have h1 : a v ≠ s := fun e => ha ⟨(v,s),hv,e⟩
  have h2 : b v ≠ s := fun e => hb ⟨(v,s),hv,e⟩
  have eq : a v = b v := by cases ea : a v <;> cases eb : b v <;> cases s <;> simp_all
  exact h1 ((hz v eq).symm.trans ev)

theorem price {F : Set (Clause V)} (π : List (Clause V))
    (live : (V → Bool) → Prop) (test : I → (V → Bool) → Prop) (board : I → V → Bool)
    (cover : ∀ i, ∃ C ∈ π, ¬ClauseSat (board i) C ∧
       (∀ a, live a → test i a → ClauseSat a C))
    (raw : ∀ i C, C ∈ F → ¬ClauseSat (board i) C →
       ∃ a, live a ∧ test i a ∧ ¬ClauseSat a C)
    (sep : ∀ i j, i ≠ j → ∃ a, live a ∧ Between (board i) (board j) a ∧
       (test i a ∨ test j a)) :
    ∃ bank : Finset (Clause V), bank ⊆ π.toFinset ∧ (∀ C ∈ bank, C ∉ F) ∧
      Fintype.card I ≤ bank.card := by
  classical
  choose pick mem dead sound using cover
  have noRaw (i : I) : pick i ∉ F := by
    intro h
    obtain ⟨a,hl,ht,hn⟩ := raw i _ h (dead i)
    exact hn (sound i a hl ht)
  have inj : Function.Injective pick := by
    intro i j same
    by_contra ne
    obtain ⟨a,hl,hb,ht⟩ := sep i j ne
    have dj : ¬ClauseSat (board j) (pick i) := by simpa only [same] using dead j
    have closed := falsifies hb (dead i) dj
    rcases ht with l|r
    · exact closed (sound i a hl l)
    · exact closed (by simpa only [same] using sound j a hl r)
  refine ⟨Finset.univ.image pick,?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (mem i)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact noRaw i
  · simp [Finset.card_image_of_injective _ inj]

end PEqualNP.Outside.L_pcx_167.FacePacking
