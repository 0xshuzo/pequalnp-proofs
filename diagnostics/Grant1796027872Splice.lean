import PEqualNP.Defs
namespace Research10009.Splice
open Finset
variable {V J A B : Type} [Fintype J] [DecidableEq V]
def mix (P u v : Finset V) := (u ∩ P) ∪ (v \ P)
def eligible (forbid : V → J → Prop) (r : Finset V) (j : J) := ∀ i∈r, ¬forbid i j
def legal (forbid : V → J → Prop) (b : Finset V × Finset J) := ∀ i∈b.1,∀ j∈b.2,¬forbid i j
def physically (forbid : V → J → Prop) (slots : List (Finset V × Finset J)) :=
    (∀ b∈slots,legal forbid b) ∧ ∀ i j,¬forbid i j → ∃ b∈slots,i∈b.1 ∧ j∈b.2
def fits (forbid : V → J → Prop) (P : Finset V) (l : A → Finset V) (r : B → Finset V)
    (t : A × B) (i : V) (j : J) :=
    (i∈mix P (l t.1) (r t.2)) ∧ eligible forbid (l t.1 ∩ P) j ∧ eligible forbid (r t.2 \ P) j
theorem eligibility (forbid : V → J → Prop) (P u v : Finset V) (j : J) :
    eligible forbid (mix P u v) j ↔ eligible forbid (u ∩ P) j ∧ eligible forbid (v \ P) j := by
  simp only [eligible,mix,Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨a,b⟩ i (hi|hi)
    · exact a i hi
    · exact b i hi
theorem realization (forbid : V → J → Prop) (P : Finset V) (l : A → Finset V) (r : B → Finset V)
    (k : Nat) :
    (∃ slots : List (Finset V × Finset J), slots.length ≤ k ∧ physically forbid slots ∧
      ∀ b∈slots, ∃ t : A × B, b.1=mix P (l t.1) (r t.2)) ↔
    ∃ ts : List (A × B), ts.length ≤ k ∧ ∀ i j,¬forbid i j → ∃ t∈ts,fits forbid P l r t i j := by
  classical
  constructor
  · rintro ⟨slots,len,⟨safe,cover⟩,source⟩
    choose chooseT hT using source
    let tagged := slots.attach.map (fun b => chooseT b.val b.property)
    refine ⟨tagged,by simpa [tagged] using len,?_⟩
    intro i j hz
    obtain ⟨b,hb,hi,hj⟩ := cover i j hz
    let t := chooseT b hb
    have hasT : t∈tagged := List.mem_map.mpr ⟨⟨b,hb⟩,List.mem_attach ..,rfl⟩
    have eq : b.1=mix P (l t.1) (r t.2) := hT b hb
    have ok : eligible forbid b.1 j := fun x hx => safe b hb x hx j hj
    rw [eq] at hi ok
    exact ⟨t,hasT,hi,(eligibility forbid _ _ _ _).mp ok⟩
  · rintro ⟨ts,len,cover⟩
    let rect (t : A × B) : Finset V × Finset J := (mix P (l t.1) (r t.2),
      univ.filter (eligible forbid (mix P (l t.1) (r t.2))))
    refine ⟨ts.map rect,by simpa using len,⟨?_,?_⟩,?_⟩
    · intro b hb
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      intro i hi j hj
      exact (mem_filter.mp hj).2 i hi
    · intro i j zj
      obtain ⟨t,ht,hi,hl,hr⟩ := cover i j zj
      refine ⟨rect t,List.mem_map.mpr ⟨t,ht,rfl⟩,hi,?_⟩
      exact mem_filter.mpr ⟨mem_univ _, (eligibility forbid _ _ _ _).2 ⟨hl,hr⟩⟩
    · intro b hb
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨t,rfl⟩
end Research10009.Splice
