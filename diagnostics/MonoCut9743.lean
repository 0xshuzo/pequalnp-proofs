import PEqualNP.Defs

namespace PEqualNP.Outside.MonoCut9743
variable {V : Type*}
def hit (edges : Set (Set V)) (x : Set V) := ∃ e ∈ edges, e ⊆ x
theorem hitMono {edges : Set (Set V)} {a b : Set V} (h : a ⊆ b) :
    hit edges a → hit edges b := by
  rintro ⟨e,he,ea⟩
  exact ⟨e,he,ea.trans h⟩

/-- Raw bits in both regions can be read on both sides of the physical cut. -/
theorem oneBit (E : Set (Set V)) (I O : Set V) :
    (∃ h : Set V → Prop, ∃ d : Set V → Prop → Prop,
      (∀ a b, a ⊆ b → h a → h b) ∧
      (∀ a b p q, a ⊆ b → (p → q) → d a p → d b q) ∧
      ∀ x, hit E x ↔ d (x ∩ O) (h (x ∩ I))) ↔
    ∀ e ∈ E, ¬hit E (e ∩ O) → ∀ f ∈ E, ¬hit E (f ∩ O) →
      hit E ((e ∩ O) ∪ (f ∩ I)) := by
  constructor
  · rintro ⟨h,d,hm,dm,rep⟩
    have forced (f : Set V) (ef : f ∈ E) (missing : ¬hit E (f ∩ O)) : h (f ∩ I) := by
      by_contra nh
      apply missing
      apply (rep (f ∩ O)).mpr
      apply dm (f ∩ O) _ (h (f ∩ I)) _
      · exact fun _ z => ⟨z,z.2⟩
      · exact fun v => (nh v).elim
      · exact (rep f).mp ⟨f,ef,fun _ u => u⟩
    intro e ee _ f ef mf
    let x := (e ∩ O) ∪ (f ∩ I)
    change hit E x
    apply (rep x).mpr
    apply dm (e ∩ O) _ (h (e ∩ I)) _
    · exact fun _ z => ⟨Or.inl z,z.2⟩
    · exact fun _ => hm (f ∩ I) _ (fun _ z => ⟨Or.inr z,z.2⟩) (forced f ef mf)
    · exact (rep e).mp ⟨e,ee,fun _ u => u⟩
  · intro pairs
    let h (a : Set V) := ∃ f ∈ E, ¬hit E (f ∩ O) ∧ f ∩ I ⊆ a
    let d (a : Set V) (p : Prop) := hit E a ∨ p ∧ ∃ e ∈ E, ¬hit E (e ∩ O) ∧ e ∩ O ⊆ a
    refine ⟨h,d,?_,?_,?_⟩
    · rintro a b sub ⟨f,ef,mf,j⟩
      exact ⟨f,ef,mf,j.trans sub⟩
    · rintro a b p q sub pq (localHit|⟨hp,e,ee,me,j⟩)
      · exact Or.inl (hitMono sub localHit)
      · exact Or.inr ⟨pq hp,e,ee,me,j.trans sub⟩
    · intro x
      constructor
      · rintro ⟨e,ee,ex⟩
        by_cases f : hit E (e ∩ O)
        · exact Or.inl (hitMono (fun _ u => ⟨ex u.1,u.2⟩) f)
        · exact Or.inr ⟨⟨e,ee,f,fun _ u => ⟨ex u.1,u.2⟩⟩,
            e,ee,f,fun _ u => ⟨ex u.1,u.2⟩⟩
      · rintro (localHit|⟨⟨f,ef,mf,fsub⟩,e,ee,me,esub⟩)
        · exact hitMono (fun _ u => u.1) localHit
        · apply hitMono _ (pairs e ee me f ef mf)
          rintro v (vo|vi)
          · exact (esub vo).1
          · exact (fsub vi).1
end PEqualNP.Outside.MonoCut9743
