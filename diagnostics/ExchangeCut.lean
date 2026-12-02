import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.ExchangeCut

variable {V : Type*}

def HasEdge (G : SimpleGraph V) (x : Set V) : Prop :=
  ∃ a ∈ x, ∃ b ∈ x, G.Adj a b

def Factor (G : SimpleGraph V) (I O : Set V) : Prop :=
  ∃ h : Set V → Prop, ∃ d : Set V → Prop → Prop,
    (∀ a b, a ⊆ b → h a → h b) ∧
    (∀ a b p q, a ⊆ b → (p → q) → d a p → d b q) ∧
    ∀ x, HasEdge G x ↔ d (x ∩ O) (h (x ∩ I))

theorem pairHit (G : SimpleGraph V) (x y : V) :
    HasEdge G ({x,y} : Set V) ↔ G.Adj x y := by
  constructor
  · rintro ⟨a,ha,b,hb,ab⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (G.loopless.irrefl _ ab).elim
    · exact ab
    · exact G.symm.symm _ _ ab
    · exact (G.loopless.irrefl _ ab).elim
  · intro adj
    exact ⟨x,by simp,y,by simp,adj⟩

theorem privateObstruction (G : SimpleGraph V) (I O : Set V) (p b q c : V)
    (po : p ∉ O) (bi : b ∉ I) (qo : q ∉ O)
    (pb : G.Adj p b) (qc : G.Adj q c) (pc : ¬G.Adj p c) :
    ¬Factor G I O := by
  rintro ⟨h,d,hm,dm,rep⟩
  let A : Set V := {q,c}
  let B : Set V := {p,b}
  let X : Set V := {p,c}
  have ah : HasEdge G A := (pairHit G q c).mpr qc
  have bh : HasEdge G B := (pairHit G p b).mpr pb
  have nx : ¬ HasEdge G X := fun z => pc ((pairHit G p c).mp z)
  have outB : B ∩ O ⊆ ({b,b} : Set V) := by
    rintro z ⟨hz,zo⟩
    rcases (show z=p ∨ z=b from hz) with rfl|rfl
    · exact (po zo).elim
    · simp
  have forced : h (B ∩ I) := by
    by_contra neg
    have d0 := dm (B ∩ O) ((B ∩ O) ∩ O) (h (B ∩ I)) (h ((B ∩ O) ∩ I))
      (fun _ z => ⟨z,z.2⟩) (fun u => (neg u).elim) ((rep B).mp bh)
    obtain ⟨v,hv,w,hw,adj⟩ := (rep (B ∩ O)).mpr d0
    exact G.loopless.irrefl b ((pairHit G b b).mp ⟨v,outB hv,w,outB hw,adj⟩)
  have ao : A ∩ O ⊆ X ∩ O := by
    rintro z ⟨hz,zo⟩
    rcases (show z=q ∨ z=c from hz) with rfl|rfl
    · exact (qo zo).elim
    · exact ⟨Or.inr rfl,zo⟩
  have ib : B ∩ I ⊆ X ∩ I := by
    rintro z ⟨hz,zi⟩
    rcases (show z=p ∨ z=b from hz) with rfl|rfl
    · exact ⟨Or.inl rfl,zi⟩
    · exact (bi zi).elim
  exact nx ((rep X).mpr (dm _ _ _ _ ao (fun _ => hm _ _ ib forced) ((rep A).mp ah)))

/-- A graph with pairwise incomparable open neighborhoods admits no one-bit cut
with two private vertices and an edge from a private to an exclusively exterior vertex. -/
theorem incomparableCut (G : SimpleGraph V)
    (inc : ∀ p q : V, p ≠ q → ∃ c, G.Adj q c ∧ ¬G.Adj p c)
    (I O : Set V) (p q b : V) (ne : p ≠ q) (po : p ∉ O) (qo : q ∉ O)
    (bi : b ∉ I) (pb : G.Adj p b) : ¬Factor G I O := by
  obtain ⟨c,qc,pc⟩ := inc p q ne
  exact privateObstruction G I O p b q c po bi qo pb qc pc

end PEqualNP.Outside.L_meta_9743.ExchangeCut
