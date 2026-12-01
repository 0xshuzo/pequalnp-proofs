import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.OddMerge
variable {R S : Type}
abbrev Rel (R S : Type) := R → S → Prop
def hit (G : Rel R S) (X : R → Prop) (Y : S → Prop) := ∃ r s, X r ∧ Y s ∧ G r s
def blur (G : Rel R S) (e : R × R) (r : R) (s : S) :=
  G r s ∨ (r=e.1 ∧ G e.2 s) ∨ (r=e.2 ∧ G e.1 s)
def crossing (X D : R → Prop) (e : R × R) :=
  (X e.1 ∧ D e.2) ∨ (X e.2 ∧ D e.1)
def dark (G : Rel R S) (Y : S → Prop) (r : R) := ∃ s,Y s ∧ G r s
def uncolorable (E : Set (R × R)) :=
  ∀ c : R → Prop, ¬∀ e∈E, (c e.1 ∧ ¬c e.2) ∨ (c e.2 ∧ ¬c e.1)

theorem blurHit (G : Rel R S) (e : R × R) (X : R → Prop) (Y : S → Prop) :
    hit (blur G e) X Y ↔ hit G X Y ∨ crossing X (dark G Y) e := by
  constructor
  · rintro ⟨r,s,x,y,h | ⟨rfl,h⟩ | ⟨rfl,h⟩⟩
    · exact Or.inl ⟨r,s,x,y,h⟩
    · exact Or.inr (Or.inl ⟨x,s,y,h⟩)
    · exact Or.inr (Or.inr ⟨x,s,y,h⟩)
  · rintro (⟨r,s,x,y,g⟩|⟨x,s,y,g⟩|⟨x,s,y,g⟩)
    · exact ⟨r,s,x,y,Or.inl g⟩
    · exact ⟨e.1,s,x,y,Or.inr (Or.inl ⟨rfl,g⟩)⟩
    · exact ⟨e.2,s,x,y,Or.inr (Or.inr ⟨rfl,g⟩)⟩

theorem productExact (G : Rel R S) (E : Set (R × R)) (odd : uncolorable E)
    (X : R → Prop) (Y : S → Prop) :
    (∀ e∈E, hit (blur G e) X Y) ↔ hit G X Y := by
  classical
  constructor
  · intro all
    by_contra miss
    have forb {r} (d : dark G Y r) : ¬X r := by
      obtain ⟨s,y,g⟩ := d
      exact fun x => miss ⟨r,s,x,y,g⟩
    apply odd X
    intro e he
    rcases ((blurHit G e X Y).mp (all e he)).resolve_left miss with h|h
    · exact Or.inl ⟨h.1,forb h.2⟩
    · exact Or.inr ⟨h.1,forb h.2⟩
  · intro h e _
    exact (blurHit G e X Y).mpr (Or.inl h)

theorem triangle (a b c : R) :
    uncolorable ({(a,b),(b,c),(c,a)} : Set (R × R)) := by
  classical
  intro col h
  have ab := h (a,b) (by simp)
  have bc := h (b,c) (by simp)
  have ca := h (c,a) (by simp)
  simp only at ab bc ca
  tauto

def vertices (E : Set (R × R)) (r : R) := ∃ e∈E, e.1=r ∨ e.2=r
def privateColumns (G : Rel R S) (E : Set (R × R)) :=
  ∀ r, vertices E r → ∃ s, G r s ∧ ∀ u, vertices E u → G u s → u=r

theorem privateConverse (G : Rel R S) (E : Set (R × R)) (priv : privateColumns G E)
    (ok : ∀ X Y, (∀ e∈E, hit (blur G e) X Y) → hit G X Y) : uncolorable E := by
  classical
  intro c cut
  let X := fun r => vertices E r ∧ c r
  let Y := fun s => ∃ r, vertices E r ∧ ¬c r ∧ G r s ∧ ∀ u, vertices E u → G u s → u=r
  have darkSide (r) (vr : vertices E r) (nc : ¬c r) : dark G Y r := by
    obtain ⟨s,rs,one⟩ := priv r vr
    exact ⟨s,⟨r,vr,nc,rs,one⟩,rs⟩
  have reach : ∀ e∈E, hit (blur G e) X Y := by
    intro e he
    have va : vertices E e.1 := ⟨e,he,Or.inl rfl⟩
    have vb : vertices E e.2 := ⟨e,he,Or.inr rfl⟩
    apply (blurHit G e X Y).mpr
    rcases cut e he with h|h
    · exact Or.inr (Or.inl ⟨⟨va,h.1⟩,darkSide _ vb h.2⟩)
    · exact Or.inr (Or.inr ⟨⟨vb,h.1⟩,darkSide _ va h.2⟩)
  obtain ⟨u,s,⟨vu,cu⟩,⟨r,vr,nc,rs,one⟩,g⟩ := ok X Y reach
  exact nc ((one u vu g) ▸ cu)

end PEqualNP.Outside.L_meta_9743.OddMerge
