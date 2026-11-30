import PEqualNP.Defs
namespace Grant1796047130.Spill
variable {P L : Type}
def edge (E : P → L → Prop) (S : Set P) (T : Set L) :=
  ∃ p ∈ S, ∃ l ∈ T, E p l

theorem one_row {E : P → L → Prop} {X U : Set P} {Y V : Set L} {p : P} {y : L}
    (safe : ∀ S T, (∃ x ∈ S, x ∈ X) → (∃ l ∈ T, l ∈ Y) →
      (∃ x ∈ S, x ∈ U) → (∃ l ∈ T, l ∈ V) → edge E S T)
    (px : p ∈ X) (pu : p ∈ U) (yy : y ∈ Y) (miss : ¬ E p y) :
    ∀ v ∈ V, E p v := by
  intro v hv
  let S : Set P := fun x => x = p
  let T : Set L := fun l => l = y ∨ l = v
  obtain ⟨a,ha,b,hb,inc⟩ := safe S T ⟨p,rfl,px⟩ ⟨y,Or.inl rfl,yy⟩
    ⟨p,rfl,pu⟩ ⟨v,Or.inr rfl,hv⟩
  change a=p at ha
  change b=y ∨ b=v at hb
  subst a
  rcases hb with rfl|rfl
  · exact (miss inc).elim
  · exact inc

theorem buyers_agree {E : P → L → Prop} {U : Set P} {V : Set L}
    (sq : ∀ p q a b, E p a → E p b → E q a → E q b → p=q ∨ a=b)
    (many : ∃ a ∈ V, ∃ b ∈ V, a≠b)
    (can : ∀ p ∈ U, ∃ (X : Set P) (Y : Set L) (y : L),
      p ∈ X ∧ y ∈ Y ∧ ¬ E p y ∧
      (∀ S T, (∃ x ∈ S, x ∈ X) → (∃ l ∈ T, l ∈ Y) →
         (∃ x ∈ S, x ∈ U) → (∃ l ∈ T, l ∈ V) → edge E S T)) :
    ∀ p ∈ U, ∀ q ∈ U, p=q := by
  intro p hp q hq
  obtain ⟨X,Y,y,px,yy,miss,safe⟩ := can p hp
  obtain ⟨X',Y',y',qx,yy',miss',safe'⟩ := can q hq
  obtain ⟨a,ha,b,hb,ne⟩ := many
  have pc := one_row safe px hp yy miss
  have qc := one_row safe' qx hq yy' miss'
  exact (sq p q a b (pc a ha) (pc b hb) (qc a ha) (qc b hb)).resolve_right ne
end Grant1796047130.Spill
