import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737_JointExit

abbrev Sig (R : Type) := R → Prop
def below {R : Type} (a b : Sig R) := ∀ i, a i → b i
def op {R : Type} (k : Bool) (a b : Sig R) : Sig R :=
  if k then fun i => a i ∧ b i else fun i => a i ∨ b i

theorem comparableLeft {R : Type} (k : Bool) (a b : Sig R) :
    below (op k a b) a ∨ below a (op k a b) := by
  cases k
  · exact Or.inr (fun _ h => Or.inl h)
  · exact Or.inl (fun _ h => h.1)

theorem comparableRight {R : Type} (k : Bool) (a b : Sig R) :
    below (op k a b) b ∨ below b (op k a b) := by
  cases k
  · exact Or.inr (fun _ h => Or.inr h)
  · exact Or.inl (fun _ h => h.2)

theorem absorption {R : Type} {a b : Sig R} (h : below a b) :
    op true a b = a ∧ op false a b = b := by
  constructor
  · funext i
    apply propext
    exact ⟨And.left, fun ha => ⟨ha,h i ha⟩⟩
  · funext i
    apply propext
    exact ⟨fun h' => h'.elim (h i) id, Or.inr⟩

theorem exitIncomparable {R : Type} (old : Sig R → Prop) {a b : Sig R}
    (ha : ¬ old a) (hb : ¬ old b) (k : Bool) (hex : old (op k a b)) :
    ¬ below a b ∧ ¬ below b a := by
  constructor
  · intro h
    rcases absorption h with ⟨hm,hj⟩
    cases k
    · exact hb (hj ▸ hex)
    · exact ha (hm ▸ hex)
  · intro h
    have hm : op true a b = b := by
      funext i
      apply propext
      exact ⟨And.right, fun hb' => ⟨h i hb',hb'⟩⟩
    have hj : op false a b = a := by
      funext i
      apply propext
      exact ⟨fun h' => h'.elim id (h i), Or.inl⟩
    cases k
    · exact ha (hj ▸ hex)
    · exact hb (hm ▸ hex)

theorem birth {R : Type} {old : Sig R → Prop} {a b x y : Sig R}
    (nc : ¬ below a b ∧ ¬ below b a) (k : Bool) (prod : op k x y = a)
    (hx : old x ∨ x = b) (hy : old y ∨ y = b) : old x ∧ old y := by
  constructor
  · rcases hx with h | eq
    · exact h
    have e := comparableLeft k x y
    rw [prod,eq] at e
    exact (e.elim nc.1 nc.2).elim
  · rcases hy with h | eq
    · exact h
    have e := comparableRight k x y
    rw [prod,eq] at e
    exact (e.elim nc.1 nc.2).elim

end PEqualNP.Outside.L_meta_9737_JointExit
