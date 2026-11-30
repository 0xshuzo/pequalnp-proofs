import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605.Double

variable {I : Type} [DecidableEq I]

def turn (b : I → Bool) : I ⊕ I → I ⊕ I
  | .inl i => if b i then .inr i else .inl i
  | .inr i => if b i then .inl i else .inr i

theorem turn_turn (b : I → Bool) (x : I ⊕ I) : turn b (turn b x) = x := by
  cases x with
  | inl i => cases hb : b i <;> simp [turn,hb]
  | inr i => cases hb : b i <;> simp [turn,hb]

def flip (b : I → Bool) : Equiv.Perm (I ⊕ I) :=
  ⟨turn b, turn b, turn_turn b, turn_turn b⟩

def pack (p : Equiv.Perm I) (b : I → Bool) : Equiv.Perm (I ⊕ I) :=
  (flip b).trans (Equiv.sumCongr p (Equiv.refl I))

theorem pack_left (p : Equiv.Perm I) (b : I → Bool) (i : I) :
    pack p b (.inl i) = if b i then .inr i else .inl (p i) := by
  cases h : b i <;> simp [pack,flip,turn,h]

theorem pack_right (p : Equiv.Perm I) (b : I → Bool) (i : I) :
    pack p b (.inr i) = if b i then .inl (p i) else .inr i := by
  cases h : b i <;> simp [pack,flip,turn,h]

def bottom (q : Equiv.Perm (I ⊕ I)) : Prop :=
  ∀ j x, q x = .inr j → x = .inl j ∨ x = .inr j

def sideBit (q : Equiv.Perm (I ⊕ I)) (i : I) : Bool :=
  decide (q (.inl i) = .inr i)

theorem pin_right (q : Equiv.Perm (I ⊕ I)) (h : bottom q) (i : I) :
    q (turn (sideBit q) (.inr i)) = .inr i := by
  by_cases e : q (.inl i) = .inr i
  · simpa [turn,sideBit,e] using e
  · obtain ⟨x,hx⟩ := q.surjective (.inr i)
    rcases h i x hx with hi | hi
    · exact (e (hi ▸ hx)).elim
    · simpa [turn,sideBit,e] using (hi ▸ hx : q (.inr i) = .inr i)

def leftVal (q : Equiv.Perm (I ⊕ I)) (i : I) : I := Sum.elim id id (q (.inl i))

theorem left_eq (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) (i : I) :
    q (.inl i) = .inl (leftVal q i) := by
  cases he : q (.inl i) with
  | inl j => simp [leftVal,he]
  | inr j => exact (Sum.noConfusion (q.injective (he.trans (h j).symm)))

theorem symm_fix (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) (i : I) :
    q.symm (.inr i) = .inr i := by
  apply q.injective
  simp [h]

def leftPerm (q : Equiv.Perm (I ⊕ I)) (h : ∀ i, q (.inr i) = .inr i) : Equiv.Perm I where
  toFun := leftVal q
  invFun := leftVal q.symm
  left_inv i := by
    apply @Sum.inl.inj I I
    rw [← left_eq q.symm (symm_fix q h), ← left_eq q h]
    exact q.symm_apply_apply _
  right_inv i := by
    apply @Sum.inl.inj I I
    rw [← left_eq q h, ← left_eq q.symm (symm_fix q h)]
    exact q.apply_symm_apply _

theorem recover_pack (q : Equiv.Perm (I ⊕ I)) (hq : bottom q) :
    ∃ p : Equiv.Perm I, pack p (sideBit q) = q := by
  let b := sideBit q
  let r := (flip b).trans q
  have h : ∀ j, r (.inr j) = .inr j := pin_right q hq
  let p := leftPerm r h
  have eqr : r = Equiv.sumCongr p (Equiv.refl I) := by
    ext x
    cases x with
    | inl i => exact left_eq r h i
    | inr j => exact h j
  refine ⟨p,?_⟩
  ext x
  change Equiv.sumCongr p (Equiv.refl I) (turn b x) = q x
  rw [←eqr]
  change q (turn b (turn b x)) = q x
  rw [turn_turn]

theorem side_pack (p : Equiv.Perm I) (b : I → Bool) : sideBit (pack p b) = b := by
  funext i
  cases h : b i <;> simp [sideBit,pack_left,h]

theorem pack_injective {p q : Equiv.Perm I} {b c : I → Bool} (eq : pack p b = pack q c) :
    p = q ∧ b = c := by
  have h : b = c := by simpa only [side_pack] using congrArg sideBit eq
  subst c
  refine ⟨?_,rfl⟩
  ext i
  by_cases e : b i = true
  · have same := congrArg (fun (t : Equiv.Perm (I ⊕ I)) => t (.inr i)) eq
    simpa [pack_right,e] using same
  · have same := congrArg (fun (t : Equiv.Perm (I ⊕ I)) => t (.inl i)) eq
    simpa [pack_left,e] using same

end PEqualNP.Outside.L_meta_33605.Double
