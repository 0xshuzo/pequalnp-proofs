import PEqualNP.Defs

namespace PhpPairTail
variable {X : Type*}

structure Tail (previous root admitA admitB rawA rawB affA affB : X → Prop) where
  cover : ∀ x, previous x ∨ root x ∨ (rawA x ∧ affA x) ∨ (rawB x ∧ affB x)
  sideA : ∀ x, affA x → admitA x
  sideB : ∀ x, affB x → admitB x
  historyA : ∀ x, affA x → previous x ∨ rawA x
  historyB : ∀ x, affB x → previous x ∨ rawB x ∨ (rawA x ∧ affA x)

def rightOK (r side : X → Prop) (x : X) : Prop := r x ∧ side x

theorem forcedA {p r m n a b s t : X → Prop} (h : Tail p r m n a b s t) {x : X}
    (ep : ¬p x) (er : ¬r x) (other : ¬rightOK b n x) : s x := by
  rcases h.cover x with old | root | ⟨_,left⟩ | ⟨raw,right⟩
  · exact False.elim (ep old)
  · exact False.elim (er root)
  · exact left
  · exact False.elim (other ⟨raw,h.sideB _ right⟩)

theorem forcedB {p r m n a b s t : X → Prop} (h : Tail p r m n a b s t) {x : X}
    (ep : ¬p x) (er : ¬r x) (other : ¬rightOK a m x) : t x := by
  rcases h.cover x with old | root | ⟨raw,left⟩ | ⟨_,right⟩
  · exact False.elim (ep old)
  · exact False.elim (er root)
  · exact False.elim (other ⟨raw,h.sideA _ left⟩)
  · exact right

inductive Span (op : X → X → X → X) (seed : X → Prop) : X → Prop where
  | input {x} : seed x → Span op seed x
  | join {x y z} : Span op seed x → Span op seed y → Span op seed z → Span op seed (op x y z)

theorem foldSpan {op : X → X → X → X} {seed flat : X → Prop}
    (input : ∀ x, seed x → flat x)
    (closed : ∀ x y z, flat x → flat y → flat z → flat (op x y z)) {x}
    (tree : Span op seed x) : flat x := by
  induction tree with
  | input a => exact input _ a
  | join a b c ih jh kh => exact closed _ _ _ ih jh kh

/-- These conclusions apply even when the earlier region contains several
unknown shared sites. Seed points can combine proper ownership with points
forced by the two alternatives at the actual root. -/
theorem obstruction {p r m n a b s t pa pb : X → Prop} (op : X → X → X → X)
    (h : Tail p r m n a b s t) (priA : ∀ x, pa x → s x) (priB : ∀ x, pb x → t x)
    (ca : ∀ x y z, s x → s y → s z → s (op x y z))
    (cb : ∀ x y z, t x → t y → t z → t (op x y z)) :
    (∀ x, Span op (fun y => pa y ∨ (¬p y ∧ ¬r y ∧ ¬rightOK b n y)) x →
      m x ∧ (p x ∨ a x)) ∧
    (∀ x, Span op (fun y => pb y ∨ (¬p y ∧ ¬r y ∧ ¬rightOK a m y)) x →
      n x ∧ (p x ∨ b x ∨ rightOK a m x)) := by
  constructor
  · intro x hx
    have hit : s x := foldSpan (fun y hy => hy.elim (priA y)
      (fun z => forcedA h z.1 z.2.1 z.2.2)) ca hx
    exact ⟨h.sideA x hit,h.historyA x hit⟩
  · intro x hx
    have hit : t x := foldSpan (fun y hy => hy.elim (priB y)
      (fun z => forcedB h z.1 z.2.1 z.2.2)) cb hx
    refine ⟨h.sideB x hit,?_⟩
    rcases h.historyB x hit with old | own | ⟨raw,hs⟩
    · exact Or.inl old
    · exact Or.inr (Or.inl own)
    · exact Or.inr (Or.inr ⟨raw,h.sideA _ hs⟩)

/-- Among boards escaping both the root and the prefix, a portfolio which
neither site can cover by itself must meet each of the two possible sites. -/
theorem portfolio {p r m n a b s t : X → Prop} (h : Tail p r m n a b s t) (xs : List X)
    (outside : ∀ x ∈ xs, ¬p x ∧ ¬r x)
    (uncovered : (∃ x ∈ xs, ¬rightOK a m x) ∧ (∃ x ∈ xs, ¬rightOK b n x)) :
    (∃ x ∈ xs, rightOK a m x) ∧ ∃ x ∈ xs, rightOK b n x := by
  obtain ⟨⟨u,hu,missA⟩,⟨v,hv,missB⟩⟩ := uncovered
  constructor
  · rcases h.cover v with e | e | e | e
    · exact False.elim ((outside v hv).1 e)
    · exact False.elim ((outside v hv).2 e)
    · exact ⟨v,hv,e.1,h.sideA _ e.2⟩
    · exact False.elim (missB ⟨e.1,h.sideB _ e.2⟩)
  · rcases h.cover u with e | e | e | e
    · exact False.elim ((outside u hu).1 e)
    · exact False.elim ((outside u hu).2 e)
    · exact False.elim (missA ⟨e.1,h.sideA _ e.2⟩)
    · exact ⟨u,hu,e.1,h.sideB _ e.2⟩
end PhpPairTail
