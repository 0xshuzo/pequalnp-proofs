import PEqualNP.Defs

namespace Grant9792.ShoreAnchor

/-- A safe product of disjunctions must miss each independent shore in one factor. -/
theorem pureShore {V : Type} (G : SimpleGraph V) (L : V → Bool)
    (same : ∀ a b, L a=L b → ¬G.Adj a b) (F : Fin 3 → V → Prop)
    (safe : ∀ on : V → Prop, (∀ k, ∃ v, F k v ∧ on v) →
        ∃ a b, G.Adj a b ∧ on a ∧ on b) (s : Bool) :
    ∃ k, ∀ v, F k v → L v ≠ s := by
  classical
  by_contra! h
  have allHit : ∀ k, ∃v, F k v ∧ L v = s := by
    intro k
    simpa using h k
  obtain ⟨a,b,ab,ha,hb⟩ := safe (fun v => L v=s) allHit
  exact same a b (ha.trans hb.symm) ab

/-- X and Y are the two shore-pure masks, W is the third mask. A non-star
dyad profile anchors X and Y at opposite endpoints of one actual edge. -/
theorem anchors {U V : Type} (edge : U → V → Prop)
    (square : ∀ {a c b d}, a≠c → b≠d → edge a b → edge a d → edge c b → edge c d → False)
    (X : U → Prop) (Y : V → Prop) (W : U → Prop) (Z : V → Prop)
    (safe : ∀ i j, X i → Y j → (W i ∨ Z j) → edge i j)
    {a c : U} {b d : V} (ac : a≠c) (bd : b≠d)
    (ha : X a) (hb : Y b) (hc : X c) (hd : Y d)
    (first : W a ∨ Z b) (second : W c ∨ Z d) :
    ∃ u v, X u ∧ W u ∧ Y v ∧ Z v ∧ edge u v ∧
        (∀ i, X i → edge i v) ∧ (∀ j, Y j → edge u j) := by
  have left (wa : W a) (wc : W c) : False :=
    square ac bd (safe a b ha hb (Or.inl wa)) (safe a d ha hd (Or.inl wa))
      (safe c b hc hb (Or.inl wc)) (safe c d hc hd (Or.inl wc))
  have right (zb : Z b) (zd : Z d) : False :=
    square ac bd (safe a b ha hb (Or.inr zb)) (safe a d ha hd (Or.inr zd))
      (safe c b hc hb (Or.inr zb)) (safe c d hc hd (Or.inr zd))
  have make (i : U) (j : V) (hi : X i) (wi : W i) (hj : Y j) (zj : Z j) :
      X i ∧ W i ∧ Y j ∧ Z j ∧ edge i j ∧
        (∀ k, X k → edge k j) ∧ (∀ k, Y k → edge i k) :=
    ⟨hi,wi,hj,zj,safe i j hi hj (Or.inl wi),fun k hk => safe k j hk hj (Or.inr zj),
      fun k hk => safe i k hi hk (Or.inl wi)⟩
  rcases first with wa|zb <;> rcases second with wc|zd
  · exact False.elim (left wa wc)
  · exact ⟨a,d,make a d ha wa hd zd⟩
  · exact ⟨c,b,make c b hc wc hb zb⟩
  · exact False.elim (right zb zd)

/-- Every admissible raw member of the third factor must meet every pair
from the two shore-pure masks. -/
theorem allowed {U V : Type} (edge : U → V → Prop)
    (X W : U → Prop) (Y Z : V → Prop)
    (leftTriple : ∀ a x b, W a → X x → Y b → edge a b ∨ edge x b)
    (rightTriple : ∀ b x y, Z b → X x → Y y → edge x b ∨ edge x y) :
    (∀ a b, W a → Y b → ¬(∀ x, X x → edge x b) → edge a b) ∧
    (∀ b a, Z b → X a → ¬(∀ y, Y y → edge a y) → edge a b) := by
  classical
  constructor
  · intro a b wa yb no
    by_contra ab
    exact no (fun x hx => (leftTriple a x b wa hx yb).resolve_left ab)
  · intro b a zb xa no
    by_contra ab
    exact no (fun y hy => (rightTriple b a y zb xa hy).resolve_left ab)

end Grant9792.ShoreAnchor
