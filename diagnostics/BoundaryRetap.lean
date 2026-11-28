import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.BoundaryRetap

variable {X : Type} [Preorder X]

def Inc (f : X → Prop) := ∀ ⦃x y⦄, x ≤ y → f x → f y

/-- A fixed one-inverter circuit has positive low and high clamps. Testing a
    monotone replacement for its inverted input needs only extremal rows. -/
theorem actual (f l u r : X → Prop) (P N : Set X)
    (br : ∀ x, (l x → f x) ∧ (f x → u x))
    (im : Inc l) (iu : Inc u) (ir : Inc r)
    (pm : ∀ p∈P, f p) (nm : ∀ n∈N, ¬ f n)
    (lower : ∀ x, f x → ∃ p∈P, p ≤ x)
    (upper : ∀ x, ¬ f x → ∃ n∈N, x ≤ n) :
    (∀ x, f x ↔ l x ∨ (u x ∧ r x)) ↔
      (∀ p∈P, ¬ l p → r p) ∧ (∀ n∈N, u n → ¬ r n) := by
  classical
  constructor
  · intro h
    constructor
    · intro p hp hl
      exact ((h p).1 (pm p hp)).elim (fun ll => (hl ll).elim) And.right
    · exact fun n hn hu hr => nm n hn ((h n).2 (Or.inr ⟨hu,hr⟩))
  · rintro ⟨a,b⟩ x
    constructor
    · intro hx
      by_cases hl : l x
      · exact Or.inl hl
      · obtain ⟨p,hp,lt⟩ := lower x hx
        exact Or.inr ⟨(br x).2 hx,ir lt (a p hp (fun h => hl (im lt h)))⟩
    · rintro (hl | ⟨hu,hr⟩)
      · exact (br x).1 hl
      · by_contra nh
        obtain ⟨n,hn,lt⟩ := upper x nh
        exact b n hn (iu lt hu) (ir lt hr)

/-- The ordinary signal r can replace ¬h in every monotone context realizing
    f precisely when r corrects the errors of h on both boundary decks. -/
theorem universal (f h r : X → Prop) (P N : Set X)
    (mf : Inc f) (mh : Inc h) (mr : Inc r)
    (pm : ∀ p∈P, f p) (nm : ∀ n∈N, ¬ f n)
    (lower : ∀ x, f x → ∃ p∈P, p ≤ x)
    (upper : ∀ x, ¬ f x → ∃ n∈N, x ≤ n) :
    (∀ l u : X → Prop, Inc l → Inc u →
      (∀ x, (l x → f x) ∧ (f x → u x)) →
      (∀ x, f x ↔ l x ∨ (u x ∧ ¬ h x)) →
      ∀ x, f x ↔ l x ∨ (u x ∧ r x)) ↔
    (∀ p∈P, ¬ h p → r p) ∧ (∀ n∈N, h n → ¬ r n) := by
  classical
  constructor
  · intro H
    let l := fun x => f x ∧ h x
    let u := fun x => f x ∨ h x
    have ml : Inc l := fun _ _ le t => ⟨mf le t.1,mh le t.2⟩
    have mu : Inc u := fun _ _ le t => t.elim (fun a => Or.inl (mf le a)) (fun b => Or.inr (mh le b))
    have bracket : ∀ x, (l x → f x) ∧ (f x → u x) := fun _ => ⟨And.left,Or.inl⟩
    have original (x : X) : f x ↔ l x ∨ (u x ∧ ¬ h x) := by dsimp [l,u]; tauto
    obtain ⟨a,b⟩ := (actual f l u r P N bracket ml mu mr pm nm lower upper).1
      (H l u ml mu bracket original)
    exact ⟨fun p hp hn => a p hp (fun hl => hn hl.2),fun n hn ht => b n hn (Or.inr ht)⟩
  · rintro ⟨a,b⟩ l u ml mu bracket original
    apply (actual f l u r P N bracket ml mu mr pm nm lower upper).2
    constructor
    · intro p hp hl
      exact a p hp (((original p).1 (pm p hp)).resolve_left hl).2
    · intro n hn hu
      apply b n hn
      by_contra nh
      exact nm n hn ((original n).2 (Or.inr ⟨hu,nh⟩))

end PEqualNP.Outside.L_meta_9755.BoundaryRetap
