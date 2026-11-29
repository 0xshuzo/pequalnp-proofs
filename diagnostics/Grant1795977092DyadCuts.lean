import PEqualNP.Defs
namespace DyadNormalizer
variable {V : Type}
abbrev PairSet (V : Type) := Set (V × V)
def hit (a : Set V) : PairSet V := {x | x.1 ∈ a ∨ x.2 ∈ a}
def cross (a b : Set V) : PairSet V :=
  {x | (x.1 ∈ a ∧ x.2 ∈ b) ∨ (x.2 ∈ a ∧ x.1 ∈ b)}
theorem hit_mono {a b : Set V} (sub : a ⊆ b) : hit a ⊆ hit b := by
  intro x hx
  exact Or.imp (@sub _) (@sub _) hx
theorem hit_union (a b : Set V) : hit (a ∪ b) = hit a ∪ hit b := by
  ext x
  change ((x.1 ∈ a ∨ x.1 ∈ b) ∨ x.2 ∈ a ∨ x.2 ∈ b) ↔
    ((x.1 ∈ a ∨ x.2 ∈ a) ∨ x.1 ∈ b ∨ x.2 ∈ b)
  tauto
theorem split_hits {a b : Set V} (apart : ∀ x, x ∈ a → x ∈ b → False) :
    hit a ∩ hit b = cross a b := by
  ext x
  constructor
  · rintro ⟨(x1|x2),(y1|y2)⟩
    · exact False.elim (apart _ x1 y1)
    · exact Or.inl ⟨x1,y2⟩
    · exact Or.inr ⟨x2,y1⟩
    · exact False.elim (apart _ x2 y2)
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨Or.inl p,Or.inr q⟩
    · exact ⟨Or.inr p,Or.inl q⟩

-- Old wires keep only singleton values and dyad values; their values on larger
-- inputs, chronology and fan-out are unrestricted by this representation.
structure Port (V : Type) where
  singles : Set V
  dyads : PairSet V
def leaf (v : V) : Port V := ⟨{v},hit {v}⟩
def join (p q : Port V) : Port V := ⟨p.singles ∪ q.singles,p.dyads ∪ q.dyads⟩
def meet (p q : Port V) : Port V := ⟨p.singles ∩ q.singles,p.dyads ∩ q.dyads⟩
def OrderedCut (E : PairSet V) (a b : Set V) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨ ((∀ x, x ∈ a → x ∈ b → False) ∧ cross a b ⊆ E)

-- Normal executions buy one pure union, safe product, safe union or final
-- output join per step. An alias spends no physical gate.
inductive Normal (E : PairSet V) : Nat → Set (Set V) → Set (PairSet V) → PairSet V → Prop
| start : Normal E 0 (Set.range fun v : V => ({v} : Set V)) ∅ ∅
| skip {k P D F} : Normal E k P D F → Normal E (k+1) P D F
| rawOr {k P D F a b} : Normal E k P D F → a ∈ P → b ∈ P →
    Normal E (k+1) (insert (a ∪ b) P) D F
| product {k P D F a b} : Normal E k P D F → a ∈ P → b ∈ P →
    (∀ x, x ∈ a → x ∈ b → False) → cross a b ⊆ E →
    Normal E (k+1) P (insert (cross a b) D) F
| safeOr {k P D F a b} : Normal E k P D F → a ∈ D → b ∈ D →
    Normal E (k+1) P (insert (a ∪ b) D) F
| emit {k P D F a} : Normal E k P D F → a ∈ D → Normal E (k+1) P D (F ∪ a)

theorem safeOutputs {E : PairSet V} {k P D F} (n : Normal E k P D F) :
    F ⊆ E ∧ ∀ d ∈ D, d ⊆ E := by
  induction n with
  | start => simp
  | skip _ ih => exact ih
  | rawOr _ _ _ ih => exact ih
  | product _ _ _ _ legal ih =>
    exact ⟨ih.1,fun d hd => (Set.mem_insert_iff.mp hd).elim (fun eq => eq.symm ▸ legal) (ih.2 d)⟩
  | safeOr _ ha hb ih =>
    exact ⟨ih.1,fun d hd => (Set.mem_insert_iff.mp hd).elim
      (fun eq => eq.symm ▸ Set.union_subset (ih.2 _ ha) (ih.2 _ hb)) (ih.2 d)⟩
  | emit _ ha ih => exact ⟨Set.union_subset ih.1 (ih.2 _ ha),ih.2⟩
end DyadNormalizer
