import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_tree_certificate
inductive QueryTree (Q L : Type) where
  | leaf : L → QueryTree Q L
  | node : Q → QueryTree Q L → QueryTree Q L → QueryTree Q L

variable {X Q L : Type} [DecidableEq X] [DecidableEq L]

def side (ask : Q → X → Bool) (S : Finset X) (q : Q) (b : Bool) : Finset X :=
  S.filter (fun x => ask q x=b)

def QueryTree.output (ask : Q → X → Bool) : QueryTree Q L → X → L
  | .leaf l, _ => l
  | .node q u v, x => if ask q x then v.output ask x else u.output ask x

def QueryTree.leaves : QueryTree Q L → ℕ
  | .leaf _ => 1
  | .node _ u v => u.leaves+v.leaves

theorem side_union (ask : Q → X → Bool) (S : Finset X) (q : Q) :
    side ask S q false ∪ side ask S q true=S := by
  ext x
  cases h : ask q x <;> simp [side,h]

theorem label_count_split (label : X → L) (ask : Q → X → Bool) (S : Finset X) (q : Q) :
    (S.image label).card≤((side ask S q false).image label).card+((side ask S q true).image label).card := by
  conv_lhs => rw [← side_union ask S q,Finset.image_union]
  exact Finset.card_union_le _ _

/-- Only cells with a stronger-than-label-count price require recorded binary split checks. -/
structure Certificate (label : X → L) (ask : Q → X → Bool) where
  price : Finset X → ℕ
  coversLabelCount : ∀ S, (S.image label).card≤price S
  terminal : ∀ S l, (∀ x∈S, label x=l) → price S≤1
  checkEntry : ∀ S q, (S.image label).card<price S →
    (side ask S q false).Nonempty → (side ask S q true).Nonempty →
    price S≤price (side ask S q false)+price (side ask S q true)

theorem Certificate.all_splits {label : X → L} {ask : Q → X → Bool} (k : Certificate label ask)
    (S : Finset X) (q : Q) : k.price S≤k.price (side ask S q false)+k.price (side ask S q true) := by
  have join := side_union ask S q
  by_cases left : (side ask S q false).Nonempty
  · by_cases right : (side ask S q true).Nonempty
    · by_cases extra : (S.image label).card<k.price S
      · exact k.checkEntry S q extra left right
      · have lb := label_count_split label ask S q
        have l := k.coversLabelCount (side ask S q false)
        have r := k.coversLabelCount (side ask S q true)
        omega
    · have nil : side ask S q true=∅ := by
        by_contra h;exact right (Finset.nonempty_iff_ne_empty.mpr h)
      rw [nil,Finset.union_empty] at join
      rw [join];omega
  · have nil : side ask S q false=∅ := by
      by_contra h;exact left (Finset.nonempty_iff_ne_empty.mpr h)
    rw [nil,Finset.empty_union] at join
    rw [join];omega

theorem Certificate.lower {label : X → L} {ask : Q → X → Bool} (k : Certificate label ask)
    (t : QueryTree Q L) (S : Finset X) (correct : ∀ x∈S,t.output ask x=label x) :
    k.price S≤t.leaves := by
  induction t generalizing S with
  | leaf l =>
    exact k.terminal S l (fun x h => (correct x h).symm)
  | node q u v ihu ihv =>
    have l := ihu (side ask S q false) (by
      intro x m
      obtain ⟨hit,a⟩ := Finset.mem_filter.mp m
      simpa [QueryTree.output,a] using correct x hit)
    have r := ihv (side ask S q true) (by
      intro x m
      obtain ⟨hit,a⟩ := Finset.mem_filter.mp m
      simpa [QueryTree.output,a] using correct x hit)
    exact (k.all_splits S q).trans (Nat.add_le_add l r)
end PEqualNP.Outside.L_pcx_134_tree_certificate
