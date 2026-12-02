import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167.NineLeaves
abbrev Q := Fin 6
abbrev B := Fin 64
abbrev L := Fin 9
def read (b:B) (q:Q) := b.val.testBit q.val
def php32 (l:L) (b:B) : Bool :=
  if l.val<3 then !(b.val.testBit (2*l.val) || b.val.testBit (2*l.val+1))
  else
    let j := (l.val-3)%3
    let h := (l.val-3)/3
    let a := if j=0 then 1 else 2
    let d := if j=2 then 1 else 0
    b.val.testBit (2*a+h) && b.val.testBit (2*d+h)

inductive Tree where
  | leaf (l:L)
  | split (q:Q) (lo hi:Tree)
def Tree.out : Tree → B → L
  | .leaf l,_ => l
  | .split q lo hi,b => if read b q then hi.out b else lo.out b
def Tree.leaves : Tree → ℕ
  | .leaf _ => 1
  | .split _ lo hi => lo.leaves+hi.leaves
def Tree.labels : Tree → Finset L
  | .leaf l => {l}
  | .split _ lo hi => lo.labels ∪ hi.labels
theorem appears (t:Tree) (b:B) : t.out b ∈ t.labels := by
  induction t with
  | leaf l => simp [Tree.out,Tree.labels]
  | split q lo hi il ih =>
    cases h : read b q with
    | false => simpa [Tree.out,Tree.labels,h] using (Or.inl il : lo.out b ∈ lo.labels ∨ lo.out b ∈ hi.labels)
    | true => simpa [Tree.out,Tree.labels,h] using (Or.inr ih : hi.out b ∈ lo.labels ∨ hi.out b ∈ hi.labels)
theorem counted (t:Tree) : t.labels.card ≤ t.leaves := by
  induction t with
  | leaf l => simp [Tree.labels,Tree.leaves]
  | split q lo hi il ih => exact (Finset.card_union_le lo.labels hi.labels).trans (Nat.add_le_add il ih)

def needs (q:Q) (v:Bool) : Finset L :=
  Finset.univ.filter fun l => ∃ b:B, read b q=v ∧ ∀ j:L, php32 j b=true ↔ j=l
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem root_count : ∀ q:Q, (needs q false).card + (needs q true).card = 11 := by decide +kernel
theorem not_one : ∀ l:L, ∃ b:B, php32 l b=false := by decide +kernel
theorem charge (q:Q) (v:Bool) (t:Tree) (ok : ∀ b:B, read b q=v → php32 (t.out b) b=true) :
    (needs q v).card ≤ t.leaves := by
  apply le_trans (Finset.card_le_card (t := t.labels) ?_) (counted t)
  intro l hl
  obtain ⟨_,b,hv,only⟩ := Finset.mem_filter.mp hl
  have eq := (only (t.out b)).mp (ok b hv)
  exact eq ▸ appears t b
theorem eleven (t:Tree) (ok : ∀ b:B, php32 (t.out b) b=true) : 11 ≤ t.leaves := by
  cases t with
  | leaf l =>
    obtain ⟨b,hb⟩ := not_one l
    have wrong := ok b
    change php32 l b=true at wrong
    rw [hb] at wrong
    contradiction
  | split q lo hi =>
    have left := charge q false lo (fun b h => by simpa [Tree.out,h] using ok b)
    have right := charge q true hi (fun b h => by simpa [Tree.out,h] using ok b)
    exact (root_count q) ▸ (Nat.add_le_add left right)
end PEqualNP.Outside.L_pcx_167.NineLeaves
