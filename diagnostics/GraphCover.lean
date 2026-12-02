import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_133.GraphCover

abbrev Edge := Fin 10
abbrev Mask := Fin 1024

def left (e : Edge) : Fin 5 := ![0,0,0,0,1,1,1,2,2,3] e
def right (e : Edge) : Fin 5 := ![1,2,3,4,2,3,4,3,4,4] e
def edgeSet (m : Mask) : Finset Edge := Finset.univ.filter (fun e => m.val.testBit e.val)
def touching (e f : Edge) : Bool :=
  left e == left f || left e == right f || right e == left f || right e == right f
def transversal (m : Mask) : Finset Edge :=
  Finset.univ.filter (fun e => ∀ f ∈ edgeSet m, touching e f = true)
def star (v : Fin 5) : Finset Edge :=
  Finset.univ.filter (fun e => left e = v ∨ right e = v)
def triangleFree (m : Mask) : Bool :=
  [19,37,73,134,266,524,176,336,608,896].all (fun t : Nat => m.val &&& t != t)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem profile : ∀ m : Mask, triangleFree m = true →
    (edgeSet m).card ≤ 6 ∧
    (5 ≤ (edgeSet m).card → (transversal m).card ≤ 1) ∧
    ((edgeSet m).card = 4 → 4 ≤ (transversal m).card →
      ∃ v : Fin 5, edgeSet m = star v ∧ transversal m = star v) := by
  decide +kernel

theorem three_masks (a b c : Mask)
    (fa : triangleFree a = true) (fb : triangleFree b = true) (fc : triangleFree c = true)
    (ab : edgeSet b ⊆ transversal a) (ac : edgeSet c ⊆ transversal a)
    (ba : edgeSet a ⊆ transversal b) (bc : edgeSet c ⊆ transversal b)
    (ca : edgeSet a ⊆ transversal c) (cb : edgeSet b ⊆ transversal c) :
    (edgeSet a).card + (edgeSet b).card + (edgeSet c).card ≤ 12 ∧
    ((edgeSet a).card + (edgeSet b).card + (edgeSet c).card = 12 →
      ∃ v : Fin 5, edgeSet a = star v ∧ edgeSet b = star v ∧ edgeSet c = star v) := by
  obtain ⟨a6, ah, astar⟩ := profile a fa
  obtain ⟨b6, bh, _⟩ := profile b fb
  obtain ⟨c6, ch, _⟩ := profile c fc
  have h1 := Finset.card_le_card ab
  have h2 := Finset.card_le_card ac
  have h3 := Finset.card_le_card ba
  have h4 := Finset.card_le_card bc
  have h5 := Finset.card_le_card ca
  have h6 := Finset.card_le_card cb
  by_cases bigA : 5 ≤ (edgeSet a).card
  · have := ah bigA
    constructor
    · omega
    · intro eq; exfalso; omega
  by_cases bigB : 5 ≤ (edgeSet b).card
  · have := bh bigB
    constructor
    · omega
    · intro eq; exfalso; omega
  by_cases bigC : 5 ≤ (edgeSet c).card
  · have := ch bigC
    constructor
    · omega
    · intro eq; exfalso; omega
  constructor
  · omega
  intro total
  have a4 : (edgeSet a).card = 4 := by omega
  have b4 : (edgeSet b).card = 4 := by omega
  have c4 : (edgeSet c).card = 4 := by omega
  obtain ⟨v, av, hit⟩ := astar a4 (by omega)
  rw [← av] at hit
  rw [hit] at ab ac
  exact ⟨v, av, (Finset.eq_of_subset_of_card_le ab (by omega)).trans av,
    (Finset.eq_of_subset_of_card_le ac (by omega)).trans av⟩

end PEqualNP.Outside.L_pcx_133.GraphCover
