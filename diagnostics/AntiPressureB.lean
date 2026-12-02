import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.Antipodal
open Finset
abbrev Point := Fin 25
abbrev Line := Fin 30
abbrev Box := Finset Point × Finset Line
def rows : Array Nat := #[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def flip (i : Point) : Point := (#[0,4,3,2,1,20,24,23,22,21,15,19,18,17,16,10,14,13,12,11,5,9,8,7,6] : Array Point)[i.val]!
def flipL (j : Line) : Line := (#[0,4,3,2,1,5,9,8,7,6,10,14,13,12,11,15,19,18,17,16,20,24,23,22,21,25,29,28,27,26] : Array Line)[j.val]!
def inc (p : Point) (j : Line) : Bool := rows[p.val]!.testBit j.val
def flags : Finset (Point × Line) := univ.filter fun f => inc f.1 f.2 = false ∧ inc (flip f.1) f.2 = true
def marked (B : Box) : Finset (Point × Line) := flags.filter fun f => f.1 ∈ B.1 ∧ f.2 ∈ B.2
def legal (B : Box) := ∀ p ∈ B.1, ∀ j ∈ B.2, inc p j = false
def symmetricP (B : Box) := ∀ p ∈ B.1, flip p ∈ B.1
def symmetricL (B : Box) := ∀ j ∈ B.2, flipL j ∈ B.2
set_option maxRecDepth 8192 in
theorem board_size : flags.card = 120 := by decide +kernel
theorem covariance : ∀ (p : Point) (j : Line), inc (flip p) j = inc p (flipL j) := by decide +kernel
theorem asymmetric {B : Box} (ok : legal B) (active : (marked B).Nonempty) :
    ¬ symmetricP B ∧ ¬ symmetricL B := by
  obtain ⟨f,h⟩ := active
  obtain ⟨mf,hp,hl⟩ := mem_filter.mp h
  have yes := (mem_filter.mp mf).2.2
  constructor
  · intro sym
    have no := ok (flip f.1) (sym f.1 hp) f.2 hl
    simp [no] at yes
  · intro sym
    have no := ok f.1 hp (flipL f.2) (sym f.2 hl)
    rw [covariance,no] at yes
    contradiction
def live {k : Nat} (B : Fin k → Box) : Finset (Fin k) := univ.filter fun i => (marked (B i)).Nonempty
theorem pressure {k : Nat} (B : Fin k → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2) :
    120 ≤ ∑ i ∈ live B, (marked (B i)).card := by
  have sub : flags ⊆ (live B).biUnion (fun i => marked (B i)) := by
    intro f mf
    obtain ⟨i,p,j⟩ := cover f.1 f.2 (mem_filter.mp mf).2.1
    have hit : f ∈ marked (B i) := mem_filter.mpr ⟨mf,p,j⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨f,hit⟩⟩,hit⟩
  rw [← board_size]
  exact (card_le_card sub).trans (card_biUnion_le)
theorem nine_of_fourteen {k : Nat} (B : Fin k → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2)
    (cap : ∀ i, (marked (B i)).card ≤ 14) : 9 ≤ (live B).card := by
  have a := pressure B cover
  have b := sum_le_sum (s := live B) (fun i _ => cap i)
  simp only [sum_const, nsmul_eq_mul] at b
  change (∑ i ∈ live B, (marked (B i)).card) ≤ (live B).card * 14 at b
  omega
theorem eight_in_one (B : Fin 15 → Box)
    (cover : ∀ p j, inc p j = false → ∃ i, p ∈ (B i).1 ∧ j ∈ (B i).2) :
    ∃ i, 8 ≤ (marked (B i)).card := by
  by_contra! h
  have a := pressure B cover
  have b := sum_le_sum (s := live B) (fun i _ => Nat.le_of_lt_succ (h i))
  have c := card_le_univ (live B)
  simp only [sum_const, nsmul_eq_mul] at b
  simp only [Fintype.card_fin] at c
  change (∑ i ∈ live B, (marked (B i)).card) ≤ (live B).card * 7 at b
  omega
end PEqualNP.Outside.L_meta_10025.Antipodal
