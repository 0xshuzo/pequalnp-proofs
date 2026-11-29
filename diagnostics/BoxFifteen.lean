import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9246.NineBoard
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 4).all fun h => (List.finRange 5).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 5).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3)]
def outside : X := ![0,1,3,3,2]
end PEqualNP.Outside.L_meta_9246.NineBoard
namespace PEqualNP.Outside.L_meta_9246.BoxFifteen
open NineBoard
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def separate (A : Finset X) := ∀ w∈U,w∉S canonical → ∃j:V,∀ x∈A,bit x j ≠ bit w j
theorem descend {A T : Finset X} (sep : separate A) (inside : A ⊆ T) (w : X) (ok : w∈U ∧ w∉S canonical) : ∃ j:V, A ⊆ T.filter (fun x => bit x j ≠ bit w j) := by
  obtain ⟨j,m⟩ := sep w ok.1 ok.2
  exact ⟨j,fun x hx => Finset.mem_filter.mpr ⟨inside hx,m x hx⟩⟩
def r0 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,3,1],![0,1,0,2,3],![0,1,0,3,2],![0,1,1,2,3],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,2,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0]}
def wr0 : X := ![0,2,1,2,3]
theorem validr0 : wr0∈U ∧ wr0∉S canonical := by decide +kernel
theorem testr0 (j:V) : (r0.filter (fun x => bit x j ≠ bit wr0 j)).card ≤ 15 := by
  have table : ∀ j:V, (r0.filter (fun x => bit x j ≠ bit wr0 j)).card ≤ 15 := by decide +kernel
  exact table j
theorem feer0 {A : Finset X} (sep : separate A) (inside : A ⊆ r0) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr0 validr0
  exact le_trans (Finset.card_le_card hj) (testr0 j)
def r1 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,0,3,1,2],![0,0,3,2,1],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,2,3,0,1],![0,2,3,1,0],![0,3,0,1,2],![0,3,0,2,1],![0,3,1,0,2],![0,3,1,2,0],![0,3,2,0,1],![0,3,2,1,0]}
def wr1 : X := ![0,2,1,1,3]
theorem validr1 : wr1∈U ∧ wr1∉S canonical := by decide +kernel
theorem testr1 (j:V) : (r1.filter (fun x => bit x j ≠ bit wr1 j)).card ≤ 15 := by
  have table : ∀ j:V, (r1.filter (fun x => bit x j ≠ bit wr1 j)).card ≤ 15 := by decide +kernel
  exact table j
theorem feer1 {A : Finset X} (sep : separate A) (inside : A ⊆ r1) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr1 validr1
  exact le_trans (Finset.card_le_card hj) (testr1 j)
def r2 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,1,0,2,3],![0,1,0,3,2],![0,1,1,2,3],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,1,3],![0,1,2,2,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0]}
def wr2 : X := ![0,2,1,2,3]
theorem validr2 : wr2∈U ∧ wr2∉S canonical := by decide +kernel
theorem testr2 (j:V) : (r2.filter (fun x => bit x j ≠ bit wr2 j)).card ≤ 15 := by
  have table : ∀ j:V, (r2.filter (fun x => bit x j ≠ bit wr2 j)).card ≤ 15 := by decide +kernel
  exact table j
theorem feer2 {A : Finset X} (sep : separate A) (inside : A ⊆ r2) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr2 validr2
  exact le_trans (Finset.card_le_card hj) (testr2 j)
def r3 : Finset X := {![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,1,0,3,2],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,1,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,3,0,1,2],![0,3,1,0,2],![0,3,2,0,1],![0,3,2,1,0]}
def wr3 : X := ![0,2,1,1,3]
theorem validr3 : wr3∈U ∧ wr3∉S canonical := by decide +kernel
theorem testr3 (j:V) : (r3.filter (fun x => bit x j ≠ bit wr3 j)).card ≤ 15 := by
  have table : ∀ j:V, (r3.filter (fun x => bit x j ≠ bit wr3 j)).card ≤ 15 := by decide +kernel
  exact table j
theorem feer3 {A : Finset X} (sep : separate A) (inside : A ⊆ r3) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr3 validr3
  exact le_trans (Finset.card_le_card hj) (testr3 j)
def r4 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,3,1],![0,1,0,2,3],![0,1,0,3,2],![0,1,1,2,3],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,2,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,3,0,2,1],![0,3,1,0,2],![0,3,1,2,0],![0,3,2,0,1]}
def wr4 : X := ![0,3,1,2,1]
theorem validr4 : wr4∈U ∧ wr4∉S canonical := by decide +kernel
theorem testr4 (j:V) : (r4.filter (fun x => bit x j ≠ bit wr4 j)).card ≤ 15 ∨ (r4.filter (fun x => bit x j ≠ bit wr4 j)) ⊆ r0 := by
  have table : ∀ j:V, (r4.filter (fun x => bit x j ≠ bit wr4 j)).card ≤ 15 ∨ (r4.filter (fun x => bit x j ≠ bit wr4 j)) ⊆ r0 := by decide +kernel
  exact table j
theorem feer4 {A : Finset X} (sep : separate A) (inside : A ⊆ r4) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr4 validr4
  rcases testr4 j with paid|h0
  · exact le_trans (Finset.card_le_card hj) paid
  · exact feer0 sep (Finset.Subset.trans hj h0)
def r5 : Finset X := {![0,0,1,3,2],![0,0,2,3,1],![0,0,3,1,2],![0,0,3,2,1],![0,1,0,3,2],![0,1,1,3,2],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,3,0,2],![0,1,3,1,2],![0,1,3,2,0],![0,1,3,2,1],![0,2,0,3,1],![0,2,1,3,0],![0,2,3,0,1],![0,2,3,1,0],![0,3,0,1,2],![0,3,0,2,1],![0,3,1,0,2],![0,3,1,2,0],![0,3,2,0,1],![0,3,2,1,0]}
def wr5 : X := ![0,1,3,3,2]
theorem validr5 : wr5∈U ∧ wr5∉S canonical := by decide +kernel
theorem testr5 (j:V) : (r5.filter (fun x => bit x j ≠ bit wr5 j)).card ≤ 15 := by
  have table : ∀ j:V, (r5.filter (fun x => bit x j ≠ bit wr5 j)).card ≤ 15 := by decide +kernel
  exact table j
theorem feer5 {A : Finset X} (sep : separate A) (inside : A ⊆ r5) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr5 validr5
  exact le_trans (Finset.card_le_card hj) (testr5 j)
def r6 : Finset X := {![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,0,3,1,2],![0,1,0,3,2],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,1,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,1,3,0,2],![0,1,3,1,2],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,2,3,0,1],![0,2,3,1,0],![0,3,0,1,2],![0,3,1,0,2],![0,3,2,0,1],![0,3,2,1,0]}
def wr6 : X := ![0,1,3,3,2]
theorem validr6 : wr6∈U ∧ wr6∉S canonical := by decide +kernel
theorem testr6 (j:V) : (r6.filter (fun x => bit x j ≠ bit wr6 j)).card ≤ 15 ∨ (r6.filter (fun x => bit x j ≠ bit wr6 j)) ⊆ r3 := by
  have table : ∀ j:V, (r6.filter (fun x => bit x j ≠ bit wr6 j)).card ≤ 15 ∨ (r6.filter (fun x => bit x j ≠ bit wr6 j)) ⊆ r3 := by decide +kernel
  exact table j
theorem feer6 {A : Finset X} (sep : separate A) (inside : A ⊆ r6) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr6 validr6
  rcases testr6 j with paid|h0
  · exact le_trans (Finset.card_le_card hj) paid
  · exact feer3 sep (Finset.Subset.trans hj h0)
def r7 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,1,0,2,3],![0,1,0,3,2],![0,1,1,2,3],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,1,3],![0,1,2,2,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,3,0,1,2],![0,3,0,2,1],![0,3,1,0,2],![0,3,1,2,0],![0,3,2,0,1],![0,3,2,1,0]}
def wr7 : X := ![0,3,2,1,3]
theorem validr7 : wr7∈U ∧ wr7∉S canonical := by decide +kernel
theorem testr7 (j:V) : (r7.filter (fun x => bit x j ≠ bit wr7 j)).card ≤ 15 ∨ (r7.filter (fun x => bit x j ≠ bit wr7 j)) ⊆ r2 ∨ (r7.filter (fun x => bit x j ≠ bit wr7 j)) ⊆ r4 := by
  have table : ∀ j:V, (r7.filter (fun x => bit x j ≠ bit wr7 j)).card ≤ 15 ∨ (r7.filter (fun x => bit x j ≠ bit wr7 j)) ⊆ r2 ∨ (r7.filter (fun x => bit x j ≠ bit wr7 j)) ⊆ r4 := by decide +kernel
  exact table j
theorem feer7 {A : Finset X} (sep : separate A) (inside : A ⊆ r7) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr7 validr7
  rcases testr7 j with paid|h0|h1
  · exact le_trans (Finset.card_le_card hj) paid
  · exact feer2 sep (Finset.Subset.trans hj h0)
  · exact feer4 sep (Finset.Subset.trans hj h1)
def r8 : Finset X := {![0,0,1,2,3],![0,0,1,3,2],![0,0,2,1,3],![0,0,2,3,1],![0,0,3,1,2],![0,0,3,2,1],![0,1,0,2,3],![0,1,0,3,2],![0,1,1,2,3],![0,1,1,3,2],![0,1,2,0,3],![0,1,2,1,3],![0,1,2,2,3],![0,1,2,3,0],![0,1,2,3,1],![0,1,2,3,2],![0,1,2,3,3],![0,1,3,0,2],![0,1,3,1,2],![0,1,3,2,0],![0,1,3,2,1],![0,2,0,1,3],![0,2,0,3,1],![0,2,1,0,3],![0,2,1,3,0],![0,2,3,0,1],![0,2,3,1,0],![0,3,0,1,2],![0,3,0,2,1],![0,3,1,0,2],![0,3,1,2,0],![0,3,2,0,1],![0,3,2,1,0]}
def wr8 : X := ![0,1,3,2,3]
theorem validr8 : wr8∈U ∧ wr8∉S canonical := by decide +kernel
theorem testr8 (j:V) : (r8.filter (fun x => bit x j ≠ bit wr8 j)).card ≤ 15 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r6 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r7 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r5 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r1 := by
  have table : ∀ j:V, (r8.filter (fun x => bit x j ≠ bit wr8 j)).card ≤ 15 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r6 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r7 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r5 ∨ (r8.filter (fun x => bit x j ≠ bit wr8 j)) ⊆ r1 := by decide +kernel
  exact table j
theorem feer8 {A : Finset X} (sep : separate A) (inside : A ⊆ r8) : A.card ≤ 15 := by
  obtain ⟨j,hj⟩ := descend sep inside wr8 validr8
  rcases testr8 j with paid|h0|h1|h2|h3
  · exact le_trans (Finset.card_le_card hj) paid
  · exact feer6 sep (Finset.Subset.trans hj h0)
  · exact feer7 sep (Finset.Subset.trans hj h1)
  · exact feer5 sep (Finset.Subset.trans hj h2)
  · exact feer1 sep (Finset.Subset.trans hj h3)
theorem root : S canonical ⊆ r8 := by decide +kernel
theorem priced {A:Finset X} (s : separate A) (h : A ⊆ S canonical) : A.card≤15 := feer8 s (Finset.Subset.trans h root)
end PEqualNP.Outside.L_meta_9246.BoxFifteen
