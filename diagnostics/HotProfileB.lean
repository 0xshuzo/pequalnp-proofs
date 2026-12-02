import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Hot
abbrev Pin := Fin 27
abbrev Row := Fin 52
def masks : Array Nat := #[3671269325602830, 193514053828845, 3096224861261520, 1879108875, 30065742000, 481051872000, 7696829952000, 123149279232000, 1970388467712000, 1018091798535, 16289468776560, 260631500424960, 4170104006799360, 637796277031440, 1197541177762050, 1146260334710820, 325766845891140, 708669906887745, 2331519255462930, 1275511068442920, 2393778585604740, 2271660350711880, 317768592426120, 580697851447425, 283966368417810, 39862267314465, 4503599627370495]
def word (a : Pin) : Nat := masks[a.val]!
def pair (a b : Pin) : Nat := word a ||| word b
def meet (a b c d : Pin) : Nat := pair a b &&& pair c d
def peel (x : Nat) := x - 2^(Nat.log2 x)
def three (x : Nat) :=
  let i:=Nat.log2 x
  let j:=Nat.log2 (peel x)
  let k:=Nat.log2 (peel (peel x))
  decide (k < j ∧ j < i ∧ i < 52 ∧ x.testBit i=true ∧ x.testBit j=true ∧ x.testBit k=true)
def rows (x : Nat) := (Finset.univ : Finset Row).filter fun m=>x.testBit m.val=true
theorem three_rows (x : Nat) (h : three x=true) : 3≤(rows x).card := by
  let i:=Nat.log2 x
  let j:=Nat.log2 (peel x)
  let k:=Nat.log2 (peel (peel x))
  change decide (k < j ∧ j < i ∧ i < 52 ∧ x.testBit i=true ∧ x.testBit j=true ∧ x.testBit k=true)=true at h
  obtain ⟨kj,ji,hi,bi,bj,bk⟩:=of_decide_eq_true h
  let a : Row:=⟨i,hi⟩
  let b : Row:=⟨j,by omega⟩
  let c : Row:=⟨k,by omega⟩
  have ab : a≠b := fun eq=>by have z:=congrArg Fin.val eq;change i=j at z;omega
  have ac : a≠c := fun eq=>by have z:=congrArg Fin.val eq;change i=k at z;omega
  have bc : b≠c := fun eq=>by have z:=congrArg Fin.val eq;change j=k at z;omega
  have sub : ({a,b,c} : Finset Row) ⊆ rows x := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bk⟩
  have size : ({a,b,c} : Finset Row).card=3 := by simp [ab,ac,bc]
  rw [←size]
  exact Finset.card_le_card sub
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem part0 : ∀ b c d : Pin, (0:Pin) ≠ b → c≠d → three (meet (0:Pin) b c d)=true := by decide +kernel
end PEqualNP.Outside.L_meta_7870.Hot
