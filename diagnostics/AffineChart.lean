import PEqualNP.Outside.L_meta_10024

namespace PEqualNP.Outside.L_meta_10007.AffineChart
open Finset
abbrev V := Fin 31
abbrev P := Fin 25
abbrev T := Fin 30
abbrev Box := Finset V × Finset V
abbrev ABox := Finset P × Finset T
def rows : List Nat := [1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736]
def affine : List Nat := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def pg (p j : V) := (rows.getD p.val 0).testBit j.val
def ag (p : P) (j : T) := (affine.getD p.val 0).testBit j.val
def point0 (j : T) : V := ([4,10,23,26,24,6,20,22,27,19,21,14,25,13,16,15,5,9,29,28,11,2,30,7,17,3,1,8,12,18] : List V).getD j.val 0
def line0 (i : P) : V := ([10,9,29,2,23,8,5,27,21,0,3,14,12,15,28,11,16,18,1,19,24,17,22,25,13] : List V).getD i.val 0
set_option maxRecDepth 16000 in
theorem base : ∀ i j, pg (point0 j) (line0 i) = ag i j := by decide +kernel
set_option maxRecDepth 16000 in
theorem rotation : ∀ p j : V, pg (p+1) (j+1)=pg p j := by decide +kernel
theorem shifts (h : Nat) (p j : V) : pg (p+(h : V)) (j+(h : V))=pg p j := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [Nat.cast_succ, ←add_assoc]
    exact (rotation _ _).trans ih

def cut (h : Nat) (b : Box) : ABox :=
  (univ.filter (fun i => line0 i + (h : V) ∈ b.2),
   univ.filter (fun j => point0 j + (h : V) ∈ b.1))

def live (h : Nat) (b : Box) : Bool :=
  decide ((cut h b).1.Nonempty ∧ (cut h b).2.Nonempty)

/-- At least fourteen physical slots survive deletion of an arbitrary point
and all six lines through it. The surviving chart is dual to the affine plane. -/
theorem survivors (h : Nat) (B : List Box)
    (leg : ∀ b ∈ B, ∀ p ∈ b.1, ∀ j ∈ b.2, pg p j=false)
    (cov : ∀ p j, pg p j=false → ∃ b ∈ B, p ∈ b.1 ∧ j ∈ b.2) :
    14 ≤ (B.filter (live h)).length := by
  classical
  have same (i : P) (j : T) :
      pg (point0 j+(h : V)) (line0 i+(h : V))=ag i j :=
    (shifts h _ _).trans (base i j)
  by_contra short
  apply PEqualNP.Outside.L_meta_10024
  refine ⟨(B.filter (live h)).map (cut h), ?_, ?_, ?_⟩
  · rw [List.length_map]
    omega
  · intro b hb i hi j hj
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hb
    have hr := (List.mem_filter.mp mem).1
    exact (same i j).symm.trans (leg r hr _ (Finset.mem_filter.mp hj).2 _ (Finset.mem_filter.mp hi).2)
  · intro i j yes
    obtain ⟨r,hr,p,q⟩ := cov _ _ ((same i j).trans yes)
    have ri : i∈(cut h r).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩
    have rj : j∈(cut h r).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩
    have active : live h r=true := by
      apply decide_eq_true
      exact ⟨⟨i,ri⟩,⟨j,rj⟩⟩
    exact ⟨cut h r,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,active⟩,rfl⟩,ri,rj⟩

end PEqualNP.Outside.L_meta_10007.AffineChart
