import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9348.TwentyRows
abbrev V := Fin 21
def board : List Nat := [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]
def bit (r c : V) := (board.getD r.val 0).testBit c.val
def shore (n : Nat) : Finset V := Finset.univ.filter fun q => n.testBit q.val
def physical (bank : List (Nat×Nat)) := bank.map fun z => (shore z.1,shore z.2)
def hits (bank : List (Nat×Nat)) (r c : V) := bank.any fun z => z.1.testBit r.val && z.2.testBit c.val

theorem hit_iff (bank : List (Nat×Nat)) (r c : V) : hits bank r c = true ↔
    ∃ rect∈physical bank, r∈rect.1 ∧ c∈rect.2 := by
  simp [hits,physical,shore]

def punctured : List (Nat×Nat) := [(1054755, 57868), (790976, 1115651), (1122566, 150568), (1049664, 283019), (297732, 4169), (347280, 1048866), (131092, 1365344), (361107, 533504), (133024, 1837061), (581680, 197060), (525327, 96272), (279042, 1087624), (10952, 688147), (249864, 262896)]
set_option maxHeartbeats 0 in
theorem puncturedCheck : ∀ r c : V, hits punctured r c = true ↔ bit r c = false ∧ ¬ ((r.val=0 ∧ c.val=1) ∨ (r.val=0 ∧ c.val=6) ∨ (r.val=0 ∧ c.val=8) ∨ (r.val=0 ∧ c.val=18)) := by
  decide +kernel

def sevenOvals : List (Nat×Nat) := [(145420, 49265), (282722, 1147528), (1836552, 14467), (50245, 332056), (590470, 1190928), (134418, 1593380), (1067136, 164646), (41448, 720897), (213289, 264768), (491520, 526304), (1126721, 17418), (35361, 532556), (1053329, 304134), (532528, 213444)]
set_option maxHeartbeats 0 in
theorem sevenOvalsCheck : ∀ r c : V, hits sevenOvals r c = true ↔ bit r c = false ∧ ¬ ((r.val=13 ∧ c.val=11) ∨ (r.val=19 ∧ c.val=9)) := by
  decide +kernel

def smallSides : List (Nat×Nat) := [(33256, 983553), (197744, 1851776), (270545, 623874), (614436, 133440), (1704195, 24068), (1111042, 172), (1065028, 430344), (545990, 1114128), (1836552, 14467), (102917, 271448), (34832, 668004), (145420, 49265), (674, 1746948), (350464, 1049194)]
set_option maxHeartbeats 0 in
theorem smallSidesCheck : ∀ r c : V, hits smallSides r c = true ↔ bit r c = false ∧ ¬ ((r.val=5 ∧ c.val=3) ∨ (r.val=7 ∧ c.val=5)) := by
  decide +kernel

theorem exactTwenty : ∃ L : List (Finset V × Finset V), L.length≤14 ∧
    (∀ rect∈L,∀ r∈rect.1,∀ c∈rect.2,bit r c=false) ∧
    ∀ r c : V,r≠0 → bit r c=false → ∃ rect∈L,r∈rect.1 ∧ c∈rect.2 := by
  refine ⟨physical punctured, by decide,?_,?_⟩
  · intro rect hm r hr c hc
    have h := (hit_iff punctured r c).mpr ⟨rect,hm,hr,hc⟩
    exact ((puncturedCheck r c).mp h).1
  · intro r c hr zero
    have ne : r.val≠0 := fun h=>hr (Fin.ext h)
    apply (hit_iff punctured r c).mp
    exact (puncturedCheck r c).mpr ⟨zero,by simp [ne]⟩

end PEqualNP.Outside.L_meta_9348.TwentyRows
