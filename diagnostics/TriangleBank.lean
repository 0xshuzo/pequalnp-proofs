import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8526_aux.Triangles
abbrev V := Fin 42
abbrev Slot := Fin 35
def adj (a b : V) : Prop :=
  (a.val < 21 ∧ 21 ≤ b.val ∧ (b.val+21-a.val)%21 ∈ ([0,5,7,17,20] : List Nat)) ∨
  (b.val < 21 ∧ 21 ≤ a.val ∧ (a.val+21-b.val)%21 ∈ ([0,5,7,17,20] : List Nat))
instance : DecidableRel adj := fun a b => by unfold adj;infer_instance
def masks : Array Nat := #[34359738369, 2097280, 268451840, 16513, 34630270976, 68719476738, 4194560, 536903680, 33026, 69260541952, 137438953476, 8389120, 1073807360, 66052, 138521083904, 274877906952, 16778240, 2147614720, 132104, 277042167808, 549755813904, 33556480, 4295229440, 264208, 554084335616, 1099511627808, 67112960, 8590458880, 528416, 1108168671232, 2199023255616, 134225920, 17180917760, 1056832, 2216337342464]
def mateAt : Array Nat := #[35, 36, 37, 38, 39, 40, 41, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6]
def pureAt : Array Nat := #[3, 8, 13, 18, 23, 28, 33, 3, 8, 13, 18, 23, 28, 33, 3, 8, 13, 18, 23, 28, 33, 4, 9, 14, 19, 24, 29, 34, 4, 9, 14, 19, 24, 29, 34, 4, 9, 14, 19, 24, 29, 34]
def pairAt : Array Nat := #[0, 5, 10, 15, 20, 25, 30, 1, 6, 11, 16, 21, 26, 31, 2, 7, 12, 17, 22, 27, 32, 1, 6, 11, 16, 21, 26, 31, 2, 7, 12, 17, 22, 27, 32, 0, 5, 10, 15, 20, 25, 30]

def mate (v : V) : V := ⟨mateAt[v.val]! % 42, Nat.mod_lt _ (by decide)⟩
def pureSlot (v : V) : Slot := ⟨pureAt[v.val]! % 35, Nat.mod_lt _ (by decide)⟩
def pairSlot (v : V) : Slot := ⟨pairAt[v.val]! % 35, Nat.mod_lt _ (by decide)⟩
def arm (i : Slot) : Finset V := Finset.univ.filter fun v => masks[i.val]!.testBit v.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem localFacts : ∀v:V, mate (mate v) = v ∧ mate v ≠ v ∧ ¬adj v (mate v) ∧
  v ∈ arm (pureSlot v) ∧ v ∈ arm (pairSlot v) ∧
  (∀z∈arm (pairSlot v), z=v ∨ z=mate v) ∧
  (∀z∈arm (pureSlot v), z≠v → adj z (mate v)) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twice : ∀v:V, ((Finset.univ:Finset Slot).filter (fun j => v ∈ arm j)).card=2 := by decide +kernel
theorem separates (v : V) (I : Finset V) (free : ∀x∈I,∀y∈I,¬adj x y) (away : v∉I) :
    ∃i : Slot, v ∈ arm i ∧ Disjoint (arm i) I := by
  obtain ⟨_,_,_,hp,hd,dyad,pure⟩ := localFacts v
  by_cases hm : mate v ∈ I
  · refine ⟨pureSlot v,hp,Finset.disjoint_left.mpr ?_⟩
    intro z hz hI
    have ne : z≠v := fun e => away (e ▸ hI)
    exact free z hI _ hm (pure z hz ne)
  · refine ⟨pairSlot v,hd,Finset.disjoint_left.mpr ?_⟩
    intro z hz hI
    rcases dyad z hz with rfl|e
    · exact away hI
    · exact hm (e ▸ hI)
end PEqualNP.Outside.L_meta_8526_aux.Triangles
