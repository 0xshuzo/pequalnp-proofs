import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
theorem mem_xor {I F : Finset E} {e : E} :
    e∈xorSet I F ↔ (e∈I ∧ e∉F) ∨ (e∈F ∧ e∉I) := by simp [xorSet]
def atPort (d : E→V×V) (u : V) (x : E) : Prop := (d x).1=u ∨ (d x).2=u
instance (d : E→V×V) (u : V) : DecidablePred (atPort d u) := fun x => by
  unfold atPort
  infer_instance
def adjacent (d : E→V×V) (x : E) : Finset E :=
  Finset.univ.filter fun y => y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y)
theorem at_adj {d : E→V×V} {x y : E} :
    y∈adjacent d x ↔ y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y) := by
  simp [adjacent]
theorem adj_sym (d : E→V×V) (i j : E) (h : i∈adjacent d j) : j∈adjacent d i := by
  obtain ⟨ne,s⟩ := at_adj.mp h
  apply at_adj.mpr
  refine ⟨ne.symm,?_⟩
  unfold atPort at *
  rcases s with (a|a)|(a|a) <;> simp [a]
theorem port_one (d : E→V×V) (A : Finset E) (h : legal (adjacent d) A) (v : V) :
    (A.filter (atPort d v)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ip⟩ := Finset.mem_filter.mp hi
  obtain ⟨ja,jp⟩ := Finset.mem_filter.mp hj
  by_contra ne
  apply h i ia j ja
  apply at_adj.mpr
  refine ⟨Ne.symm ne,?_⟩
  rcases ip with a|a <;> rw [a] <;> tauto
theorem degree (d : E→V×V) (I F : Finset E) (hi : legal (adjacent d) I)
    (hf : legal (adjacent d) F) : ∀j∈xorSet I F,(adjacent d j∩xorSet I F).card≤2 := by
  intro j hj
  have one (A C : Finset E) (ha : legal (adjacent d) A) (hc : legal (adjacent d) C)
      (ja : j∈A) (inc : xorSet I F⊆A∪C) : (adjacent d j∩xorSet I F).card≤2 := by
    let a := C.filter (atPort d (d j).1)
    let b := C.filter (atPort d (d j).2)
    have sub : adjacent d j∩xorSet I F ⊆ a∪b := by
      intro i h
      obtain ⟨ij,ix⟩ := Finset.mem_inter.mp h
      have ic : i∈C := (Finset.mem_union.mp (inc ix)).resolve_left (fun ia => ha j ja i ia ij)
      rcases (at_adj.mp ij).2 with p|p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ic,p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ic,p⟩)
    have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c0 : a.card≤1 := port_one d C hc _
    have c1 : b.card≤1 := port_one d C hc _
    omega
  rcases mem_xor.mp hj with h|h
  · apply one I F hi hf h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_left _ q.1
    · exact Finset.mem_union_right _ q.1
  · apply one F I hf hi h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_right _ q.1
    · exact Finset.mem_union_left _ q.1
end PEqualNP.Outside.Sweep32577
