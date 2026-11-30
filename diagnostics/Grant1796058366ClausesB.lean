import PEqualNP.Defs
namespace Clause18862
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Board (V : Type*) := Finset V
def hit (D z : Board V) : Prop := ∃ i∈D, i∈z
def cnf (K : Finset (Board V)) (z : Board V) := ∀ D∈K, hit D z
def maxFalse (f : Board V → Prop) (z : Board V) : Prop := ¬f z ∧ ∀ i∉z, f (insert i z)
theorem forced {K : Finset (Board V)} {f b : Board V → Prop} {z : Board V}
    (pair : ∀ w, f w ↔ cnf K w ∧ b w) (hz : maxFalse f z) (accept : b z) : zᶜ ∈ K := by
  classical
  by_contra absent
  apply hz.1
  apply (pair z).2
  refine ⟨?_,accept⟩
  intro D hD
  by_contra empty
  have eq : D=zᶜ := by
    ext i
    constructor
    · intro hi
      exact mem_compl.mpr (fun iz => empty ⟨i,hi,iz⟩)
    · intro hi
      have plus := ((pair _).1 (hz.2 i (mem_compl.mp hi))).1 D hD
      obtain ⟨j,jD,hin⟩ := plus
      rcases mem_insert.mp hin with rfl|jz
      · exact jD
      · exact (empty ⟨j,jD,jz⟩).elim
  exact absent (eq ▸ hD)
theorem count {K Z : Finset (Board V)} {f b : Board V → Prop}
    (pair : ∀ w, f w ↔ cnf K w ∧ b w)
    (rows : ∀ z∈Z,maxFalse f z ∧ b z) : Z.card ≤ K.card := by
  classical
  exact card_le_card_of_injOn (fun z => zᶜ)
    (fun z hz => forced pair (rows z hz).1 (rows z hz).2)
    (fun x _ y _ eq => by simpa only [compl_compl] using congrArg (fun d : Finset V => dᶜ) eq)
theorem factors {K J Z : Finset (Board V)} {f : Board V → Prop}
    (pair : ∀ w, f w ↔ cnf K w ∧ cnf J w) (rows : ∀z∈Z,maxFalse f z) :
    Z.card≤K.card+J.card := by
  classical
  have whole (w) : f w ↔ cnf (K∪J) w ∧ True := by
    rw [pair]
    constructor
    · intro h
      refine ⟨?_,True.intro⟩
      intro d hd
      exact (mem_union.mp hd).elim (h.1 d) (h.2 d)
    · rintro ⟨h,_⟩
      exact ⟨fun d hd => h d (mem_union_left _ hd),fun d hd => h d (mem_union_right _ hd)⟩
  exact (count whole (fun z hz => ⟨rows z hz,True.intro⟩)).trans (card_union_le K J)
end Clause18862
