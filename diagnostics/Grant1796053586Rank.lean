import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796053586FactorBank
open scoped BigOperators
abbrev Label := Finset (Fin 10)
def signature (p : Fin 16) : Label := Finset.univ.filter fun j : Fin 10 =>
  (![520,68,36,272,132,592,9,162,592,132,520,68,10,36,272,161] p : Nat).testBit j.val
def codes : Finset Label := Finset.univ.image signature
theorem codes_card : codes.card=10 := by decide +kernel
theorem codes_width (p : Fin 16) : 2 ≤ (signature p).card := by
  have h : ∀ i : Fin 16, 2 ≤ (signature i).card := by decide +kernel
  exact h p

def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t

theorem need_pair {S : Finset Label} (gen : Generated S) {t : Label} (mem : t ∈ S)
    (three : t.card = 3) : ∃ a ∈ S, a ⊂ t ∧ a.card = 2 := by
  obtain ⟨a,ha,b,hb,at',bt',eq⟩ := gen t mem (by omega)
  have ca := Finset.card_lt_card at'
  have cb := Finset.card_lt_card bt'
  have u := Finset.card_union_le a b
  rw [eq] at u
  by_cases h : a.card=2
  · exact ⟨a,ha,at',h⟩
  · exact ⟨b,hb,bt',by omega⟩

theorem generatedPrice (S : Finset Label) (gen : Generated S) (wanted : codes ⊆ S) :
    12 ≤ (S.filter fun t=>2≤t.card).card := by
  classical
  have mem (i : Fin 16) : signature i ∈ codes := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨a,ha,hta,ca⟩ := need_pair gen (wanted (mem 5)) (by decide +kernel)
  obtain ⟨b,hb,htb,cb⟩ := need_pair gen (wanted (mem 7)) (by decide +kernel)
  have absent : ∀ (i : Fin 16) (z : Label), i=5 ∨ i=7 → z.card=2 → z⊂signature i → z∉codes := by
    intro i z hi
    rcases hi with rfl|rfl
    · exact (by decide +kernel : ∀ z : Label, z.card=2 → z⊂signature 5 → z∉codes) z
    · exact (by decide +kernel : ∀ z : Label, z.card=2 → z⊂signature 7 → z∉codes) z
  have ab : a ≠ b := by
    rintro rfl
    have empty : Disjoint (signature 5) (signature 7) := by decide +kernel
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<a.card by omega)
    exact Finset.disjoint_left.mp empty (hta.le hi) (htb.le hi)
  have na := absent 5 a (Or.inl rfl) ca hta
  have nb := absent 7 b (Or.inr rfl) cb htb
  have sub : insert a (insert b codes) ⊆ S.filter fun t=>2≤t.card := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_filter.mpr ⟨ha,by omega⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_filter.mpr ⟨hb,by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨wanted hz,?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact codes_width i
  have bound := Finset.card_le_card sub
  have ax : a∉insert b codes := by simpa [ab] using na
  rw [Finset.card_insert_of_notMem ax,Finset.card_insert_of_notMem nb,codes_card] at bound
  exact bound

end PEqualNP.Outside.Grant1796053586FactorBank
