import PEqualNP.Defs
namespace Sharp17147

namespace Shapes
open Finset
variable {R P : Type*} [DecidableEq R] [DecidableEq P]

def value (pin : P → Finset R) (S : Finset P) : Finset R := S.biUnion pin
theorem mono (pin : P → Finset R) {S T : Finset P} (le : S⊆T) : value pin S ⊆ value pin T := by
  intro x hx
  obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,le hi,h⟩

theorem balanced (pin : P → Finset R)
    (one : ∀ a, (pin a).card≤72)
    (two : ∀ a b, a≠b → (pin a ∪ pin b).card=99 ∨ (pin a ∪ pin b).card=102 ∨ (pin a ∪ pin b).card=126)
    (three : ∀ a b c, a≠b → a≠c → b≠c → 129≤(pin a ∪ pin b ∪ pin c).card)
    (S : Finset P) (lo : 106≤(value pin S).card) (hi : (value pin S).card≤128) :
    ∃ a b, a≠b ∧ S={a,b} ∧ (value pin S).card=126 := by
  classical
  have sn : S.Nonempty := by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    simp [e,value] at lo
  obtain ⟨a,ha⟩ := sn
  by_cases e₁ : S.erase a = ∅
  · have eq : S={a} := by
      calc
        S = insert a (S.erase a) := (Finset.insert_erase ha).symm
        _ = {a} := congrArg (insert a) e₁
    have := one a
    simp [eq,value] at lo
    omega
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr e₁
  obtain ⟨ba,bs⟩ := Finset.mem_erase.mp hb
  by_cases e₂ : (S.erase a).erase b = ∅
  · have sub : S={a,b} := by
      calc
        S = insert a (S.erase a) := (Finset.insert_erase ha).symm
        _ = insert a (insert b ((S.erase a).erase b)) := by rw [Finset.insert_erase hb]
        _ = _ := by simp [e₂]
    have ev : value pin S=pin a∪pin b := by simp [value,sub]
    have t := two a b ba.symm
    exact ⟨a,b,ba.symm,sub,by rw [ev] at lo ⊢; omega⟩
  · obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr e₂
    obtain ⟨cb,hc₂⟩ := Finset.mem_erase.mp hc
    obtain ⟨ca,cs⟩ := Finset.mem_erase.mp hc₂
    have sub : pin a ∪ pin b ∪ pin c ⊆ value pin S := by
      intro x hx
      rcases Finset.mem_union.mp hx with hab|h
      · rcases Finset.mem_union.mp hab with h|h
        · exact Finset.mem_biUnion.mpr ⟨a,ha,h⟩
        · exact Finset.mem_biUnion.mpr ⟨b,bs,h⟩
      · exact Finset.mem_biUnion.mpr ⟨c,cs,h⟩
    have := Finset.card_le_card sub
    have := three a b c ba.symm ca.symm cb.symm
    omega

theorem ground (pin : P → Finset R)
    (balancedPair : ∀ S, 106≤(value pin S).card → (value pin S).card≤128 →
       ∃ a b, a≠b ∧ S={a,b} ∧ (value pin S).card=126)
    (four : ∀ a b c d, ((pin a∪pin b)∪(pin c∪pin d)).card≤216)
    (U V : Finset P) (loU : 106≤(value pin U).card) (hiU : (value pin U).card≤128)
    (loV : 106≤(value pin V).card) (hiV : (value pin V).card≤128) :
    ((value pin U) \ (value pin V)).card≤90 := by
  classical
  obtain ⟨a,b,_,rfl,_⟩:=balancedPair U loU hiU
  obtain ⟨c,d,_,rfl,hV⟩:=balancedPair V loV hiV
  simp [value] at hV ⊢
  have k := four a b c d
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_union_right : pin c∪pin d ⊆ (pin a∪pin b)∪(pin c∪pin d))
  have eq : ((pin a∪pin b)∪(pin c∪pin d)) \ (pin c∪pin d) = (pin a∪pin b) \ (pin c∪pin d) := by ext; simp; tauto
  rw [eq] at h
  omega
end Shapes

end Sharp17147
