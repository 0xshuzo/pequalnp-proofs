import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Marginals
open Finset

theorem affine_weights {E : Type} [DecidableEq E] (P U : Finset E) (dis : Disjoint P U)
    (score : Finset E → Int) (valid : Finset E → Prop)
    (down : ∀ V⊆U, valid (P∪V))
    (aff : ∃ b : Int, ∃ w : E→Int, ∀ S, valid S → score S=b+S.sum w) :
    score (P∪U) = score P + U.sum (fun e => score (insert e P) - score P) := by
  obtain ⟨b,w,h⟩ := aff
  have base : score P=b+P.sum w := h P (by simpa using down ∅ (empty_subset _))
  have full := h (P∪U) (down U Subset.rfl)
  rw [sum_union dis] at full
  have marginal {e : E} (he : e∈U) : score (insert e P) - score P = w e := by
    have ok : valid (insert e P) := by
      have eq : P∪{e}=insert e P := by ext z; simp [or_comm]
      rw [←eq]
      exact down {e} (singleton_subset_iff.mpr he)
    have ne : e∉P := fun hm => disjoint_left.mp dis hm he
    rw [h _ ok,sum_insert ne,base]
    change b + (w e + P.sum w) - (b + P.sum w) = w e
    abel
  have sumEq : U.sum (fun e => score (insert e P) - score P)=U.sum w :=
    sum_congr rfl (fun e he => marginal he)
  rw [sumEq,base,full]
  change b + (P.sum w + U.sum w) = b + P.sum w + U.sum w
  abel

theorem bounded_weights (m : Nat) {E : Type} [DecidableEq E] (P : Finset E)
    (score : Finset E → Nat) (hb : ∀ S : Finset E, score S ≤ m) (e : E) :
    -(m:Int) ≤ (score (insert e P):Int) - score P ∧
    (score (insert e P):Int) - score P ≤ m := by
  have h1 := hb (insert e P)
  have h0 := hb P
  omega

end PEqualNP.Outside.L_meta_33669.Marginals
