import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9829.ClosedCut

def readers (pool inner : Finset Nat) (pred : Nat → Finset Nat) :=
  pool.filter fun w => w ∉ inner ∧ (pred w ∩ inner).Nonempty

def ports (pool inner : Finset Nat) (pred : Nat → Finset Nat) :=
  (readers pool inner pred).biUnion fun w => pred w ∩ inner

theorem ports_le {pool inner : Finset Nat} {pred : Nat → Finset Nat}
    (single : ∀ w ∈ readers pool inner pred, (pred w ∩ inner).card ≤ 1) :
    (ports pool inner pred).card ≤ (readers pool inner pred).card := by
  let R := readers pool inner pred
  calc
    _ ≤ ∑ w ∈ R, (pred w ∩ inner).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ R, (1 : Nat) := Finset.sum_le_sum single
    _ = _ := by simp [R]

theorem separating {S X : Type} (pool inner : Finset Nat) (pred : Nat → Finset Nat)
    (value : Nat → S → X → Bool) (code : Nat → S → Bool) (out : Nat)
    (top : ∀ w ∈ pool, ∀ j ∈ pred w, j ∈ pool ∧ j < w)
    (internal : ∀ j ∈ inner, ∀ u x, value j u x = code j u)
    (external : ∀ w ∈ pool, w ∉ inner → ∀ u v x,
      (∀ j ∈ pred w, value j u x = value j v x) → value w u x = value w v x)
    (output : out ∈ pool) (nout : out ∉ inner)
    (recover : ∀ u v, (∀ x, value out u x = value out v x) → u = v) :
    Function.Injective (fun u (j : ↥(ports pool inner pred)) => code j.val u) := by
  intro u v hu
  apply recover u v
  intro x
  have reach (w : Nat) : w ∈ pool → w ∉ inner → value w u x = value w v x := by
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw hn
      apply external w hw hn u v x
      intro j hj
      by_cases inside : j ∈ inner
      · have both : j ∈ pred w ∩ inner := Finset.mem_inter.mpr ⟨hj,inside⟩
        have ext : w ∈ readers pool inner pred := Finset.mem_filter.mpr ⟨hw,hn,⟨j,both⟩⟩
        have member : j ∈ ports pool inner pred := Finset.mem_biUnion.mpr ⟨w,ext,both⟩
        exact (internal j inside u x).trans ((congrFun hu ⟨j,member⟩).trans (internal j inside v x).symm)
      · exact ih j (top w hw j hj).2 (top w hw j hj).1 inside
  exact reach out output nout

theorem two_readers {P R : Finset Nat} {enc : Bool × Bool → ↥P → Bool}
    (inj : Function.Injective enc) (price : P.card ≤ R.card) : 2 ≤ R.card := by
  have card := Fintype.card_le_of_injective enc inj
  have hc : 4 ≤ 2 ^ P.card := by simpa using card
  by_contra! small
  have h : P.card = 0 ∨ P.card = 1 := by omega
  rcases h with h|h <;> rw [h] at hc <;> simp at hc

end PEqualNP.Outside.L_meta_9829.ClosedCut
