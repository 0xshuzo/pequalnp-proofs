import PEqualNP.Defs

namespace PEqualNP.Outside.CutPacking165
open PEqualNP.ProofComplexity Finset

variable {V : Type} [DecidableEq V] {F : Set (Clause V)}

theorem stays (bank reached blocked : Clause V → Prop)
    (raw : ∀c∈F, bank c → ¬blocked c → reached c)
    (step : ∀ {p n c}, IsResolvent p n c → reached p → reached n → bank c → ¬blocked c → reached c)
    {π} (valid : IsDerivation F π) :
    (∀ c ∈ π, bank c) → (∀ c ∈ π, ¬blocked c) → ∀c∈π, reached c := by
  induction valid with
  | nil => simp
  | ax prev ax ih =>
    intro allowed kept c mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact raw _ ax (allowed _ (List.mem_cons_self ..)) (kept _ (List.mem_cons_self ..))
    · exact ih (fun q h => allowed q (List.mem_cons_of_mem _ h))
        (fun q h => kept q (List.mem_cons_of_mem _ h)) _ earlier
  | res prev hp hn join ih =>
    intro allowed kept c mem
    have all := ih (fun q h => allowed q (List.mem_cons_of_mem _ h))
       (fun q h => kept q (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact step join (all _ hp) (all _ hn) (allowed _ (List.mem_cons_self ..)) (kept _ (List.mem_cons_self ..))
    · exact all c earlier

theorem hit (bank reached blocked : Clause V → Prop)
    (raw : ∀c∈F, bank c → ¬blocked c → reached c)
    (step : ∀ {p n c}, IsResolvent p n c → reached p → reached n → bank c → ¬blocked c → reached c)
    (empty : ¬reached ∅) {π : List (Clause V)} (ref : IsRefutation F π)
    (allowed : ∀ c ∈ π, bank c) : ∃ c ∈ π, blocked c := by
  by_contra! none
  exact empty (stays bank reached blocked raw step ref.1 allowed none ∅ ref.2)

theorem price {I : Type} [Fintype I] (bank : Clause V → Prop)
    (blocked : I → Clause V → Bool) (reached : I → Clause V → Prop)
    (raw : ∀ i c, c ∈ F → bank c → ¬blocked i c = true → reached i c)
    (step : ∀ i {p n c}, IsResolvent p n c → reached i p → reached i n →
      bank c → ¬blocked i c = true → reached i c)
    (none : ∀ i, ¬reached i ∅)
    (fee : I → Nat) (cap : Nat)
    (load : ∀ c, bank c → (∑ i, if blocked i c then fee i else 0) ≤ cap)
    {π : List (Clause V)} (ref : IsRefutation F π) (allowed : ∀ c∈π,bank c) :
    (∑ i, fee i) ≤ π.length*cap := by
  classical
  let S := π.toFinset
  have each (i : I) : fee i ≤ ∑ c ∈ S, (if blocked i c then fee i else 0) := by
    obtain ⟨c,hc,h⟩ := hit bank (reached i) (fun c => blocked i c = true) (raw i) (step i) (none i) ref allowed
    have hc' : c ∈ S := List.mem_toFinset.mpr hc
    have part : (if blocked i c then fee i else 0) ≤ ∑ q ∈ S, (if blocked i q then fee i else 0) :=
      Finset.single_le_sum (fun q _ => Nat.zero_le (if blocked i q then fee i else 0)) hc'
    simpa [h] using part
  calc
    (∑ i, fee i) ≤ ∑ i, ∑ c ∈ S, (if blocked i c then fee i else 0) :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = ∑ c ∈ S, ∑ i, (if blocked i c then fee i else 0) := Finset.sum_comm
    _ ≤ ∑ _c ∈ S, cap := Finset.sum_le_sum (fun c hc => load c (allowed c (List.mem_toFinset.mp hc)))
    _ = S.card*cap := by simp
    _ ≤ π.length*cap := Nat.mul_le_mul_right _ (List.toFinset_card_le π)

end PEqualNP.Outside.CutPacking165
