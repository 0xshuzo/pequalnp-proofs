import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822.DoubleTap

-- A live constant output must be consumed. If its consumer also reads the fixed raw
-- pin, both operands of this consumer are fixed and its output is constant too.
theorem two_inputs {α : Type} {x y : α} (ne : x ≠ y) {xs : List α}
    (len : xs.length ≤ 2) (hx : x ∈ xs) (hy : y ∈ xs) :
    ∀ z ∈ xs, z=x ∨ z=y := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩
  · simp at hx
  · simp only [List.mem_singleton] at hx hy
    exact False.elim (ne (hx.trans hy.symm))
  · simp only [List.mem_cons, List.mem_singleton] at hx hy ⊢
    rcases hx with h | h <;> rcases hy with k | k <;> subst_vars <;> simp_all
  · simp at len

theorem spill (S : Finset Nat) (n pin : Nat) (early : pin<n)
    (ins : Nat → List Nat) (fixed : Nat → Prop) (hp : fixed pin)
    (read : ∀ j ∈ S, pin ∈ ins j) (arity : ∀ j ∈ S, (ins j).length ≤ 2)
    (closure : ∀ j ∈ S, (∀ a ∈ ins j, fixed a) → fixed (n+j))
    (live : ∀ j ∈ S, fixed (n+j) → ∃ k, j<k ∧ n+j ∈ ins k)
    (seed : ∃ j ∈ S, fixed (n+j)) :
    ∃ k, k ∉ S ∧ ∃ w ∈ ins k, fixed w := by
  classical
  let P := S.filter fun j => fixed (n+j)
  have hp' : P.Nonempty := by
    obtain ⟨j,hj,h⟩ := seed
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
  let j := P.max' hp'
  have jm : j ∈ P := Finset.max'_mem _ _
  have jf := (Finset.mem_filter.mp jm)
  obtain ⟨k,after,use⟩ := live j jf.1 jf.2
  refine ⟨k,?_,n+j,use,jf.2⟩
  intro km
  have ne : pin ≠ n+j := by omega
  have both := two_inputs ne (arity k km) (read k km) use
  have kf := closure k km (fun a ha => (both a ha).elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ jf.2))
  have kp : k ∈ P := Finset.mem_filter.mpr ⟨km,kf⟩
  have bound : k ≤ j := Finset.le_max' P k kp
  omega

theorem surcharge {S : Finset Nat} {ins : Nat → List Nat} {fixed : Nat → Prop}
    {L total : Nat} (erased : ∀ j ∈ S, ∃ w ∈ ins j, fixed w)
    (escape : ∃ k, k ∉ S ∧ ∃ w ∈ ins k, fixed w)
    (price : ∀ T : Finset Nat, (∀ j ∈ T, ∃ w ∈ ins j, fixed w) → L + T.card ≤ total) :
    L + S.card + 1 ≤ total := by
  classical
  obtain ⟨k,hk,h⟩ := escape
  have cost := price (insert k S) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h
    · exact erased j hj)
  rw [Finset.card_insert_of_notMem hk] at cost
  omega

end PEqualNP.Outside.L_meta_9822.DoubleTap
