import PEqualNP.Defs

namespace Grant1796049904.External
variable {X : Type}

def fixed (w : Nat → X → Bool) (j : Nat) := ∃ b, ∀ x, w j x = b

theorem two_fixed (w : Nat → X → Bool) (a b r : Nat) (f : Bool → Bool → Bool)
    (gate : ∀ x, w r x = f (w a x) (w b x))
    (ca : fixed w a) (cb : fixed w b) : fixed w r := by
  obtain ⟨u,hu⟩ := ca
  obtain ⟨v,hv⟩ := cb
  exact ⟨f u v, fun x => by rw [gate,hu,hv]⟩

theorem next_reader {pool paid : Finset Nat} {w : Nat → X → Bool} {out : Nat}
    {reads : Nat → Nat → Prop} (contained : paid ⊆ pool)
    (live : ∀ j ∈ pool, j ≠ out → ∃ k ∈ pool, j < k ∧ reads j k)
    (continue_at : ∀ j ∈ paid, ∀ k ∈ paid, reads j k → fixed w j → fixed w k)
    (out_varies : ¬ fixed w out)
    (start : ∃ j ∈ paid, fixed w j) :
    ∃ j ∈ paid, ∃ k ∈ pool, k ∉ paid ∧ reads j k ∧ fixed w j := by
  classical
  let C := paid.filter (fixed w)
  obtain ⟨a,ha,fa⟩ := start
  have non : C.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,fa⟩⟩
  let j := C.max' non
  have hj : j ∈ C := Finset.max'_mem C non
  have hp : j ∈ paid := (Finset.mem_filter.mp hj).1
  have fc : fixed w j := (Finset.mem_filter.mp hj).2
  have no : j ≠ out := fun e => out_varies (e ▸ fc)
  obtain ⟨k,hk,lt,r⟩ := live j (contained hp) no
  refine ⟨j,hp,k,hk,?_,r,fc⟩
  intro h
  have mem : k ∈ C := Finset.mem_filter.mpr ⟨h,continue_at j hp k h r fc⟩
  exact (Nat.not_lt_of_ge (Finset.le_max' C k mem)) lt

end Grant1796049904.External
