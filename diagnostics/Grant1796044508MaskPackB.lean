import PEqualNP.Defs
namespace Grant1796044508.Orientation
variable {V : Type*} [DecidableEq V] [Fintype V]
def marks (X S : Finset V) : Prop := (S ∩ X).Nonempty

theorem exactMask (M S : Finset V) (f : Finset V → Prop)
    (major : ∀ X, f X → marks X S) (off : ¬marks M S)
    (mx : ∀ v ∉ M, f (insert v M)) : S = Finset.univ \ M := by
  ext v
  constructor
  · intro hs
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm => off ⟨v,Finset.mem_inter.mpr ⟨hs,hm⟩⟩⟩
  · intro hv
    obtain ⟨w,hw⟩ := major _ (mx v (Finset.mem_sdiff.mp hv).2)
    obtain ⟨hs,hm⟩ := Finset.mem_inter.mp hw
    rcases Finset.mem_insert.mp hm with eq|inM
    · simpa [eq] using hs
    · exact False.elim (off ⟨w,Finset.mem_inter.mpr ⟨hs,inM⟩⟩)

/-- If k orientations are forced at a maximal zero, the residual alphabet must
still identify it even when different ANDs are chosen adaptively. -/
theorem pack {A B : Type*} [Fintype A] [Fintype B] (row : A → Finset V)
    (inj : Function.Injective row) (pick : A → B) (mask : B → Finset V)
    (f : Finset V → Prop) (major : ∀ b X, f X → marks X (mask b))
    (off : ∀ a, ¬marks (row a) (mask (pick a)))
    (mx : ∀ a v, v ∉ row a → f (insert v (row a))) :
    Fintype.card A ≤ Fintype.card B := by
  apply Fintype.card_le_of_injective pick
  intro a b eq
  have ha := exactMask (row a) (mask (pick a)) f (major _) (off _) (mx _)
  have hb := exactMask (row b) (mask (pick b)) f (major _) (off _) (mx _)
  rw [eq] at ha
  apply inj
  ext v
  have same := congrArg (fun s : Finset V => v ∈ s) (ha.symm.trans hb)
  have no : (v ∉ row a ↔ v ∉ row b) := by simpa using (Iff.of_eq same)
  tauto

def compat (choose a b : Bool) := (if choose then a else b) = (a && b)
theorem splits {S : Type*} [Fintype S] (a b : S → Bool)
    (left right : Finset S) (ml : ∀ x, compat true (a x) (b x) → x ∈ left)
    (mr : ∀ x, compat false (a x) (b x) → x ∈ right)
    (cap : Nat) (cl : left.card ≤ cap) (cr : right.card ≤ cap) :
    (Finset.univ.filter (fun x => a x = false ∨ b x = true)).card ≤ cap ∧
    (Finset.univ.filter (fun x => b x = false ∨ a x = true)).card ≤ cap := by
  constructor
  · apply le_trans (Finset.card_le_card (t := left) ?_) cl
    intro x hx
    obtain h := (Finset.mem_filter.mp hx).2
    apply ml x
    cases ha : a x <;> cases hb : b x <;> simp_all [compat]
  · apply le_trans (Finset.card_le_card (t := right) ?_) cr
    intro x hx
    obtain h := (Finset.mem_filter.mp hx).2
    apply mr x
    cases ha : a x <;> cases hb : b x <;> simp_all [compat]
end Grant1796044508.Orientation
