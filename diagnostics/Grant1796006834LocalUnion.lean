import PEqualNP.Defs
namespace Grant9792.LocalUnion

variable {V : Type} [DecidableEq V]
abbrev Mask (V : Type) := Finset V
def available (B : Finset (Mask V)) (π : List (Mask V)) (x : Mask V) := x∈B ∨ x∈π

/-- Raw names and reusable coupons are in B. Each paid binary union has an
earlier physical pair; its value is exactly their union. -/
inductive Bank (B : Finset (Mask V)) : List (Mask V) → Prop where
| nil : Bank B []
| merge {π a b} (old : Bank B π) (ha : available B π a) (hb : available B π b) :
    Bank B ((a∪b)::π)

def fee (B : Finset (Mask V)) (S : Mask V) (π : List (Mask V)) :=
  (π.filter (fun w => decide (w ⊆ S ∧ w ∉ B))).length

theorem backward {B : Finset (Mask V)} {π : List (Mask V)} (d : Bank B π) (S : Mask V) :
    ∀ Q : Finset (Mask V), (∀ q∈Q, available B π q ∧ q⊆S) →
      ∃ T : Finset (Mask V), T⊆B ∧ T.card ≤ Q.card+fee B S π ∧
        (∀ q∈T, q⊆S) ∧ ∀ v∈S, (∃ q∈Q, v∈q) → ∃ t∈T, v∈t := by
  classical
  induction d with
  | nil =>
    intro Q h
    exact ⟨Q,fun q hq => ((h q hq).1).resolve_right (by simp),by simp [fee],
      fun q hq => (h q hq).2,fun _ _ yes => yes⟩
  | @merge π a b old ha hb ih =>
    intro Q h
    let w := a∪b
    have past {t : Mask V} (ht : t∈Q) (ne : t≠w) : available B π t := by
      rcases (h t ht).1 with inn|lst
      · exact Or.inl inn
      · exact Or.inr ((List.mem_cons.mp lst).resolve_left ne)
    by_cases use : w ∈ Q ∧ w ∉ B
    · have sub := (h w use.1).2
      let Q' := insert a (insert b (Q.erase w))
      have ready : ∀ q∈Q', available B π q ∧ q⊆S := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact ⟨ha,fun _ hh => sub (Finset.mem_union_left _ hh)⟩
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact ⟨hb,fun _ hh => sub (Finset.mem_union_right _ hh)⟩
        have pair := Finset.mem_erase.mp hq
        exact ⟨past pair.2 pair.1,(h q pair.2).2⟩
      obtain ⟨T,tb,price,small,hit⟩:=ih Q' ready
      have eq : fee B S (w::π)=fee B S π+1 := by simp [fee,sub,use.2]
      have k := Finset.card_insert_le a (insert b (Q.erase w))
      have m := Finset.card_insert_le b (Q.erase w)
      have n := Finset.card_erase_of_mem use.1
      have pos := Finset.card_pos.mpr ⟨w,use.1⟩
      change T.card ≤ (insert a (insert b (Q.erase w))).card + fee B S π at price
      refine ⟨T,tb,?_,small,?_⟩
      · change T.card ≤ Q.card + fee B S (w::π)
        omega
      · rintro v hv ⟨t,ht,mem⟩
        apply hit v hv
        by_cases e : t=w
        · subst t
          rcases Finset.mem_union.mp mem with aa|bb
          · exact ⟨a,by simp [Q'],aa⟩
          · exact ⟨b,by simp [Q'],bb⟩
        · exact ⟨t,by simp [Q',Finset.mem_erase.mpr ⟨e,ht⟩],mem⟩
    · have ready : ∀q∈Q, available B π q ∧ q⊆S := by
        intro q hq
        by_cases e : q=w
        · subst q
          exact ⟨Or.inl (by by_contra no; exact use ⟨hq,no⟩),(h w hq).2⟩
        · exact ⟨past hq e,(h q hq).2⟩
      obtain ⟨T,tb,price,small,hit⟩:=ih Q ready
      refine ⟨T,tb,?_,small,hit⟩
      change T.card ≤ Q.card + fee B S (w::π)
      by_cases z : w⊆S ∧ w∉B <;> simp [fee,z] at price ⊢ <;> omega

end Grant9792.LocalUnion
