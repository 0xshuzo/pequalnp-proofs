import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.TwoTags
open PEqualNP.ProofComplexity Finset
variable {W : Type} [DecidableEq W]
def join (P Q : Clause W) (w : W) := P.erase (w,true) ∪ Q.erase (w,false)
inductive History (F : Set (Clause W)) : List (Clause W) → List (W × Clause W) → Prop
  | nil : History F [] []
  | ax {t s C} : History F t s → C∈F → History F (C::t) s
  | res {t s P Q w} : History F t s → P∈t → Q∈t → (w,true)∈P → (w,false)∈Q →
    History F (join P Q w::t) ((w,join P Q w)::s)

theorem annotate {F : Set (Clause W)} {t} (d : IsDerivation F t) : ∃ s, History F t s := by
  induction d with
  | nil => exact ⟨_,.nil⟩
  | ax d h ih => obtain ⟨s,w⟩ := ih; exact ⟨s,.ax w h⟩
  | res d p q r ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨v,a,b,rfl⟩ := r
    exact ⟨_,.res h p q a b⟩

private theorem fromParent (a : W → Bool) {C R : Clause W} {v : W} {b : Bool}
    (inc : C.erase (v,b) ⊆ R) (miss : a v ≠ b) (sc : ClauseSat a C) : ClauseSat a R := by
  obtain ⟨q,m,h⟩ := sc
  exact ⟨q,inc (mem_erase.mpr ⟨by rintro rfl; exact miss h,m⟩),h⟩

theorem sound {F : Set (Clause W)} {t s} (d : History F t s) (a : W → Bool)
    (sat : ∀ C∈F,ClauseSat a C) : ∀ C∈t, ClauseSat a C := by
  induction d with
  | nil => simp
  | ax d m ih => intro c h; rcases List.mem_cons.mp h with rfl|h; exact sat _ m; exact ih _ h
  | @res t s P Q w d p q _ _ ih =>
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · cases hw : a w with
      | false => exact fromParent (C:=P) a (fun _ z => mem_union_left _ z) (by simp [hw]) (ih _ p)
      | true => exact fromParent (C:=Q) a (fun _ z => mem_union_right _ z) (by simp [hw]) (ih _ q)
    · exact ih _ h

theorem shared {F : Set (Clause W)} {t s} (d : History F t s) (K : Clause W → Prop)
    (a b : W → Bool) (axok : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C)
    (skip : ∀ C∈t, ¬K C → ClauseSat a C ∨ ClauseSat b C)
    (agree : ∀ z∈s,K z.2 → a z.1=b z.1) : ∀ C∈t, ClauseSat a C ∨ ClauseSat b C := by
  induction d with
  | nil => simp
  | ax d m ih =>
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · exact axok _ m
    · exact ih (fun Z hz => skip Z (List.mem_cons_of_mem _ hz)) agree c h
  | @res t s P Q w d p q _ _ ih =>
    have prev := ih (fun Z hz => skip Z (List.mem_cons_of_mem _ hz))
      (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · by_cases use : K (join P Q w)
      · have eq := agree (w,join P Q w) (by simp) use
        change a w=b w at eq
        cases va : a w with
        | false =>
          rcases prev P p with h|h
          · exact Or.inl (fromParent (C:=P) a (fun _ z => mem_union_left _ z) (by simp [va]) h)
          · exact Or.inr (fromParent (C:=P) b (fun _ z => mem_union_left _ z) (by simp [←eq,va]) h)
        | true =>
          rcases prev Q q with h|h
          · exact Or.inl (fromParent (C:=Q) a (fun _ z => mem_union_right _ z) (by simp [va]) h)
          · exact Or.inr (fromParent (C:=Q) b (fun _ z => mem_union_right _ z) (by simp [←eq,va]) h)
      · exact skip _ (by simp) use
    · exact prev c m

end PEqualNP.Outside.L_pcx_167.TwoTags
