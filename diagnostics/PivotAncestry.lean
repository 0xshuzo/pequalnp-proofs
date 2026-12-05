import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_151_aux.PivotAncestry
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Entry (V : Type) := Clause V × Option V

inductive Tagged (F : Set (Clause V)) : List (Entry V) → Prop where
  | nil : Tagged F []
  | ax {t C} : Tagged F t → C ∈ F → Tagged F ((C,none)::t)
  | res {t P N} (v : V) : Tagged F t → P ∈ t.map Prod.fst → N ∈ t.map Prod.fst →
      (v,true) ∈ P → (v,false) ∈ N →
      Tagged F ((P.erase (v,true) ∪ N.erase (v,false),some v)::t)

theorem tags_exist {F : Set (Clause V)} {π : List (Clause V)} (h : IsDerivation F π) :
    ∃ t, Tagged F t ∧ t.map Prod.fst=π := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | @ax π C d raw ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨_,.ax ht raw,rfl⟩
  | @res π C D R d hc hd rule ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨v,hv,hw,rfl⟩ := rule
    exact ⟨_,.res v ht hc hd hv hw,rfl⟩

def Avoid (u : V) (C : Clause V) := ∀ l∈C, l.1 ≠ u

private theorem inherit_parent {u v : V} {s : Bool} {C R : Clause V}
    (free : Avoid u R) (off : v ≠ u) (sub : C.erase (v,s) ⊆ R) : Avoid u C := by
  intro l mem
  by_cases eq : l=(v,s)
  · subst l; exact off
  · exact free _ (sub (Finset.mem_erase.mpr ⟨eq,mem⟩))

private theorem pass {w : V→Bool} {C R : Clause V} {v : V} {s : Bool}
    (off : w v≠s) (sub : C.erase (v,s) ⊆ R) (h : ClauseSat w C) : ClauseSat w R := by
  obtain ⟨l,mem,val⟩ := h
  exact ⟨l, sub (Finset.mem_erase.mpr ⟨fun e => by subst l; exact off val,mem⟩),val⟩

theorem erased_sound {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (u : V) (w : V→Bool) (good : ∀ C∈F, Avoid u C → ClauseSat w C)
    (unread : ∀ C, (C,some u)∉t) :
    ∀ C∈t.map Prod.fst, Avoid u C → ClauseSat w C := by
  induction hist with
  | nil => simp
  | ax ht raw ih =>
    intro x hx free
    rcases List.mem_cons.mp hx with rfl|old
    · exact good _ raw free
    · exact ih (fun A h => unread A (List.Mem.tail _ h)) _ old free
  | @res t P N v ht hp hn vp vn ih =>
    intro x hx free
    have tail := ih (fun A h => unread A (List.Mem.tail _ h))
    rcases List.mem_cons.mp hx with rfl|old
    · have off : v ≠ u := by
        intro e; subst v; exact unread _ (List.Mem.head _)
      cases hv : w v with
      | false =>
        exact pass (by simp [hv]) Finset.subset_union_left
          (tail _ hp (inherit_parent free off Finset.subset_union_left))
      | true =>
        exact pass (by simp [hv]) Finset.subset_union_right
          (tail _ hn (inherit_parent free off Finset.subset_union_right))
    · exact tail _ old free

theorem sensitive {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (v : V) (a b : V→Bool) (same : ∀ i, i≠v → a i=b i)
    (raw : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C)
    (marked : ∀ C, (C,some v)∈t → ClauseSat a C ∨ ClauseSat b C) :
    ∀ C∈t.map Prod.fst, ClauseSat a C ∨ ClauseSat b C := by
  induction hist with
  | nil => simp
  | ax ht hr ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact raw _ hr
    · exact ih (fun X m => marked X (List.Mem.tail _ m)) _ old
  | @res t P N i ht hp hn vp vn ih =>
    intro C hc
    have tail := ih (fun X m => marked X (List.Mem.tail _ m))
    rcases List.mem_cons.mp hc with rfl|old
    · by_cases e : i=v
      · subst i; exact marked _ (List.Mem.head _)
      · have ab := same i e
        cases ha : a i with
        | false =>
          have hb : b i=false := ab.symm.trans ha
          exact (tail _ hp).imp (pass (by simp [ha]) Finset.subset_union_left)
            (pass (by simp [hb]) Finset.subset_union_left)
        | true =>
          have hb : b i=true := ab.symm.trans ha
          exact (tail _ hn).imp (pass (by simp [ha]) Finset.subset_union_right)
            (pass (by simp [hb]) Finset.subset_union_right)
    · exact tail _ old

theorem common_false {F : Set (Clause V)} {t : List (Entry V)} (hist : Tagged F t)
    (empty : (∅ : Clause V)∈t.map Prod.fst) (v : V) (R : Clause V)
    (sameLabel : ∀ C, (C,some v)∈t → C=R)
    (a b : V→Bool) (same : ∀ i, i≠v → a i=b i)
    (raw : ∀ C∈F, ClauseSat a C ∨ ClauseSat b C) :
    ¬ClauseSat a R ∧ ¬ClauseSat b R := by
  have ne : ¬(ClauseSat a R ∨ ClauseSat b R) := by
    intro yes
    have h:=sensitive hist v a b same raw (fun C m => (sameLabel C m) ▸ yes) _ empty
    simpa [ClauseSat] using h
  exact ⟨fun h=>ne (.inl h),fun h=>ne (.inr h)⟩
end PEqualNP.Outside.L_pcx_151_aux.PivotAncestry
