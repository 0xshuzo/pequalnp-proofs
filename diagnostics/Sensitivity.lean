import PEqualNP.Defs

namespace CliqueSensitivity

variable {α : Type*} [DecidableEq α]

noncomputable def support (f : Finset α → Bool) (H : Finset α) : Finset α := by
  classical
  exact H.filter fun e => ∃ X⊆H, e∈X ∧ f X≠f (X.erase e)

theorem inside (f : Finset α → Bool) (H : Finset α) : support f H⊆H :=
  Finset.filter_subset _ _

theorem trim (f : Finset α → Bool) (X H : Finset α) (sub : X⊆H) :
    f X=f (X∩support f H) := by
  classical
  let D := support f H
  suffices aux : ∀ m, ∀ X : Finset α, X.card=m → X⊆H → f X=f (X∩D) by
    exact aux _ X rfl sub
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T sz hT
    by_cases ds : T⊆D
    · rw [Finset.inter_eq_left.mpr ds]
    obtain ⟨e,he,hD⟩ := Finset.not_subset.mp ds
    have val : f T=f (T.erase e) := by
      by_contra ne
      exact hD (Finset.mem_filter.mpr ⟨hT he,T,hT,he,ne⟩)
    have cut : T.erase e∩D=T∩D := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2⟩
      · exact fun h => ⟨⟨fun eq => hD (eq ▸ h.2),h.1⟩,h.2⟩
    have lt : (T.erase e).card<m := by
      have h0 := Finset.card_erase_of_mem he
      have h1 := Finset.card_pos.mpr ⟨_,he⟩
      omega
    exact val.trans ((ih _ lt _ rfl ((Finset.erase_subset _ _).trans hT)).trans (congrArg f cut))

theorem self (f : Finset α → Bool) (H : Finset α) : support f (support f H)=support f H := by
  classical
  let D := support f H
  apply Finset.Subset.antisymm (inside _ _)
  intro e he
  obtain ⟨_,X,hX,ex,diff⟩ := Finset.mem_filter.mp he
  have inter : (X∩D).erase e=X.erase e∩D := by
    ext z; simp only [Finset.mem_inter,Finset.mem_erase]; tauto
  apply Finset.mem_filter.mpr
  refine ⟨he,X∩D,Finset.inter_subset_right,Finset.mem_inter.mpr ⟨ex,he⟩,?_⟩
  intro same
  have te := trim f (X.erase e) H ((Finset.erase_subset _ _).trans hX)
  exact diff ((trim f X H hX).trans (same.trans ((congrArg f inter).trans te.symm)))

theorem gate (f g : Finset α → Bool) (op : Bool → Bool → Bool) (H : Finset α) :
    support (fun X => op (f X) (g X)) H ⊆ support f H ∪ support g H := by
  classical
  intro e he
  obtain ⟨eh,X,hX,ex,ne⟩ := Finset.mem_filter.mp he
  by_cases h : f X=f (X.erase e)
  · apply Finset.mem_union_right; apply Finset.mem_filter.mpr
    exact ⟨eh,X,hX,ex,fun eq => ne (congrArg₂ op h eq)⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eh,X,hX,ex,h⟩)

inductive Assembly (good : Finset α → Prop) : Finset α → Prop where
  | leaf {S} : S.card≤1 → good S → Assembly good S
  | join {A B} : Assembly good A → Assembly good B → good (A∪B) → Assembly good (A∪B)

theorem fromCircuit (F : ℕ → Finset α → Bool) (root : ℕ)
    (rules : ∀ j≤root, (∀ H : Finset α, (support (F j) H).card≤1) ∨
      ∃ a<j, ∃ b<j, ∃ op : Bool → Bool → Bool, F j=fun X => op (F a X) (F b X)) :
    ∀ H : Finset α, support (F root) H=H →
      Assembly (fun S => S⊆H ∧ ∃ j≤root, support (F j) S=S) H := by
  classical
  intro H sens
  let G := fun S => S⊆H ∧ ∃ j≤root, support (F j) S=S
  have go : ∀ j, j≤root → ∀ T, T⊆H → Assembly G (support (F j) T) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro jr T tH
      let S := support (F j) T
      have prop : G S := ⟨(inside _ _).trans tH,j,jr,self _ _⟩
      rcases rules j jr with atom|⟨a,aj,b,bj,op,rule⟩
      · exact Assembly.leaf (atom T) prop
      · have incl : S⊆support (F a) S∪support (F b) S := by
          have restrict : support (F j) S⊆support (F a) S∪support (F b) S := by
            conv_lhs => rw [rule]
            exact gate _ _ _ _
          rwa [show support (F j) S=S from self _ _] at restrict
        have eq : support (F a) S∪support (F b) S=S :=
          Finset.Subset.antisymm (Finset.union_subset (inside _ _) (inside _ _)) incl
        have made := Assembly.join (ih a aj (aj.le.trans jr) S prop.1)
                    (ih b bj (bj.le.trans jr) S prop.1) (eq.symm ▸ prop)
        exact eq ▸ made
  have result := go root le_rfl H (Finset.Subset.rfl)
  rw [sens] at result
  exact result

end CliqueSensitivity
