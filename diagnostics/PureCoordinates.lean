import PEqualNP.Defs

namespace PureCoordinates

def Edge {α : Type*} [DecidableEq α] (N : Finset α) (l g : ℕ) (f : Finset α → Prop) :=
  ∀ s t : Finset α, s ⊆ t → s \ N=t \ N → l≤s.card → t.card≤l+g → (f s ↔ f t)

theorem connected {α : Type*} [DecidableEq α] (N : Finset α) (l g : ℕ) (hg : 1≤g)
    (f : Finset α → Prop) (edge : Edge N l g f) (s t : Finset α)
    (base : s\N=t\N) (sl : l≤s.card) (su : s.card≤l+g)
    (tl : l≤t.card) (tu : t.card≤l+g) : f s ↔ f t := by
  classical
  let δ := fun s t : Finset α => (s\t).card+(t\s).card
  generalize hm : δ s t = d
  induction d using Nat.strong_induction_on generalizing s t with
  | h d ih =>
    by_cases st : s⊆t
    · exact edge s t st base sl tu
    by_cases ts : t⊆s
    · exact (edge t s ts base.symm tl su).symm
    obtain ⟨a,as,at'⟩ := Finset.not_subset.mp st
    obtain ⟨b,bt,bs⟩ := Finset.not_subset.mp ts
    have aneg : a∈N := by
      by_contra ha
      have ai : a∈s\N := Finset.mem_sdiff.mpr ⟨as,ha⟩
      rw [base] at ai; exact at' (Finset.mem_sdiff.mp ai).1
    have bneg : b∈N := by
      by_contra hb
      have bi : b∈t\N := Finset.mem_sdiff.mpr ⟨bt,hb⟩
      rw [←base] at bi; exact bs (Finset.mem_sdiff.mp bi).1
    by_cases hh : l < s.card
    · let z := s.erase a
      have zs : z⊆s := Finset.erase_subset _ _
      have bz : z\N=s\N := by
        ext x
        simp only [z,Finset.mem_sdiff,Finset.mem_erase]
        by_cases h : x=a <;> simp_all
      have c := Finset.card_erase_of_mem as
      have zl : l≤z.card := by dsimp [z]; omega
      have zu : z.card≤l+g := (Finset.card_le_card zs).trans su
      have first : z\t = (s\t).erase a := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_erase]; tauto
      have snd : t\z = t\s := by
        ext x
        simp only [z,Finset.mem_sdiff,Finset.mem_erase]
        by_cases h : x=a <;> simp_all
      have dec : δ z t < d := by
        have ac := Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨as,at'⟩)
        have p := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨as,at'⟩⟩
        dsimp [δ] at hm ⊢; rw [first,snd]; omega
      exact (edge z s zs bz zl su).symm.trans (ih _ dec z t (bz.trans base) zl zu tl tu rfl)
    · let z := insert b s
      have sz : s ⊆ z := Finset.subset_insert _ _
      have bz : z\N=s\N := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert]
        by_cases h : x=b <;> simp_all
      have c := Finset.card_insert_of_notMem bs
      have zl : l≤z.card := sl.trans (Finset.card_le_card sz)
      have zu : z.card≤l+g := by dsimp [z]; omega
      have first : z\t = s\t := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert]
        by_cases h : x=b <;> simp_all
      have snd : t\z = (t\s).erase b := by
        ext x; simp only [z,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]; tauto
      have dec : δ z t < d := by
        have ac := Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨bt,bs⟩)
        have p := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨bt,bs⟩⟩
        dsimp [δ] at hm ⊢; rw [first,snd]; omega
      exact (edge s z sz bz.symm sl zu).trans (ih _ dec z t (bz.trans base) zl zu tl tu rfl)

theorem literalEdge (cl : Fin A → Fin B → Finset (Fin n × Bool)) (N : Finset (Fin n))
    (pure : ∀ a b p, p∈cl a b → p.1∈N → p.2=false)
    (f : Finset (Fin n) → Prop)
    (mono : ∀ s t : Finset (Fin n), s ⊆ t → l ≤ s.card → t.card ≤ l+g → f s → f t)
    (formula : ∀ S : Finset (Fin n), l≤S.card → S.card≤l+g →
      (f S ↔ ∃ a, ∀ b, ∃ p∈cl a b, (p.1∈S ↔ p.2=true))) : Edge N l g f := by
  intro s t st eq sl tu
  refine ⟨mono _ _ st sl tu,?_⟩
  intro ft
  obtain ⟨a,good⟩ := (formula _ (sl.trans (Finset.card_le_card st)) tu).mp ft
  apply (formula _ sl ((Finset.card_le_card st).trans tu)).mpr
  refine ⟨a,fun b => ?_⟩
  obtain ⟨⟨i,sign⟩,hc,ss⟩ := good b
  refine ⟨(i,sign),hc,?_⟩
  cases sign with
  | false => exact ⟨fun si => ss.mp (st si),fun h => Bool.noConfusion h⟩
  | true =>
    have ni : i∉N := fun h => Bool.noConfusion (pure a b (i,true) hc h)
    have tt : i∈t\N := Finset.mem_sdiff.mpr ⟨ss.mpr rfl,ni⟩
    rw [←eq] at tt
    exact ⟨fun _ => rfl,fun _ => (Finset.mem_sdiff.mp tt).1⟩

end PureCoordinates
