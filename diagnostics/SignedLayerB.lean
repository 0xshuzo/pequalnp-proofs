import PEqualNP.Defs

namespace SignedLayer
abbrev Coord (k q : ℕ) := Fin k × Bool × Fin q
def holes (w : Fin k → Fin q) : Finset (Coord k q) :=
  (Finset.univ : Finset (Fin k × Bool)).image fun t => (t.1,t.2,w t.1)
def Y (w : Fin k → Fin q) : Finset (Coord k q) := (holes w)ᶜ
def sat {α : Type*} (C : Finset (α × Bool)) (S : Finset α) : Prop :=
  ∃ p ∈ C, (p.1 ∈ S ↔ p.2 = true)
def pos (S : Finset (Coord k q)) := ∃ i : Fin k, ∃ b : Bool, ∀ j : Fin q, (i,b,j) ∈ S

theorem memY (w : Fin k → Fin q) (i : Fin k) (b : Bool) (j : Fin q) :
    (i,b,j) ∈ Y w ↔ j ≠ w i := by
  change (i,b,j) ∈ (holes w)ᶜ ↔ _
  rw [Finset.mem_compl]
  apply not_congr
  constructor
  · intro h
    obtain ⟨⟨u,c⟩,_,he⟩ := Finset.mem_image.mp h
    have hui : u = i := congrArg Prod.fst he
    have hv : w u = j := congrArg (fun p : Coord k q => p.2.2) he
    simpa only [hui] using hv.symm
  · rintro rfl
    exact Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩

theorem sizeY (w : Fin k → Fin q) : (Y w).card = k * (2*q) - k*2 := by
  have inj : Function.Injective (fun t : Fin k × Bool => ((t.1,t.2,w t.1) : Coord k q)) := by
    intro a b h
    exact Prod.ext (congrArg (fun p : Coord k q => p.1) h) (congrArg (fun p : Coord k q => p.2.1) h)
  rw [Y, Finset.card_compl,holes,Finset.card_image_of_injective _ inj]
  simp [Coord]

theorem negative (w : Fin k → Fin q) : ¬ pos (Y w) := by
  rintro ⟨i,b,allj⟩
  exact (memY w i b _).mp (allj (w i)) rfl

theorem interpolate {α : Type*} [DecidableEq α] (C : Finset (α × Bool))
    {x y z : Finset α} (hx : ¬ sat C x) (hy : ¬ sat C y)
    (hl : x ∩ y ⊆ z) (hu : z ⊆ x ∪ y) : ¬ sat C z := by
  rintro ⟨⟨a,b⟩,hc,hh⟩
  cases b with
  | true =>
    have hz : a ∈ z := hh.mpr rfl
    rcases Finset.mem_union.mp (hu hz) with h|h
    · exact hx ⟨(a,true),hc,by simp [h]⟩
    · exact hy ⟨(a,true),hc,by simp [h]⟩
  | false =>
    have ax : a ∈ x := by
      by_contra h; exact hx ⟨(a,false),hc,by simp [h]⟩
    have ay : a ∈ y := by
      by_contra h; exact hy ⟨(a,false),hc,by simp [h]⟩
    exact Bool.noConfusion (hh.mp (hl (Finset.mem_inter.mpr ⟨ax,ay⟩)))

theorem hybrid (w v : Fin k → Fin q) (hne : w ≠ v) :
    ∃ z : Finset (Coord k q), z.card = (Y w).card ∧ pos z ∧
      Y w ∩ Y v ⊆ z ∧ z ⊆ Y w ∪ Y v := by
  classical
  have hi : ∃ i, w i ≠ v i := by
    by_contra! h; exact hne (funext h)
  obtain ⟨i,hi⟩ := hi
  let a : Coord k q := (i,false,w i)
  let b : Coord k q := (i,true,v i)
  have ax : a ∉ Y w := fun h => (memY w i false _).mp h rfl
  have ay : a ∈ Y v := (memY v i false _).mpr hi
  have bx : b ∈ Y w := (memY w i true _).mpr hi.symm
  have byy : b ∉ Y v := fun h => (memY v i true _).mp h rfl
  refine ⟨insert a ((Y w).erase b),?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => ax (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem bx]
    have := Finset.card_pos.mpr ⟨b,bx⟩
    omega
  · refine ⟨i,false,fun j => ?_⟩
    by_cases h : j=w i
    · subst j; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨by simp [b],(memY w i false j).mpr h⟩
  · intro c hc
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => byy (e ▸ hy),hx⟩)
  · intro c hc
    rcases Finset.mem_insert.mp hc with eq | h
    · exact Finset.mem_union_right _ (eq.symm ▸ ay)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mp h).2

theorem lower (cl : Fin M → Finset (Coord k q × Bool))
    (rep : ∀ S : Finset (Coord k q), S.card = k*(2*q)-k*2 →
      (pos S ↔ ∀ a, sat (cl a) S)) : q^k ≤ M := by
  classical
  have bad (w : Fin k → Fin q) : ∃ a, ¬ sat (cl a) (Y w) := by
    by_contra! allgood
    exact negative w ((rep _ (sizeY w)).mpr allgood)
  choose witness hw using bad
  have inj : Function.Injective witness := by
    intro w v eq
    by_contra hne
    obtain ⟨z,hz,hp,hl,hu⟩ := hybrid w v hne
    have e : ¬ sat (cl (witness w)) (Y v) := by rw [eq]; exact hw v
    exact interpolate _ (hw w) e hl hu ((rep z (hz.trans (sizeY w))).mp hp _)
  simpa using Fintype.card_le_of_injective witness inj
end SignedLayer
