import PEqualNP.Defs

namespace OneMessage
open Finset
abbrev V (k : ℕ) := Fin k × Bool
def mark (S : Finset (Fin k)) (i : Fin k) : V k := (i,decide (i∈S))
def flip (S : Finset (Fin k)) (i : Fin k) : V k := (i,!(decide (i∈S)))
def row (S : Finset (Fin k)) : Finset (V k) := Finset.univ.image (mark S)
def positive (x : Finset (V k)) := ∀ i : Fin k, ∃ b : Bool, (i,b) ∈ x
theorem markInj (S : Finset (Fin k)) : Function.Injective (mark S) :=
  fun _ _ h => congrArg Prod.fst h
theorem flipInj (S : Finset (Fin k)) : Function.Injective (flip S) :=
  fun _ _ h => congrArg Prod.fst h
theorem rowCard (S : Finset (Fin k)) : (row S).card=k := by
  rw [row,Finset.card_image_of_injective _ (markInj S)]; simp
theorem rowPos (S : Finset (Fin k)) : positive (row S) :=
  fun i => ⟨_,Finset.mem_image_of_mem (mark S) (Finset.mem_univ i)⟩

def top (S E : Finset (Fin k)) (a : Fin k) : Finset (V k) :=
  ((Finset.univ.erase a).image (mark S)) ∪ ((E.erase a).image (flip S))

theorem topCard {S E : Finset (Fin k)} {a : Fin k} (ha : a∈E) :
    (top S E a).card=(k-1)+(E.card-1) := by
  have dis : Disjoint ((Finset.univ.erase a).image (mark S)) ((E.erase a).image (flip S)) := by
    apply Finset.disjoint_left.mpr
    intro p ht hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hu
    have ji : j=i := congrArg Prod.fst eq
    subst j
    have wrong := congrArg Prod.snd eq
    by_cases h : i∈S <;> simp [mark,flip,h] at wrong
  rw [top,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (markInj S),
    Finset.card_image_of_injective _ (flipInj S),Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_erase_of_mem ha]
  simp

theorem noQuery (S E : Finset (Fin k)) (a : Fin k) (b : Bool) : (a,b)∉top S E a := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst eq)
  · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst eq)

theorem exactDiff (S T E : Finset (Fin k)) (a : Fin k) (su : S ⊆ E) (tu : T ⊆ E) :
    row T \ top S E a = {mark T a} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    by_cases ja : j=a
    · simp [ja]
    exfalso; apply hn
    by_cases same : (j∈T) ↔ (j∈S)
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨j,Finset.mem_erase.mpr ⟨ja,Finset.mem_univ _⟩,by simp [mark,same]⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have je : j∈E := by
        by_cases ht : j∈T
        · exact tu ht
        · by_cases hs : j∈S
          · exact su hs
          · exact False.elim (same (by simp [ht,hs]))
      refine ⟨j,Finset.mem_erase.mpr ⟨ja,je⟩,?_⟩
      by_cases ht : j∈T <;> by_cases hs : j∈S <;> simp_all [mark,flip]
  · intro h
    obtain rfl := Finset.mem_singleton.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem (mark T) (Finset.mem_univ _),noQuery S E a _⟩

theorem lower (k t g M : ℕ) (ht : 2*t ≤ g+2) (hk : g+2 ≤ k)
    (enc : Finset (V k) → Fin M) (out : Fin M → Finset (V k) → V k)
    (correct : ∀ x y : Finset (V k), x.card=k → y.card=k+g → positive x → ¬positive y →
      (x\y).card=1 → out (enc x) y ∈ x \ y) : Nat.choose k t ≤ M := by
  classical
  let L := (Finset.univ : Finset (Fin k)).powersetCard t
  let label := fun S : {s // s∈L} => enc (row S.val)
  have inj : Function.Injective label := by
    intro s u eq
    apply Subtype.ext
    by_contra hne
    have ex : ∃ a : Fin k, ¬(a∈s.val ↔ a∈u.val) := by
      by_contra! ha; exact hne (Finset.ext ha)
    obtain ⟨a,ha⟩ := ex
    have hs := (Finset.mem_powersetCard.mp s.property).2
    have hu := (Finset.mem_powersetCard.mp u.property).2
    let D := s.val ∪ u.val
    have hd : D.card ≤ g+2 := (Finset.card_union_le s.val u.val).trans (by omega)
    have bound : k-(g+2) ≤ Dᶜ.card := by simp only [Finset.card_compl,Fintype.card_fin]; omega
    obtain ⟨R,hR,hc⟩ := Finset.exists_subset_card_eq bound
    let E := Rᶜ
    have de : D ⊆ E := by
      intro b hb
      exact Finset.mem_compl.mpr (fun br => (Finset.mem_compl.mp (hR br)) hb)
    have hE : E.card=g+2 := by dsimp [E]; rw [Finset.card_compl,Fintype.card_fin,hc]; omega
    have ae : a ∈ E := by
      apply de
      by_cases w : a∈s.val
      · exact Finset.mem_union_left _ w
      · by_cases z : a∈u.val
        · exact Finset.mem_union_right _ z
        · exact False.elim (ha (by simp [w,z]))
    let y := top s.val E a
    have yc : y.card=k+g := by rw [show y=top s.val E a from rfl,topCard ae,hE]; omega
    have ny : ¬ positive y := fun h => by
      obtain ⟨b,hb⟩ := h a
      exact noQuery _ _ _ b hb
    have xs := exactDiff s.val s.val E a (Finset.subset_union_left.trans de) (Finset.subset_union_left.trans de)
    have xu := exactDiff s.val u.val E a (Finset.subset_union_left.trans de) (Finset.subset_union_right.trans de)
    have d₁ : row s.val \ y = {mark s.val a} := xs
    have d₂ : row u.val \ y = {mark u.val a} := xu
    have z₁ := correct (row s.val) y (rowCard s.val) yc (rowPos s.val) ny (by rw [d₁,Finset.card_singleton])
    have z₂ := correct (row u.val) y (rowCard u.val) yc (rowPos u.val) ny (by rw [d₂,Finset.card_singleton])
    change enc (row s.val)=enc (row u.val) at eq
    rw [d₁,Finset.mem_singleton,eq] at z₁
    rw [d₂,Finset.mem_singleton] at z₂
    have bit := congrArg Prod.snd (z₁.symm.trans z₂)
    apply ha
    by_cases hs : a∈s.val <;> by_cases hu : a∈u.val <;> simp_all [mark]
  simpa [L] using Fintype.card_le_of_injective label inj

end OneMessage
