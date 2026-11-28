import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9829.ManyVeto
variable {P L I J : Type}
def fire (G : P → L → Prop) (x : Set P) (y : Set L) := ∃ p ∈ x, ∃ l ∈ y, G p l
def hits {T : Type} (S X : Set T) := ∃ t ∈ S, t ∈ X
def guarded (A : J → Set P) (B : J → Set L) (uses : I → J → Prop)
    (H : I → Set P → Set L → Prop) (x : Set P) (y : Set L) :=
  ∃ i, ¬H i x y ∧ ∃ j, uses i j ∧ hits (A j) x ∧ hits (B j) y

theorem rowOwner {G : P → L → Prop} {A : J → Set P} {B : J → Set L}
    {uses : I → J → Prop} {H : I → Set P → Set L → Prop}
    (mono : ∀ i x y y', y ⊆ y' → H i x y → H i x y')
    (full : ∀ x y, fire G x y ↔ guarded A B uses H x y)
    (p : P) (l : L) (edge : G p l) :
    ∃ j, p ∈ A j ∧ l ∈ B j ∧ ∀ t ∈ B j, G p t := by
  classical
  let Y : Set L := {t | t=l ∨ ¬G p t}
  have ly : l ∈ Y := Or.inl rfl
  have yes : fire G {p} Y := ⟨p,by simp,l,ly,edge⟩
  obtain ⟨i,off,j,usesj,⟨a,aa,ap⟩,⟨b,bb,byy⟩⟩ := (full _ _).mp yes
  obtain rfl := Set.mem_singleton_iff.mp ap
  have clean (t : L) (tb : t ∈ B j) : G p t := by
    by_contra gap
    have ty : t ∈ Y := Or.inr gap
    have sub : ({t} : Set L) ⊆ Y := by
      intro r hr
      simpa only [Set.mem_singleton_iff.mp hr] using ty
    have no : ¬ H i {p} {t} := fun yes => off (mono i _ _ _ sub yes)
    have www : guarded A B uses H {p} {t} :=
      ⟨i,no,j,usesj,⟨p,aa,by simp⟩,⟨t,tb,by simp⟩⟩
    obtain ⟨q,hq,r,hr,gr⟩ := (full _ _).mpr www
    obtain rfl := Set.mem_singleton_iff.mp hq
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact gap gr
  have bl : b=l := (show b=l ∨ ¬G p b from byy).resolve_right (fun h => h (clean b bb))
  exact ⟨j,aa,bl ▸ bb,clean⟩

theorem singleOwner {G : P → L → Prop}
    (sq : ∀ p q l r, G p l → G p r → G q l → G q r → p=q ∨ l=r)
    {S : Set L} {p q l r} (hl : l∈S) (hr : r∈S) (diff : l≠r)
    (pp : ∀ t∈S,G p t) (qq : ∀ t∈S,G q t) : p=q :=
  (sq p q l r (pp l hl) (pp r hr) (qq l hl) (qq r hr)).resolve_right diff

end PEqualNP.Outside.L_meta_9829.ManyVeto
