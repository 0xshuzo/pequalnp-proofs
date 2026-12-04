import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.SignatureBank

/-- A separated supplier may depend arbitrarily on the whole board on its shore. -/
def product {R C J : Type} (a : (R→Prop)→J→Prop) (b : (C→Prop)→J→Prop)
    (X : R→Prop) (Y : C→Prop) := ∃ j, a X j ∧ b Y j

def matrix {R C : Type} (G : R→C→Prop) (X : R→Prop) (Y : C→Prop) :=
  ∃ r c, X r ∧ Y c ∧ G r c

def singleton {C : Type} (c i : C) := i=c

def liftColumn {C J : Type} (b : (C→Prop)→J→Prop) (Y : C→Prop) (j : J) :=
  ∃ c, Y c ∧ b (singleton c) j

theorem singletonExact {R C J : Type} {a : (R→Prop)→J→Prop} {b : (C→Prop)→J→Prop}
    {G : R→C→Prop}
    (test : ∀ X c, product a b X (singleton c) ↔ matrix G X (singleton c))
    (X : R→Prop) (Y : C→Prop) : product a (liftColumn b) X Y ↔ matrix G X Y := by
  constructor
  · rintro ⟨j,aj,c,yc,bj⟩
    obtain ⟨r,k,xr,h,edge⟩ := (test X c).mp ⟨j,aj,bj⟩
    change k=c at h
    exact ⟨r,c,xr,yc,h ▸ edge⟩
  · rintro ⟨r,c,xr,yc,edge⟩
    obtain ⟨j,aj,bj⟩ := (test X c).mpr ⟨r,c,xr,rfl,edge⟩
    exact ⟨j,aj,c,yc,bj⟩

theorem bilateral {R C J : Type} {a : (R→Prop)→J→Prop} {b : (C→Prop)→J→Prop}
    {G : R→C→Prop}
    (test : ∀ r c, product a b (singleton r) (singleton c) ↔ G r c)
    (X : R→Prop) (Y : C→Prop) : product (liftColumn a) (liftColumn b) X Y ↔ matrix G X Y := by
  constructor
  · rintro ⟨j,⟨r,xr,ar⟩,c,yc,bc⟩
    exact ⟨r,c,xr,yc,(test r c).mp ⟨j,ar,bc⟩⟩
  · rintro ⟨r,c,xr,yc,rc⟩
    obtain ⟨j,ar,bc⟩:=(test r c).mpr rc
    exact ⟨j,⟨r,xr,ar⟩,c,yc,bc⟩

end PEqualNP.Outside.L_meta_9838.SignatureBank
