import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.RepairCofactor

variable {L R : Type}
def Hit (E : L → R → Prop) (X : L → Prop) (Y : R → Prop) :=
  ∃ i j, X i ∧ Y j ∧ E i j
def Sub {T : Type} (X Y : T → Prop) := ∀ i, X i → Y i
def Mono (D : (L → Prop) → (R → Prop) → Prop) :=
  ∀ X X' Y Y', Sub X X' → Sub Y Y' → D X Y → D X' Y'
def one {T : Type} (i : T) (j : T) := j=i
variable (E : L → R → Prop) (Q D R₀ : (L → Prop) → (R → Prop) → Prop)
def Shield := ∀ X Y, Hit E X Y ↔ Q X Y ∧ (¬D X Y ∨ R₀ X Y)

theorem forcedRescue (ok : Shield E Q D R₀) (mq : Mono Q) (md : Mono D)
    (a : L) (b : R) (extra : Q (one a) (one b)) (bad : ¬E a b) (X : L → Prop) (Y : R → Prop)
    (xa : X a) (yb : Y b) : Hit E X Y ↔ R₀ X Y := by
  classical
  have left : Sub (one a) X := by rintro i (h : i=a); exact h.symm ▸ xa
  have right : Sub (one b) Y := by rintro j (h : j=b); exact h.symm ▸ yb
  have mask : D (one a) (one b) := by
    by_contra h
    obtain ⟨i,j,(hi : i=a),(hj : j=b),edge⟩ := (ok _ _).mpr ⟨extra,Or.inl h⟩
    subst i; subst j; exact bad edge
  have dx := md _ _ _ _ left right mask
  have qx := mq _ _ _ _ left right extra
  constructor
  · intro h; exact ((ok _ _).mp h).2.resolve_left (fun k => k dx)
  · intro h; exact (ok _ _).mpr ⟨qx,Or.inr h⟩

theorem cofactor (a : L) (b : R) (X : L → Prop) (Y : R → Prop) (xa : X a) (yb : Y b) :
    Hit E X Y ↔ (∃ i, X i ∧ E i b) ∨ (∃ j, Y j ∧ E a j) ∨
      Hit E (fun i => X i ∧ ¬E i b ∧ i≠a) (fun j => Y j ∧ ¬E a j ∧ j≠b) := by
  classical
  constructor
  · rintro ⟨i,j,xi,yj,e⟩
    by_cases ib : E i b
    · exact Or.inl ⟨i,xi,ib⟩
    by_cases aj : E a j
    · exact Or.inr (Or.inl ⟨j,yj,aj⟩)
    have ia : i≠a := by intro h; exact aj (h ▸ e)
    have jb : j≠b := by intro h; exact ib (h ▸ e)
    exact Or.inr (Or.inr ⟨i,j,⟨xi,ib,ia⟩,⟨yj,aj,jb⟩,e⟩)
  · rintro (⟨i,xi,ib⟩ | ⟨j,yj,aj⟩ | ⟨i,j,xi,yj,e⟩)
    · exact ⟨i,b,xi,yb,ib⟩
    · exact ⟨a,j,xa,yj,aj⟩
    · exact ⟨i,j,xi.1,yj.1,e⟩

-- Rows and columns of the literal incidence board have their posted order.
def row (i : Fin 7) := [11,69,98,49,88,44,22].getD i.val 0
def adj (i j : Fin 7) := (row i).testBit j.val
def lefts (i j : Fin 7) : List (Fin 7) :=
  (List.finRange 7).filter fun a => a!=i && !(adj a j)
def rights (i j : Fin 7) : List (Fin 7) :=
  (List.finRange 7).filter fun b => b!=j && !(adj i b)
def profile (i j : Fin 7) :=
  let ls := lefts i j
  let rs := rights i j
  ls.length==3 && rs.length==3 &&
  ls.all (fun a => (rs.filter (adj a)).length==2) &&
  rs.all (fun b => (ls.filter (fun a => adj a b)).length==2)
theorem sixCycleProfile : ∀ i j : Fin 7, adj i j=false → profile i j=true := by decide
end PEqualNP.Outside.L_meta_9753.RepairCofactor
