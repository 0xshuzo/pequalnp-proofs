import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18810.Blocker
abbrev V := Fin 26
abbrev I := Fin 13
abbrev M := Fin 14
def point (p : I) : V := Fin.castAdd 13 p
def line (l : I) : V := Fin.natAdd 13 l
def pair (p l : I) : Sym2 V := s(point p,line l)
def inc (p l : I) : Prop := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
instance (p l : I) : Decidable (inc p l) := by unfold inc; infer_instance
def choices : List (List I) := [[0, 1, 2, 3, 5, 6, 9, 10, 4, 12, 11, 7, 8], [1, 4, 3, 6, 0, 8, 2, 7, 9, 5, 10, 11, 12], [9, 2, 11, 12, 4, 5, 7, 3, 8, 10, 6, 1, 0], [3, 10, 5, 4, 7, 1, 6, 8, 11, 9, 0, 12, 2], [3, 10, 2, 6, 4, 1, 9, 7, 8, 5, 11, 12, 0], [1, 2, 3, 12, 7, 5, 6, 10, 4, 9, 0, 11, 8], [0, 4, 11, 3, 5, 6, 7, 8, 9, 12, 10, 1, 2], [9, 1, 5, 4, 0, 8, 2, 3, 11, 10, 6, 7, 12], [0, 2, 3, 6, 4, 1, 9, 8, 11, 5, 10, 7, 12], [1, 10, 3, 4, 0, 5, 9, 7, 8, 12, 6, 11, 2], [0, 10, 5, 6, 7, 8, 2, 3, 4, 9, 11, 1, 12], [9, 4, 2, 3, 5, 1, 6, 7, 11, 10, 0, 12, 8], [1, 4, 2, 12, 7, 6, 9, 3, 8, 5, 10, 11, 0], [0, 1, 5, 3, 4, 6, 2, 7, 8, 9, 10, 11, 12]]
def marks : List (List Nat) := [[9537, 8321, 6161, 10305, 8468, 548, 2088, 10770, 12820, 9256, 12610, 12834, 9602], [4642, 292, 802, 648, 2113, 12353, 68, 328, 66, 2180, 1041, 2072, 4116], [24, 6210, 9352, 1298, 5160, 1154, 4881, 33, 2440, 577, 2088, 1092, 584], [2180, 1560, 68, 4132, 642, 2328, 9346, 5252, 1057, 4370, 644, 385, 2081]]
def P (j : M) (l : I) : I := (choices.getD j.val []).getD l.val 0
def mask (c : Nat) (l : I) : Nat := (marks.getD c []).getD l.val 0
def choice (a b c d : I) : M :=
  ⟨Nat.log2 (16383 ^^^ (mask 0 a ||| mask 1 b ||| mask 2 c ||| mask 3 d))%14,by omega⟩

def star (a b c d : I) : Prop := (a=b ∧ a=c ∧ a=d) ∨ (a=b+1 ∧ a=c+3 ∧ a=d+9)
def avoids (j : M) (a b c d : I) : Prop :=
  P j a ≠ a ∧ P j b ≠ b+1 ∧ P j c ≠ c+3 ∧ P j d ≠ d+9
instance (a b c d : I) : Decidable (star a b c d) := by unfold star; infer_instance
instance (j : M) (a b c d : I) : Decidable (avoids j a b c d) := by unfold avoids; infer_instance
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem valid : ∀ j l, inc (P j l) l := by decide +kernel
theorem perms : ∀ j : M, ∀ l k : I, P j l=P j k → l=k := by decide +kernel
theorem apart : ∀ p l : I, point p ≠ line l := by decide +kernel
theorem eqPair (p l q k : I) : pair p l=pair q k ↔ p=q ∧ l=k := by
  change s(point p,line l) = s(point q,line k) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨a,b⟩|⟨a,_⟩)
    · exact ⟨Fin.ext (congrArg Fin.val a), Fin.ext (by have h := congrArg Fin.val b; change 13+l.val=13+k.val at h; omega)⟩
    · exact False.elim (apart _ _ a)
  · rintro ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩

def fourEdges (a b c d : I) : Finset (Sym2 V) :=
  {pair a a, pair (b+1) b, pair (c+3) c, pair (d+9) d}

theorem disjoint {a b c d : I} {j : M} (avo : avoids j a b c d) (l : I) :
    pair (P j l) l ∉ fourEdges a b c d := by
  have ⟨ha,hb,hc,hd⟩ := avo
  simp only [fourEdges,Finset.mem_insert,Finset.mem_singleton,eqPair]
  rintro (⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩)
  · exact ha h
  · exact hb h
  · exact hc h
  · exact hd h

theorem thirteen (j : M) (K : Finset V) (covers : ∀ l : I, point (P j l)∈K ∨ line l∈K) :
    13 ≤ K.card := by
  let pick (l : I) := if point (P j l) ∈ K then point (P j l) else line l
  have mem (l : I) : pick l ∈ K := by
    by_cases h : point (P j l) ∈ K
    · simpa [pick,h] using h
    · simpa [pick,h] using (covers l).resolve_left h
  have inj : Function.Injective pick := by
    intro l k h
    by_cases hl : point (P j l)∈K <;> by_cases hk : point (P j k)∈K <;>
      simp only [pick,hl,hk,ite_true,ite_false] at h
    · exact perms j l k (Fin.ext (congrArg Fin.val h))
    · exact False.elim (apart _ _ h)
    · exact False.elim (apart _ _ h.symm)
    · apply Fin.ext; have e := congrArg Fin.val h; change 13+l.val=13+k.val at e; omega
  let f (l : I) : {v // v∈K} := ⟨pick l,mem l⟩
  have ht := Fintype.card_le_of_injective f (fun x y eq => inj (congrArg Subtype.val eq))
  simpa using ht

private theorem page0 : ∀ b c d : I, star 0 b c d ∨ avoids (choice 0 b c d) 0 b c d := by decide +kernel
private theorem page1 : ∀ b c d : I, star 1 b c d ∨ avoids (choice 1 b c d) 1 b c d := by decide +kernel
private theorem page2 : ∀ b c d : I, star 2 b c d ∨ avoids (choice 2 b c d) 2 b c d := by decide +kernel
private theorem page3 : ∀ b c d : I, star 3 b c d ∨ avoids (choice 3 b c d) 3 b c d := by decide +kernel
private theorem page4 : ∀ b c d : I, star 4 b c d ∨ avoids (choice 4 b c d) 4 b c d := by decide +kernel
private theorem page5 : ∀ b c d : I, star 5 b c d ∨ avoids (choice 5 b c d) 5 b c d := by decide +kernel
private theorem page6 : ∀ b c d : I, star 6 b c d ∨ avoids (choice 6 b c d) 6 b c d := by decide +kernel
private theorem page7 : ∀ b c d : I, star 7 b c d ∨ avoids (choice 7 b c d) 7 b c d := by decide +kernel
private theorem page8 : ∀ b c d : I, star 8 b c d ∨ avoids (choice 8 b c d) 8 b c d := by decide +kernel
private theorem page9 : ∀ b c d : I, star 9 b c d ∨ avoids (choice 9 b c d) 9 b c d := by decide +kernel
private theorem page10 : ∀ b c d : I, star 10 b c d ∨ avoids (choice 10 b c d) 10 b c d := by decide +kernel
private theorem page11 : ∀ b c d : I, star 11 b c d ∨ avoids (choice 11 b c d) 11 b c d := by decide +kernel
private theorem page12 : ∀ b c d : I, star 12 b c d ∨ avoids (choice 12 b c d) 12 b c d := by decide +kernel

theorem certificate (a b c d : I) : star a b c d ∨ avoids (choice a b c d) a b c d := by
  fin_cases a <;> first | apply page0 | apply page1 | apply page2 | apply page3 | apply page4 | apply page5 | apply page6 | apply page7 | apply page8 | apply page9 | apply page10 | apply page11 | apply page12

theorem fourBlocker (a b c d : I) (K : Finset V) (small : K.card≤12)
  (covers : ∀ p l : I, inc p l → pair p l ∉ fourEdges a b c d → point p∈K ∨ line l∈K) :
  star a b c d := by
  rcases certificate a b c d with done | avoidsAll
  · exact done
  · have h := thirteen (choice a b c d) K (fun l =>
      covers _ _ (valid _ _) (disjoint avoidsAll l))
    omega

end PEqualNP.Outside.L_meta_18810.Blocker
