import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.MedianRepair

variable {R S : Type}
abbrev Rel (R S : Type) := R → S → Prop
def hit (G : Rel R S) (X : Set R) (Y : Set S) := ∃ r ∈ X, ∃ s ∈ Y, G r s
def maj (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)
def lock (G A B : Rel R S) := ∀ r s u v, A r s → B u v →
  ¬G r s → ¬G u v → G r v ∨ G u s

theorem pairSafe (G A B : Rel R S) :
    (∀ X Y, hit A X Y → hit B X Y → hit G X Y) ↔ lock G A B := by
  classical
  constructor
  · intro ok r s u v a b rs uv
    let X : Set R := {r,u}
    let Y : Set S := {s,v}
    have h := ok X Y ⟨r,by simp [X],s,by simp [Y],a⟩ ⟨u,by simp [X],v,by simp [Y],b⟩
    obtain ⟨i,hi,j,hj,g⟩ := h
    have I : i=r ∨ i=u := by simpa [X] using hi
    have J : j=s ∨ j=v := by simpa [Y] using hj
    rcases I with rfl|rfl <;> rcases J with rfl|rfl <;> tauto
  · intro ok X Y ⟨r,hr,s,hs,a⟩ ⟨u,hu,v,hv,b⟩
    by_cases rs : G r s
    · exact ⟨r,hr,s,hs,rs⟩
    by_cases uv : G u v
    · exact ⟨u,hu,v,hv,uv⟩
    rcases ok _ _ _ _ a b rs uv with cross|cross
    · exact ⟨r,hr,v,hv,cross⟩
    · exact ⟨u,hu,s,hs,cross⟩

theorem hitSingle (G : Rel R S) (r : R) (s : S) : hit G {r} {s} ↔ G r s := by
  simp [hit]

theorem exactMedian (G A B C : Rel R S) :
    (∀ X Y, maj (hit A X Y) (hit B X Y) (hit C X Y) ↔ hit G X Y) ↔
      (∀ r s, G r s → maj (A r s) (B r s) (C r s)) ∧
        lock G A B ∧ lock G A C ∧ lock G B C := by
  constructor
  · intro ok
    refine ⟨?_,(pairSafe _ _ _).mp ?_,(pairSafe _ _ _).mp ?_,(pairSafe _ _ _).mp ?_⟩
    · intro r s g
      have h := (ok {r} {s}).mpr ((hitSingle _ _ _).mpr g)
      simpa only [hitSingle] using h
    · intro X Y a b
      exact (ok X Y).mp (Or.inl ⟨a,b⟩)
    · intro X Y a c
      exact (ok X Y).mp (Or.inr (Or.inl ⟨a,c⟩))
    · intro X Y b c
      exact (ok X Y).mp (Or.inr (Or.inr ⟨b,c⟩))
  · rintro ⟨cov,ab,ac,bc⟩ X Y
    constructor
    · rintro (⟨a,b⟩|⟨a,c⟩|⟨b,c⟩)
      · exact (pairSafe _ _ _).mpr ab X Y a b
      · exact (pairSafe _ _ _).mpr ac X Y a c
      · exact (pairSafe _ _ _).mpr bc X Y b c
    · rintro ⟨r,hr,s,hs,g⟩
      have lift (D : Rel R S) (d : D r s) : hit D X Y := ⟨r,hr,s,hs,d⟩
      rcases cov r s g with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩
      · exact Or.inl ⟨lift _ a,lift _ b⟩
      · exact Or.inr (Or.inl ⟨lift _ a,lift _ c⟩)
      · exact Or.inr (Or.inr ⟨lift _ b,lift _ c⟩)

def demand (G A B : Rel R S) (r : R) (s : S) := G r s ∧ ¬(A r s ∧ B r s)
def ceiling (G A B : Rel R S) (u : R) (v : S) := G u v ∨
  ∀ r s, (A r s ∨ B r s) → ¬G r s → G r v ∨ G u s

theorem thirdInterval (G A B C : Rel R S) :
    (∀ X Y, maj (hit A X Y) (hit B X Y) (hit C X Y) ↔ hit G X Y) ↔
    lock G A B ∧ (∀ r s,G r s → A r s ∨ B r s) ∧
      (∀ r s,demand G A B r s → C r s) ∧ (∀ r s,C r s → ceiling G A B r s) := by
  classical
  rw [exactMedian]
  constructor
  · rintro ⟨cov,ab,ac,bc⟩
    refine ⟨ab,?_,?_,?_⟩
    · intro r s g
      have h := cov r s g
      unfold maj at h
      tauto
    · rintro r s ⟨g,n⟩
      have h := cov r s g
      unfold maj at h
      tauto
    · intro u v c
      by_cases good : G u v
      · exact Or.inl good
      · right
        rintro r s (a|b) bad
        · exact ac _ _ _ _ a c bad good
        · exact bc _ _ _ _ b c bad good
  · rintro ⟨ab,has,lo,hi⟩
    refine ⟨?_,ab,?_,?_⟩
    · intro r s g
      by_cases both : A r s ∧ B r s
      · exact Or.inl both
      have c := lo r s ⟨g,both⟩
      rcases has _ _ g with a|b
      · exact Or.inr (Or.inl ⟨a,c⟩)
      · exact Or.inr (Or.inr ⟨b,c⟩)
    · intro r s u v a c n m
      exact ((hi u v c).resolve_left m) r s (Or.inl a) n
    · intro r s u v b c n m
      exact ((hi u v c).resolve_left m) r s (Or.inr b) n

end PEqualNP.Outside.L_meta_9743.MedianRepair
