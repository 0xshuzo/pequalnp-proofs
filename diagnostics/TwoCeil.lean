import PEqualNP.Defs

open PEqualNP.ProofComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_9248.TwoCeil

abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

theorem single_of_not_safe {s : Val} {c : C} (ns : ¬ Safe s c) (nd : ¬ ∀ l ∈ c, Holds s (negLit l)) :
    Single s c := by
  classical
  push Not at nd
  obtain ⟨a,ha,hna⟩ := nd
  have noyes : ∀ l ∈ c, ¬ Holds s l := fun l hl yes => ns (Or.inl ⟨l,hl,yes⟩)
  have ua := unknown_of_neither (noyes a ha) hna
  refine ⟨a,ha,ua,?_⟩
  intro b hb ne
  by_contra nb
  exact ns (Or.inr ⟨a,ha,b,hb,Ne.symm ne,ua,unknown_of_neither (noyes b hb) nb⟩)


theorem firstOfTwo {G : Set C} {a b g : C} {s : Val} (db : ∀ d∈G, Safe s d)
    (pa : IsRUP G a) (pb : IsRUP (G∪{a}) b)
    (pg : IsRUP ((G∪{a})∪{b}) g) (cut : ∀ l∈g, Holds s (negLit l)) :
    Single s a ∨ Single s b := by
  by_cases sa : Safe s a
  · have saG : ∀ d∈G∪{a}, Safe s d := by
      rintro d (hd|eq)
      · exact db _ hd
      · exact (show d=a from eq).symm ▸ sa
    apply Or.inr
    apply single_of_not_safe _ (rup_not_dead saG pb)
    intro sb
    apply rup_not_dead (G:=(G∪{a})∪{b}) (s:=s) _ pg cut
    rintro d (hd|eq)
    · exact saG _ hd
    · exact (show d=b from eq).symm ▸ sb
  · exact Or.inl (single_of_not_safe sa (rup_not_dead db pa))

def slice (s : Val) (m : C) (u : L) : C := by
  classical
  exact m.filter (fun z => z=u ∨ Holds s (negLit z))
theorem member {s : Val} {m : C} {u z : L} : z∈slice s m u ↔ z∈m ∧ (z=u ∨ Holds s (negLit z)) := by
  classical
  simp [slice]

theorem smaller {s : Val} {m q : C} (safe : Safe s m)
    (sub : q ⊆ m) (one : Single s q) :
    ∃ l ∈ q, q ⊆ slice s m l ∧ slice s m l ⊂ m := by
  classical
  obtain ⟨l,hl,unknown,others⟩ := one
  have include : q ⊆ slice s m l := by
    intro z hz
    exact member.mpr ⟨sub hz,or_iff_not_imp_left.mpr (others z hz)⟩
  refine ⟨l,hl,include,?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun z hz => (member.mp hz).1,?_⟩
  intro he
  have forced : ∀ z∈m, z=l ∨ Holds s (negLit z) := by
    intro z hz
    exact (member.mp ((he.symm ▸ hz) : z∈slice s m l)).2
  rcases safe with ⟨z,hz,yes⟩|⟨x,hx,y,hy,ne,ux,uy⟩
  · rcases forced z hz with rfl|no
    · simp [Holds,unknown] at yes
    · exact clash_holds yes no
  · rcases forced x hx with rfl|no
    · have other := (forced y hy).resolve_left (Ne.symm ne)
      simp [Holds,negLit,uy] at other
    · simp [Holds,negLit,ux] at no

theorem twoCeilings {G : Set C} {a b g A B : C} {s : Val}
    (db : ∀ d∈G, Safe s d) (pa : IsRUP G a) (pb : IsRUP (G∪{a}) b)
    (pg : IsRUP ((G∪{a})∪{b}) g) (cut : ∀ l∈g, Holds s (negLit l))
    (sa : Safe s A) (sb : Safe s B) (ha : a ⊆ A) (hb : b ⊆ B) :
    (∃ l ∈ a, a ⊆ slice s A l ∧ slice s A l ⊂ A) ∨
    (∃ l ∈ b, b ⊆ slice s B l ∧ slice s B l ⊂ B) := by
  rcases firstOfTwo db pa pb pg cut with x|y
  · exact Or.inl (smaller sa ha x)
  · exact Or.inr (smaller sb hb y)
end PEqualNP.Outside.L_meta_9248.TwoCeil
