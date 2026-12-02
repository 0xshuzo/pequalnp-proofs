import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.GuardFaces

variable {V : Type} [DecidableEq V]
abbrev Pred (V : Type) := Finset V → Prop
def Inc (a : Pred V) := ∀ ⦃x y : Finset V⦄, x⊆y → a x → a y
def Rank (k : Nat) (a : Pred V) := ∀ ⦃x : Finset V⦄, a x → ∃ t⊆x,t.card≤k ∧ a t
def gated (a b h : Pred V) (x : Finset V) := a x ∨ b x ∧ ¬h x

theorem faces {f a b h : Pred V} {d r : Nat}
    (mf : Inc f) (ma : Inc a) (mb : Inc b) (mh : Inc h)
    (rf : Rank d f) (ra : Rank d a) (rb : Rank d b) (rh : Rank r h)
    (small : ∀ t : Finset V, t.card ≤ d+r → (f t ↔ gated a b h t)) :
    ∀ x, f x ↔ gated a b h x := by
  intro x
  constructor
  · intro fx
    obtain ⟨e,ex,ec,fe⟩ := rf fx
    by_cases active : h x
    · obtain ⟨u,ux,uc,hu⟩ := rh active
      have sub : e∪u⊆x := Finset.union_subset ex ux
      have bound : (e∪u).card≤d+r := (Finset.card_union_le _ _).trans (Nat.add_le_add ec uc)
      have got := (small _ bound).mp (mf Finset.subset_union_left fe)
      rcases got with A|⟨_,no⟩
      · exact Or.inl (ma sub A)
      · exact False.elim (no (mh Finset.subset_union_right hu))
    · have got := (small e (by omega)).mp fe
      rcases got with A|⟨B,_⟩
      · exact Or.inl (ma ex A)
      · exact Or.inr ⟨mb ex B,active⟩
  · rintro (A|⟨B,no⟩)
    · obtain ⟨e,ex,ec,smallA⟩ := ra A
      exact mf ex ((small e (by omega)).mpr (Or.inl smallA))
    · obtain ⟨e,ex,ec,smallB⟩ := rb B
      exact mf ex ((small e (by omega)).mpr (Or.inr ⟨smallB,fun he => no (mh ex he)⟩))

def Graph (g : Set (V × V)) (x : Finset V) := ∃ i j, (i,j)∈g ∧ i∈x ∧ j∈x
theorem graphInc (g : Set (V × V)) : Inc (Graph g) := by
  rintro x y sub ⟨i,j,e,hi,hj⟩
  exact ⟨i,j,e,sub hi,sub hj⟩
theorem graphRank (g : Set (V × V)) : Rank 2 (Graph g) := by
  rintro x ⟨i,j,e,hi,hj⟩
  refine ⟨{i,j},?_,?_,i,j,e,by simp,by simp⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with e|e
    · exact e ▸ hi
    · exact (Finset.mem_singleton.mp e) ▸ hj
  · by_cases eq : i=j <;> simp [eq]
theorem four {f a b h : Set (V × V)}
    (small : ∀ t : Finset V,t.card ≤ 4 → (Graph f t ↔ gated (Graph a) (Graph b) (Graph h) t)) :
    ∀ x, Graph f x ↔ gated (Graph a) (Graph b) (Graph h) x :=
  faces (graphInc f) (graphInc a) (graphInc b) (graphInc h)
    (graphRank f) (graphRank a) (graphRank b) (graphRank h) small

def touches (P x : Finset V) := ∃ p∈P,p∈x
theorem erase_joint {f a b : Pred V} (mf : Inc f) (P Q : Finset V)
    (real : ∀ x, f x ↔ gated a b (fun t => touches P t ∧ touches Q t) x) :
    ∀ x, f x ↔ a x ∨ b (x \ P) ∨ b (x \ Q) := by
  classical
  intro x
  have projected (s : Finset V) (miss : ¬touches s x) : x \ s = x := by
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨And.left,fun hi => ⟨hi,fun hs => miss ⟨i,hs,hi⟩⟩⟩
  have clear (u : Finset V) : ¬touches u (x \ u) := by
    rintro ⟨i,hi,yes⟩
    exact (Finset.mem_sdiff.mp yes).2 hi
  constructor
  · intro fx
    rcases (real x).mp fx with ax|⟨bx,no⟩
    · exact Or.inl ax
    · by_cases p : touches P x
      · exact Or.inr (Or.inr (by rwa [projected Q (fun q => no ⟨p,q⟩)]))
      · exact Or.inr (Or.inl (by rwa [projected P p]))
  · rintro (ax|left|right)
    · exact (real x).mpr (Or.inl ax)
    · exact mf Finset.sdiff_subset ((real _).mpr (Or.inr ⟨left,fun z => clear P z.1⟩))
    · exact mf Finset.sdiff_subset ((real _).mpr (Or.inr ⟨right,fun z => clear Q z.2⟩))
end PEqualNP.Outside.L_meta_9755.GuardFaces
