import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]

def frontier (N : E → Finset E) (U T : Finset E) : Finset E := (U \ T) ∩ T.biUnion N
theorem mem_front {N : E → Finset E} {U T : Finset E} {x : E} :
    x∈frontier N U T ↔ x∈U ∧ x∉T ∧ ∃ y∈T,x∈N y := by simp [frontier,and_assoc]

def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
theorem mem_xor {I F : Finset E} {e : E} :
    e∈xorSet I F ↔ (e∈I ∧ e∉F) ∨ (e∈F ∧ e∉I) := by simp [xorSet]
def base (N : E→Finset E) (I F T : Finset E) : Finset E :=
  (F∩T) ∪ (I \ (T∪frontier N (xorSet I F) T))
def frame (N : E→Finset E) (U T : Finset E) (x : E) : Finset E :=
  insert x (frontier N U (insert x T))

theorem old_inside {N : E→Finset E} {U T : Finset E} {x : E} :
    frontier N U T ⊆ frame N U T x := by
  intro j hj
  by_cases eq : j=x
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · obtain ⟨ju,jt,y,yt,jy⟩ := mem_front.mp hj
    exact Finset.mem_insert.mpr (Or.inr (mem_front.mpr ⟨ju,by simpa [eq] using jt,
      y,Finset.mem_insert_of_mem yt,jy⟩))

theorem legal_sub {N : E→Finset E} {A B : Finset E} (h : legal N A) (s : B⊆A) : legal N B :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem legal_base (N : E→Finset E) (I F T : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F) : legal N (base N I F T) := by
  have cross (i j : E) (ift : i∈F∩T) (jr : j∈I\(T∪frontier N (xorSet I F) T)) :
      j∉N i := by
    intro ji
    obtain ⟨jf,jout⟩ := Finset.mem_sdiff.mp jr
    obtain ⟨ifin,it⟩ := Finset.mem_inter.mp ift
    have jnf : j∉F := fun m => hf i ifin j m ji
    have jt : j∉T := fun t => jout (Finset.mem_union.mpr (Or.inl t))
    exact jout (Finset.mem_union.mpr (Or.inr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inl ⟨jf,jnf⟩),jt,i,it,ji⟩)))
  intro i ib j jb
  rcases Finset.mem_union.mp ib with a|a <;> rcases Finset.mem_union.mp jb with b|b
  · exact hf i (Finset.mem_inter.mp a).1 j (Finset.mem_inter.mp b).1
  · exact cross i j a b
  · exact fun ji => cross j i b a (sym j i ji)
  · exact hi i (Finset.mem_sdiff.mp a).1 j (Finset.mem_sdiff.mp b).1

theorem base_empty (N : E→Finset E) (I F : Finset E) : base N I F ∅=I := by
  simp [base,frontier]

theorem base_done (N : E→Finset E) (I F : Finset E) : base N I F (xorSet I F)=F := by
  ext e
  simp [base,frontier,xorSet]
  tauto

def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))

theorem segment (N : E→Finset E) (I F T : Finset E) (x : E) :
    let U := xorSet I F
    let B := frame N U T x
    let A := base N I F T
    let Z := base N I F (insert x T)
    middle I F T B A ∧ middle I F T B Z ∧ xorSet A Z ⊆ B := by
  dsimp only
  let U := xorSet I F
  let B := frame N U T x
  have old (j : E) (jb : j∉B) : j∉frontier N U T := fun jf => jb (old_inside jf)
  have nx (j : E) (jb : j∉B) : j≠x ∧ j∉frontier N U (insert x T) :=
    ⟨fun eq => jb (Finset.mem_insert.mpr (Or.inl eq)),
      fun m => jb (Finset.mem_insert.mpr (Or.inr m))⟩
  have first : middle I F T B (base N I F T) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      simpa [base,jt,U] using (show (j∈I ∧ j∉frontier N U T) ↔ j∈I by simp [old j jb])
  have last : middle I F T B (base N I F (insert x T)) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      obtain ⟨ne,out⟩ := nx j jb
      simp [base,ne,jt,out,U] at *
  refine ⟨first,last,?_⟩
  intro j hj
  by_contra jb
  have eq : j∈base N I F T ↔ j∈base N I F (insert x T) := by
    by_cases jt : j∈T
    · exact (first.1 j jt).trans (last.1 j jt).symm
    · exact (first.2 j jt jb).trans (last.2 j jt jb).symm
  rcases mem_xor.mp hj with h|h <;> tauto

end PEqualNP.Outside.Sweep32577
