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

def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))


theorem flip (I F M : Finset E) {j : E} (same : j∈M ↔ j∈I) :
    j∈xorSet (xorSet I F) M ↔ j∈F := by
  simp only [mem_xor]
  tauto

theorem flip' (I F M : Finset E) {j : E} (same : j∈M ↔ j∈F) :
    j∈xorSet (xorSet I F) M ↔ j∈I := by
  simp only [mem_xor]
  tauto

theorem cleaned {N : E→Finset E} {I F T B M : Finset E}
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (fr : frontier N (xorSet I F) T ⊆ B) (mid : middle I F T B M) :
    legal N ((xorSet (xorSet I F) M)\B) := by
  let H := xorSet (xorSet I F) M
  have typ (j : E) (hj : j∈H\B) :
      (j∈T → j∈I) ∧ (j∉T → j∈F) := by
    obtain ⟨hm,jb⟩ := Finset.mem_sdiff.mp hj
    exact ⟨fun jt => (flip' I F M (mid.1 j jt)).mp hm,
      fun jt => (flip I F M (mid.2 j jt jb)).mp hm⟩
  have cross (i j : E) (ih : i∈H\B) (jh : j∈H\B) (it : i∈T) (jt : j∉T) :
      j∉N i := by
    intro edge
    have ji := (typ i ih).1 it
    have jf := (typ j jh).2 jt
    have notI : j∉I := fun his => hi i ji j his edge
    exact (Finset.mem_sdiff.mp jh).2 (fr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inr ⟨jf,notI⟩),jt,i,it,edge⟩))
  intro i ih j jh
  by_cases it : i∈T <;> by_cases jt : j∈T
  · exact hi i ((typ i ih).1 it) j ((typ j jh).1 jt)
  · exact cross i j ih jh it jt
  · exact fun edge => cross j i jh ih jt it (sym j i edge)
  · exact hf i ((typ i ih).2 it) j ((typ j jh).2 jt)

theorem restore {U V M B C : Finset E}
    (outside : (xorSet U M)\B=(xorSet V M)\C)
    (inside : (xorSet U M)∩B=(xorSet V M)∩C) : U=V := by
  ext j
  have out := Finset.ext_iff.mp outside j
  have inc := Finset.ext_iff.mp inside j
  simp only [Finset.mem_sdiff,Finset.mem_inter,mem_xor] at out inc
  tauto

theorem recover {I F L G T B M : Finset E} (same : xorSet I F=xorSet L G)
    (first : middle I F T B M) (second : middle L G T B M)
    (tags : I∩B=L∩B) : I=L ∧ F=G := by
  have src : I=L := by
    ext j
    by_cases jb : j∈B
    · simpa [jb] using Finset.ext_iff.mp tags j
    · by_cases jt : j∈T
      · have d := Finset.ext_iff.mp same j
        have dst := (first.1 j jt).symm.trans (second.1 j jt)
        simp only [mem_xor] at d
        tauto
      · exact (first.2 j jt jb).symm.trans (second.2 j jt jb)
  subst L
  refine ⟨rfl,?_⟩
  ext j
  have d := Finset.ext_iff.mp same j
  simp only [mem_xor] at d
  tauto

theorem small_tag (S : Finset E) (k : Nat) (bound : S.card≤k) :
    ∃ tags : Fin k → Option E,∀e,e∈S ↔ ∃j,tags j=some e := by
  classical
  let f := Fintype.equivFin (↥S)
  let tag (j : Fin k) : Option E :=
    if h : j.val<Fintype.card (↥S) then some ((f.symm ⟨j.val,h⟩).val) else none
  refine ⟨tag,?_⟩
  intro e
  constructor
  · intro he
    let x : ↥S := ⟨e,he⟩
    let t := f x
    have hk : t.val<k := lt_of_lt_of_le t.isLt (by simpa using bound)
    refine ⟨⟨t.val,hk⟩,?_⟩
    have ht : t.val<Fintype.card (↥S) := t.isLt
    dsimp only [tag]
    rw [dif_pos ht]
    change some (f.symm (f x)).val=some x.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j,jm⟩
    dsimp only [tag] at jm
    split at jm
    next h =>
      have eq := Option.some.inj jm
      exact eq ▸ (f.symm ⟨j.val,h⟩).property
    next => contradiction

end PEqualNP.Outside.Sweep32577
