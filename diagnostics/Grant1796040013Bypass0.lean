import PEqualNP.Defs
namespace Grant1796040013.Bypass
variable {V : Type*} [Fintype V] [DecidableEq V]

def hits (N X : Finset V) : Prop := ∃ v ∈ N, v ∈ X

/-- Two points remain after the unique point inputs are set low. All paths
    of x cross the OR of x and w. Other paths may still transmit z. -/
def Board (A B X : Finset V) (x z : Bool) : Prop :=
  (x = true ∧ hits A X) ∨ (z = true ∧ hits B X)

theorem dominates (A B : Finset V) (sep : ∃ v ∈ A, v ∉ B)
    (w : Bool → Finset V → Bool) (incr : ∀ z X Y, X ⊆ Y → w z X=true → w z Y=true)
    (out : Bool → Finset V → Bool → Prop)
    (correct : ∀ x z X, out z X (x || w z X) ↔ Board A B X x z) :
    ∀ z X, w z X=true → z=true ∧ hits B X := by
  obtain ⟨a,ha,hb⟩ := sep
  intro z X yes
  let Y := insert a X
  have grows : X ⊆ Y := Finset.subset_insert _ _
  have lit := incr z X Y grows yes
  have wanted : Board A B Y true z := Or.inl ⟨rfl,a,ha,Finset.mem_insert_self _ _⟩
  have got := (correct true z Y).mpr wanted
  have move : out z Y (false || w z Y) := by simpa [lit] using got
  rcases (correct false z Y).mp move with ⟨h,_⟩ | ⟨tz,v,nb,inside⟩
  · contradiction
  · refine ⟨tz,v,nb,?_⟩
    rcases Finset.mem_insert.mp inside with eq|old
    · exact False.elim (hb (eq ▸ nb))
    · exact old

theorem bypass (A B : Finset V) (sep : ∃ v ∈ B, v ∉ A)
    (w : Bool → Finset V → Bool) (out : Finset V → Bool → Prop)
    (correct : ∀ x z X, out X (x || w z X) ↔ Board A B X x z) : False := by
  obtain ⟨b,hb,ha⟩ := sep
  have wanted : Board A B {b} true true := Or.inr ⟨rfl,b,hb,Finset.mem_singleton_self _⟩
  have got := (correct true true {b}).mpr wanted
  have moved : out {b} (true || w false {b}) := by simpa using got
  rcases (correct true false {b}).mp moved with ⟨_,i,hi,isi⟩ | ⟨h,_⟩
  · exact ha ((Finset.mem_singleton.mp isi) ▸ hi)
  · contradiction

/-- n=13, E=44. If the other doubled point is deleted with three
    reductions, its degree of at most four already suffices. -/
theorem threeSaved (degree small big : Nat) (d : degree≤4)
    (remaining : 55-degree≤small) (paid : small+3≤big) : 54≤big := by omega

end Grant1796040013.Bypass
