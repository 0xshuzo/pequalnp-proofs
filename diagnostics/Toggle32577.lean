import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]
def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
theorem legal_sub {N : E→Finset E} {A B : Finset E} (h : legal N A) (s : B⊆A) : legal N B :=
  fun i hi j hj => h i (s hi) j (s hj)

def single (A Z : Finset E) : Prop := ∃e,(e∉A ∧ Z=insert e A) ∨ (e∉Z ∧ A=insert e Z)

noncomputable def moveSet [Fintype E] (N : E→Finset E) : Finset (Finset E×Finset E) := by
  classical
  exact Finset.univ.filter fun q => legal N q.1 ∧ single q.1 q.2 ∧ legal N q.2

noncomputable def toggleLabel (N : E→Finset E) (S : Finset E) (x : E) : Finset E := by
  classical
  exact if x∈S then S.erase x else if legal N (insert x S) then insert x S else S

theorem toggle_legal {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    legal N (toggleLabel N S x) := by
  classical
  by_cases u : x∈S
  · simpa [toggleLabel,u] using legal_sub s (Finset.erase_subset x S)
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v,s]

theorem toggle_twice {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    toggleLabel N (toggleLabel N S x) x=S := by
  classical
  by_cases u : x∈S
  · simp [toggleLabel,u,Finset.insert_erase u,s]
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v]

theorem single_toggle {N : E→Finset E} {A Z : Finset E} (z : legal N Z)
    (s : single A Z) : ∃e,toggleLabel N A e=Z := by
  classical
  obtain ⟨e,forward|back⟩ := s
  · obtain ⟨out,rfl⟩ := forward
    exact ⟨e,by simp [toggleLabel,out,z]⟩
  · obtain ⟨out,rfl⟩ := back
    exact ⟨e,by simp [toggleLabel,out]⟩

theorem move_energy [Fintype E] [Nonempty E] (N : E→Finset E) (f : Finset E→ℝ) :
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈moveSet N,(f q.1-f q.2)^2) ≤
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let slot (q : Finset E × Finset E) := if h : ∃e,toggleLabel N q.1 e=q.2 then h.choose else Classical.choice inferInstance
  have flips (q : Finset E × Finset E) (h : q∈moveSet N) : toggleLabel N q.1 (slot q)=q.2 := by
    obtain ⟨_,s,z⟩ := (Finset.mem_filter.mp h).2
    have ok := single_toggle z s
    simpa [slot,ok] using ok.choose_spec
  let enc (q : Finset E×Finset E) := (q.1,slot q)
  apply Finset.sum_le_sum_of_injOn enc
  · intro j hj k hk eq
    have sa : j.1=k.1 := congrArg Prod.fst eq
    have sl : slot j=slot k := congrArg Prod.snd eq
    apply Prod.ext sa
    rw [←flips j hj,←flips k hk,sa,sl]
  · rintro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.1⟩,Finset.mem_univ _⟩
  · intro p hp
    change (f p.1-f p.2)^2≤(f p.1-f (toggleLabel N p.1 (slot p)))^2
    rw [flips p hp]
  · intro p _ _
    exact sq_nonneg _

end PEqualNP.Outside.Sweep32577
