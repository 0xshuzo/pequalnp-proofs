import PEqualNP.Defs
import Mathlib
namespace Boundary18488
abbrev W := Fin 42
def inc (p l : W) := p.val<21 ∧ 21≤l.val ∧ (l.val+21-p.val)%21 ∈ ([0,5,7,17,20]:List ℕ)
def edge (a b : W) := inc a b ∨ inc b a
instance (a b : W) : Decidable (edge a b) := by unfold edge inc; infer_instance
def fire (S : Finset W) := ∃ a∈S,∃ b∈S,edge a b
def trig (A B S : Finset W) := A⊆S ∨ B⊆S
theorem swap (a b : W) : edge a b ↔ edge b a := or_comm
theorem irr : ∀ a, ¬edge a a := by decide +kernel
set_option maxHeartbeats 0 in
theorem degrees : ∀ a : W,∃ b c : W,b≠c ∧ edge a b ∧ edge a c := by decide +kernel
set_option maxHeartbeats 0 in
theorem separate : ∀ a b : W, a≠b → ∃ c : W, edge a c ∧ ¬edge b c := by decide +kernel
lemma noSingle (a : W) : ¬fire {a} := by
  rintro ⟨b,hb,c,hc,e⟩
  have ba := Finset.mem_singleton.mp hb
  have ca := Finset.mem_singleton.mp hc
  exact irr a (by simpa only [ba,ca] using e)
lemma two (a b : W) (e : edge a b) : fire (insert a {b}) :=
  ⟨a,Finset.mem_insert_self ..,b,Finset.mem_insert_of_mem (Finset.mem_singleton_self b),e⟩
lemma noTwo (a b : W) (e : ¬edge a b) : ¬fire (insert a {b}) := by
  rintro ⟨x,hx,y,hy,h⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact irr _ h
  · exact e h
  · exact e ((swap _ _).mp h)
  · exact irr _ h
lemma monoFire {S T : Finset W} (le : S⊆T) : fire S → fire T :=
  fun ⟨a,ha,b,hb,e⟩ => ⟨a,le ha,b,le hb,e⟩
lemma monoTrig {A B S T : Finset W} (le : S⊆T) : trig A B S → trig A B T :=
  fun h => h.elim (fun q => Or.inl (q.trans le)) (fun q => Or.inr (q.trans le))

theorem arm {A B : Finset W} {a : W} (ha : a∈A) (na : a∉B)
    (change : ∀ S : Finset W, ¬fire S → fire (insert a S) →
      ¬trig A B S ∧ trig A B (insert a S)) : A={a} := by
  obtain ⟨b,c,ne,eb,ec⟩ := degrees a
  have fit (w : W) (e : edge a w) : A⊆insert a {w} := by
    obtain ⟨old,new⟩ := change {w} (noSingle w) (two a w e)
    rcases new with h|h
    · exact h
    · apply False.elim
      apply old
      right
      intro y hy
      rcases Finset.mem_insert.mp (h hy) with eq|mem
      · exact (na (eq ▸ hy)).elim
      · exact mem
  apply Finset.Subset.antisymm
  · intro t ht
    obtain h|h := Finset.mem_insert.mp (fit b eb ht)
    · exact Finset.mem_singleton.mpr h
    obtain z|z := Finset.mem_insert.mp (fit c ec ht)
    · exact Finset.mem_singleton.mpr z
    exact (ne ((Finset.mem_singleton.mp h).symm.trans (Finset.mem_singleton.mp z))).elim
  · simpa using ha

theorem gap {A B : Finset W} (ab : ¬A⊆B) (ba : ¬B⊆A) :
    ∃ v∈A∪B, ∃ S : Finset W, ¬fire S ∧ fire (insert v S) ∧
      (trig A B (insert v S) ↔ trig A B S) := by
  classical
  by_contra bad
  have ch (v) (hv : v∈A∪B) (S : Finset W) (old : ¬fire S) (new : fire (insert v S)) :
      ¬trig A B S ∧ trig A B (insert v S) := by
    have nne : ¬(trig A B (insert v S) ↔ trig A B S) :=
      fun same => bad ⟨v,hv,S,old,new,same⟩
    have forward := monoTrig (A:=A) (B:=B) (Finset.subset_insert v S)
    constructor
    · intro y
      exact nne ⟨fun _ => y,forward⟩
    · by_contra n
      exact nne ⟨fun z => (n z).elim,forward⟩
  obtain ⟨a,aa,an⟩ := Finset.not_subset.mp ab
  obtain ⟨b,bb,bn⟩ := Finset.not_subset.mp ba
  have eqA : A={a} := arm aa an (ch a (Finset.mem_union_left _ aa))
  have eqB : B={b} := by
    apply arm bb bn
    intro S old new
    simpa only [trig,or_comm] using ch b (Finset.mem_union_right _ bb) S old new
  have ne : a≠b := fun h => an (h ▸ bb)
  obtain ⟨c,ac,bc⟩ := separate a b ne
  let T : Finset W := insert b {c}
  have no : ¬fire T := noTwo b c bc
  have yes : fire (insert a T) := monoFire (by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv|hv
    · exact Finset.mem_insert.mpr (Or.inl hv)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (two a c ac)
  have h := (ch a (Finset.mem_union_left _ aa) T no yes).1
  exact h (Or.inr (by rw [eqB]; simpa [T]))
end Boundary18488
