import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_165_aux
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
abbrev L := Literal V
def row (v : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((v,h),true))
def pair (v w : Fin 5) (h : Fin 4) : C := {((v,h),false),((w,h),false)}
def rv (h : Fin 4) : V := (0,h)
def ret (v : V) := v.1=0 ∧ v.2.val < 3
instance (v : V) : Decidable (ret v) := inferInstanceAs (Decidable (v.1=0 ∧ v.2.val < 3))
def join (v : V) (a b : C) := a.erase (v,true) ∪ b.erase (v,false)
def tag (s : Fin 125) (h : Fin 4) := s.val / (5^h.val) % 5
def front (s : Fin 125) : C := Finset.univ.image fun h : Fin 4 =>
  ( (Fin.ofNat 5 (tag s h),h),decide (tag s h=0))
def next (s : Fin 125) (h : Fin 4) (q : Fin 4) := Fin.ofNat 125 (s.val+(q.val+1)*5^h.val)
def count (s : Fin 125) := (Finset.univ.filter (fun h : Fin 4=>tag s h ≠ 0)).card
def incl (s t : Fin 125) := ∀ h,tag s h=0 ∨ tag s h=tag t h
def perm (r : Fin 24) (h : Fin 4) : Fin 5 := ![![1, 2, 3, 4], ![1, 2, 4, 3], ![1, 3, 2, 4], ![1, 3, 4, 2], ![1, 4, 2, 3], ![1, 4, 3, 2], ![2, 1, 3, 4], ![2, 1, 4, 3], ![2, 3, 1, 4], ![2, 3, 4, 1], ![2, 4, 1, 3], ![2, 4, 3, 1], ![3, 1, 2, 4], ![3, 1, 4, 2], ![3, 2, 1, 4], ![3, 2, 4, 1], ![3, 4, 1, 2], ![3, 4, 2, 1], ![4, 1, 2, 3], ![4, 1, 3, 2], ![4, 2, 1, 3], ![4, 2, 3, 1], ![4, 3, 1, 2], ![4, 3, 2, 1]] r h
def full (r : Fin 24) := Fin.ofNat 125 ((perm r 0).val+5*(perm r 1).val+25*(perm r 2).val)
def key (i : Fin 40) : Fin 24 := ![0, 9, 16, 18, 0, 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] i
def level (i : Fin 40) : Nat := if i.val < 4 then 1 else if i.val < 16 then 2 else 3
def hit (s : Fin 125) (i : Fin 40) := count s=level i ∧ incl s (full (key i))
def positive (r : Fin 24) (l : L) : Bool :=
    decide (ret l.1 ∨ (l.2 = decide (l.1.1=perm r l.1.2)))
def Sat (u : L → Bool) (C : C) := ∃ l∈C,u l=true
instance (u : L → Bool) (C : C) : Decidable (Sat u C) := inferInstanceAs (Decidable (∃ l∈C,u l=true))
instance (s t : Fin 125) : Decidable (incl s t) := inferInstanceAs (Decidable (∀ h,tag s h=0 ∨ tag s h=tag t h))
instance (s : Fin 125) (i : Fin 40) : Decidable (hit s i) := inferInstanceAs (Decidable (count s=level i ∧ incl s (full (key i))))


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rawData :
    (row 0=front 0) ∧ (∀ i h,(rv h,true) ∈ row i → i=0) ∧
    (∀ i h,(rv h,false) ∉ row i) ∧
    (∀ a b v h,(rv h,true) ∉ pair a b v) ∧
    (∀ a b v h,a ≠ b → (rv h,false) ∈ pair a b v → ∃ q : Fin 4,pair a b v=pair 0 q.succ h) ∧
    (∀ s i,front s=row i → s=0) ∧
    (∀ s a b v,front s ≠ pair a b v) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem slotData :
    (∀ s h,(rv h,false) ∉ front s) ∧ (∀ s h,(rv h,true) ∈ front s → tag s h=0) ∧
    (∀ s h q,h.val < 3 → tag s h=0 → join (rv h) (front s) (pair 0 q.succ h)=front (next s h q)) ∧
    (∀ s h q,h.val < 3 → tag s h=0 → count (next s h q)=count s+1 ∧ incl s (next s h q)) ∧
    (∀ s t,front s=front t → s=t) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fullData :
    (∀ r i,Sat (positive r) (row i)) ∧ (∀ r a b v,a ≠ b → Sat (positive r) (pair a b v)) ∧
    (∀ r s,¬Sat (positive r) (front s) → s=full r) ∧
    (∀ r,count (full r)=3) ∧ (∀ i,level i ≤ 3) ∧ count 0=0 ∧
    (∀ s i j,hit s i → hit s j → i=j) := by decide +kernel

inductive Phase (K : V → Prop) (seeds : List C) : List C → Prop
  | nil : Phase K seeds []
  | ax {t a} : Phase K seeds t → a ∈ PHP 5 4 → Phase K seeds (a::t)
  | res {t a b v} : Phase K seeds t → a∈t++seeds → b∈t++seeds → K v →
      (v,true)∈a → (v,false)∈b → Phase K seeds (join v a b::t)

lemma rawSplit {a : C} (ha : a ∈ PHP 5 4) :
    (∃ i,a=row i) ∨ ∃ i j h,i ≠ j ∧ a=pair i j h := by
  rcases ha with ⟨i,e⟩|⟨i,j,h,ne,e⟩
  · exact Or.inl ⟨i,e⟩
  · exact Or.inr ⟨i,j,h,ne,e⟩

lemma phaseNormal {t} (d : Phase ret [] t) :
    ∀ a∈t,a∈PHP 5 4 ∨ ∃ s,a=front s := by
  induction d with
  | nil => simp
  | ax d ha ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact Or.inl ha
    · exact ih _ old
  | @res t a b v d am bm kv pa nb ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨vv,h⟩ := v
      obtain ⟨e,lt⟩ := kv
      subst vv
      have pos : ∃ s,a=front s := by
        rcases ih a (by simpa using am) with raw|done
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,_,rfl⟩
          · have eq := rawData.2.1 i h pa
            exact ⟨0,eq ▸ rawData.1⟩
          · exact ((rawData.2.2.2.1 i j z h) pa).elim
        · exact done
      have neg : ∃ q : Fin 4,b=pair 0 q.succ h := by
        rcases ih b (by simpa using bm) with raw|⟨s,rfl⟩
        · rcases rawSplit raw with ⟨i,rfl⟩|⟨i,j,z,ne,rfl⟩
          · exact ((rawData.2.2.1 i h) nb).elim
          · exact rawData.2.2.2.2.1 i j z h ne nb
        · exact ((slotData.1 s h) nb).elim
      obtain ⟨s,rfl⟩ := pos
      obtain ⟨q,rfl⟩ := neg
      exact Or.inr ⟨next s h q,slotData.2.2.1 s h q lt (slotData.2.1 s h pa)⟩
    · exact ih _ old

end PEqualNP.Outside.L_pcx_165_aux
