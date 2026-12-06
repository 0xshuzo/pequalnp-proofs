import PEqualNP.Defs
namespace RowChart
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def raw : Fin 45 → C := ![{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((1,0),true),((1,1),true),((1,2),true),((1,3),true)},{((2,0),true),((2,1),true),((2,2),true),((2,3),true)},{((3,0),true),((3,1),true),((3,2),true),((3,3),true)},{((4,0),true),((4,1),true),((4,2),true),((4,3),true)},{((0,0),false),((1,0),false)},{((0,1),false),((1,1),false)},{((0,2),false),((1,2),false)},{((0,3),false),((1,3),false)},{((0,0),false),((2,0),false)},{((1,0),false),((2,0),false)},{((0,1),false),((2,1),false)},{((1,1),false),((2,1),false)},{((0,2),false),((2,2),false)},{((1,2),false),((2,2),false)},{((0,3),false),((2,3),false)},{((1,3),false),((2,3),false)},{((0,0),false),((3,0),false)},{((1,0),false),((3,0),false)},{((2,0),false),((3,0),false)},{((0,1),false),((3,1),false)},{((1,1),false),((3,1),false)},{((2,1),false),((3,1),false)},{((0,2),false),((3,2),false)},{((1,2),false),((3,2),false)},{((2,2),false),((3,2),false)},{((0,3),false),((3,3),false)},{((1,3),false),((3,3),false)},{((2,3),false),((3,3),false)},{((0,0),false),((4,0),false)},{((1,0),false),((4,0),false)},{((2,0),false),((4,0),false)},{((3,0),false),((4,0),false)},{((0,1),false),((4,1),false)},{((1,1),false),((4,1),false)},{((2,1),false),((4,1),false)},{((3,1),false),((4,1),false)},{((0,2),false),((4,2),false)},{((1,2),false),((4,2),false)},{((2,2),false),((4,2),false)},{((3,2),false),((4,2),false)},{((0,3),false),((4,3),false)},{((1,3),false),((4,3),false)},{((2,3),false),((4,3),false)},{((3,3),false),((4,3),false)}]

private theorem rows : ∀ i : Fin 5, ∃ j : Fin 45,
    raw j = Finset.univ.image (fun h : Fin 4 => ((i,h),true)) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem collisions : ∀ i k : Fin 5, ∀ h : Fin 4, i≠k →
    ∃ j : Fin 45, raw j = {((i,h),false),((k,h),false)} := by decide +kernel
private theorem raw_complete (c : C) (hc : c ∈ PHP 5 4) : ∃ j, raw j = c := by
  rcases hc with ⟨i,hi⟩ | ⟨i,k,h,ne,hc⟩
  · simpa [hi] using rows i
  · simpa [hc] using collisions i k h ne
def assignment (w : Nat) (v : V) := w.testBit (4*v.1.val+v.2.val)
def meets (w : Nat) (c : C) := decide (∃ l∈c, assignment w l.1=l.2)
theorem meets_iff (w : Nat) (c : C) : meets w c=true ↔ ClauseSat (assignment w) c := by
  simp [meets,ClauseSat]
theorem sound_res {c d r : C} (w : Nat) (h : IsResolvent c d r)
    (a : ClauseSat (assignment w) c) (b : ClauseSat (assignment w) d) : ClauseSat (assignment w) r := by
  obtain ⟨v,_,_,rfl⟩ := h
  cases e : assignment w v with
  | false =>
    obtain ⟨l,m,t⟩ := a
    have ne : l≠(v,true) := by rintro rfl;simp [e] at t
    exact ⟨l,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,m⟩),t⟩
  | true =>
    obtain ⟨l,m,t⟩ := b
    have ne : l≠(v,false) := by rintro rfl;simp [e] at t
    exact ⟨l,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,m⟩),t⟩
theorem private_source {π : List C} (d : IsDerivation (PHP 5 4) π) {i : Fin 45} {w : Nat}
    (models : ∀ j : Fin 45, j=i ∨ meets w (raw j)=true) :
    raw i∈π ∨ ∀a∈π, ClauseSat (assignment w) a := by
  induction d with
  | nil => simp
  | @ax t c _ inc ih =>
    rcases ih with yes|prior
    · exact Or.inl (List.mem_cons_of_mem _ yes)
    · obtain ⟨j,rfl⟩:=raw_complete c inc
      rcases models j with rfl|s
      · exact Or.inl List.mem_cons_self
      · right
        intro a m
        rcases List.mem_cons.mp m with rfl|old
        · exact (meets_iff _ _).mp s
        · exact prior a old
  | @res t c e r _ mc me rs ih =>
    rcases ih with yes|prior
    · exact Or.inl (List.mem_cons_of_mem _ yes)
    · right
      intro a m
      rcases List.mem_cons.mp m with rfl|old
      · exact sound_res w rs (prior c mc) (prior e me)
      · exact prior a old


def goal : C := {((0,0),true)}
def selected : Fin 19 → Fin 45 := ![0,6,7,8,11,12,13,15,20,21,22,23,26,33,34,35,36,37,41]
def witness : Fin 19 → Nat := ![74880,84002,75844,74888,82562,82472,74884,75848,74882,74792,74312,82564,98888,136322,136232,135752,139592,266884,528968]

def dropped (c : C) : Prop := ∃ l∈c,
  (l.1=(0,1) ∧ l.2=true) ∨ (l.1≠(0,1) ∧ (l.1.1=0 ∨ l.1.2=1) ∧ l.2=false)
instance (c : C) : Decidable (dropped c) := by unfold dropped; infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem test : ∀ k : Fin 19, meets (witness k) goal=false ∧
    ∀ j : Fin 45, j=selected k ∨ meets (witness k) (raw j)=true := by decide +kernel
theorem distinct : ∀ i j : Fin 19, raw (selected i)=raw (selected j) → i=j := by decide +kernel
theorem inactive : ∀ i : Fin 19, dropped (raw (selected i)) := by decide +kernel
theorem clique : ∀ i j : Fin 4, i≠j → ∃ k : Fin 19, raw (selected k) =
    {((i.succ,(1 : Fin 4)),false),((j.succ,(1 : Fin 4)),false)} := by decide +kernel

theorem compulsory {π : List C} (d : IsDerivation (PHP 5 4) π) (h : goal∈π) :
    ∀ k : Fin 19, raw (selected k) ∈ π := by
  intro k
  obtain ⟨no,cert⟩ := test k
  rcases private_source d cert with yes|ok
  · exact yes
  · have positive := (meets_iff _ _).mpr (ok _ h)
    simp [no] at positive

end RowChart
