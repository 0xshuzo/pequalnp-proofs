import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]
def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))
def single (A Z : Finset E) : Prop := ∃e,(e∉A ∧ Z=insert e A) ∨ (e∉Z ∧ A=insert e Z)

inductive Walk (P : Finset E→Prop) :
    Finset E → Finset E → List (Finset E × Finset E) → Prop
  | nil {A} (h : P A) : Walk P A A []
  | cons {A X Z L} (h : P A) (s : single A X) (t : Walk P X Z L) :
      Walk P A Z ((A,X)::L)

theorem join {P : Finset E→Prop} {A X Z : Finset E} {L R}
    (l : Walk P A X L) (r : Walk P X Z R) : Walk P A Z (L++R) := by
  induction l with
  | nil h => exact r
  | cons h s t ih => exact .cons h s (ih r)

theorem endpoints {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    P A ∧ P Z := by
  induction h with
  | nil h => exact ⟨h,h⟩
  | cons h s t ih => exact ⟨h,ih.2⟩

theorem states {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    ∀ q∈L,P q.1 ∧ single q.1 q.2 ∧ P q.2 := by
  induction h with
  | nil _ => simp
  | cons h s t ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · exact ⟨h,s,(endpoints t).1⟩
    · exact ih q u

theorem arm (P : Finset E→Prop) (K J : Finset E)
    (all : ∀ M, K⊆M → M⊆J → P M) (kj : K⊆J) :
    ∀ R : Finset E, R⊆J → (∀e∈R,e∉K) →
      ∃ L L', Walk P K (K∪R) L ∧ Walk P (K∪R) K L' ∧ L.length=R.card ∧ L'.length=R.card := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.union_empty,Finset.card_empty]
    exact ⟨[],[],.nil (all _ Finset.Subset.rfl kj),.nil (all _ Finset.Subset.rfl kj),rfl,rfl⟩
  | @insert e R er ih =>
    intro rj rk
    have rr : R⊆insert e R := Finset.subset_insert _ _
    obtain ⟨L,Q,walk,back,len,qlen⟩ := ih (rr.trans rj) (fun i hi => rk i (rr hi))
    have ek := rk e (Finset.mem_insert_self _ _)
    have fresh : e∉K∪R := by simp [ek,er]
    have eq : K ∪ insert e R = insert e (K∪R) := by ext i; simp <;> tauto
    have cur := (endpoints walk).2
    have nxt := all (K∪insert e R) Finset.subset_union_left (Finset.union_subset kj rj)
    have add : single (K∪R) (K∪insert e R) := ⟨e, Or.inl ⟨fresh,eq⟩⟩
    have rem : single (K∪insert e R) (K∪R) := ⟨e, Or.inr ⟨fresh,eq⟩⟩
    exact ⟨L++[(K∪R,K∪insert e R)],(K∪insert e R,K∪R)::Q,
      join walk (.cons cur add (.nil nxt)),.cons nxt rem back,
      by simp [len,er],by simp [qlen,er]⟩

theorem local_walk {N : E→Finset E} {I F T B A Z : Finset E}
    (a : legal N A) (z : legal N Z)
    (ma : middle I F T B A) (mz : middle I F T B Z) :
    ∃ L, Walk (fun M => legal N M ∧ middle I F T B M) A Z L ∧
      L.length=(xorSet A Z).card := by
  let K := A∩Z
  let P := fun M => legal N M ∧ middle I F T B M
  have mid (M : Finset E) (km : K⊆M) (mu : M⊆A∪Z) : middle I F T B M := by
    have agree (j : E) (p : Prop) (h : j∈A ↔ p) (h' : j∈Z ↔ p) : j∈M ↔ p := by
      constructor
      · intro jm
        exact (Finset.mem_union.mp (mu jm)).elim h.mp h'.mp
      · intro hp
        exact km (Finset.mem_inter.mpr ⟨h.mpr hp,h'.mpr hp⟩)
    exact ⟨fun j jt => agree j _ (ma.1 j jt) (mz.1 j jt),
      fun j jt jb => agree j _ (ma.2 j jt jb) (mz.2 j jt jb)⟩
  have low (J : Finset E) (jleg : legal N J) (ju : J⊆A∪Z) :
      ∀ M,K⊆M → M⊆J → P M := by
    intro M km mj
    exact ⟨fun i hi j hj => jleg i (mj hi) j (mj hj),mid M km (mj.trans ju)⟩
  have ka : K⊆A := Finset.inter_subset_left
  have kz : K⊆Z := Finset.inter_subset_right
  obtain ⟨_,L,_,l,_,ll⟩ := arm P K A (low A a Finset.subset_union_left) ka
    (A\Z) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (kz k))
  obtain ⟨R,_,r,_,rr,_⟩ := arm P K Z (low Z z Finset.subset_union_right) kz
    (Z\A) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (ka k))
  have lhs : K∪(A\Z)=A := by ext e; simp [K] <;> tauto
  have rhs : K∪(Z\A)=Z := by ext e; simp [K] <;> tauto
  rw [lhs] at l
  rw [rhs] at r
  refine ⟨L++R,join l r,?_⟩
  have dis : Disjoint (A\Z) (Z\A) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    exact (Finset.mem_sdiff.mp p).2 (Finset.mem_sdiff.mp q).1
  simp [ll,rr,xorSet,Finset.card_union_of_disjoint dis]
end PEqualNP.Outside.Sweep32577
