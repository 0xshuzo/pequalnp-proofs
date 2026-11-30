import PEqualNP.Defs
import Mathlib
namespace PEqualNP.Outside.L_meta_8953.Normal
variable {n:Nat} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
theorem internalEdge (nb:¬G.Colorable 2) (T:Finset (Fin n)) (cov:∀a b,G.Adj a b → a∈T∨b∈T) :
    ∃u v,G.Adj u v ∧ u∈T ∧ v∈T := by
  classical
  by_contra! no
  apply nb
  let f : Fin n → Fin 2 := fun a=>if a∈T then 0 else 1
  refine ⟨⟨f,?_⟩⟩
  intro a b ab
  change f a ≠ f b
  rcases cov _ _ ab with ha|hb
  · have hb:=no a b ab ha
    simp [f,ha,hb]
  · have ha:=no b a ab.symm hb
    simp [f,ha,hb]

end PEqualNP.Outside.L_meta_8953.Normal
namespace PEqualNP.Outside.L_meta_8953.Excess
open scoped BigOperators
variable {n:Nat} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
def w (i j:Fin n):Nat := if G.Adj i j then 1 else 0
def load (T:Finset (Fin n)):Nat := ∑ i∈T, ∑j∈T,w G i j
lemma symmetry (i j:Fin n) : w G i j=w G j i := by
  simp only [w,G.adj_comm i j]
lemma doubleLoad (T:Finset (Fin n)) : ∃k,load G T=2*k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp [load]⟩
  | @insert a T ha ih =>
    obtain ⟨k,hk⟩:=ih
    refine ⟨k+∑j∈T,w G a j,?_⟩
    have sym : (∑ j∈T,w G j a)=(∑ j∈T,w G a j) := Finset.sum_congr rfl (fun j _=>symmetry G j a)
    have zero : w G a a=0:=by simp [w]
    simp only [load,Finset.sum_insert ha,zero,zero_add,Finset.sum_add_distrib]
    unfold load at hk
    omega
theorem six (A T:Finset (Fin n)) (nb:¬G.Colorable 2)
    (cv:∀a b,G.Adj a b→a∈T∨b∈T) (reg:∀a,G.degree a=if a∈A then 0 else 3):
    6≤load G T := by
  classical
  let R:Finset (Fin n):=Finset.univ\T
  have dis:Disjoint T R := Finset.disjoint_left.mpr (fun _ ht hr => (Finset.mem_sdiff.mp hr).2 ht)
  have un:T∪R=Finset.univ := by ext i; by_cases h:i∈T <;> simp [R,h]
  have total (i:Fin n) : (∑j∈T,w G i j)+(∑j∈R,w G i j)=G.degree i := by
    rw [←Finset.sum_union dis,un]
    simp only [w,←Finset.sum_filter]
    have eq : Finset.univ.filter (fun j => G.Adj i j)=G.neighborFinset i := by ext; simp
    rw [eq]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have mul (S:Finset (Fin n)) : (∑i∈S,G.degree i)=3*(S\A).card := by
    have eq (i:Fin n):G.degree i=if i∉A then 3 else 0 := by
      by_cases h:i∈A <;> simp [reg,h]
    simp only [eq,←Finset.sum_filter]
    simp [Finset.sdiff_eq_filter,Nat.mul_comm]
  have symmetrySum : (∑i∈T,∑j∈R,w G i j)=(∑j∈R,∑i∈T,w G j i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>symmetry G i j
  have out (i:Fin n) (hi:i∈R): (∑j∈R,w G i j)=0 := by
    refine Finset.sum_eq_zero fun j hj=>?_
    have ni:i∉T:=(Finset.mem_sdiff.mp hi).2
    have nj:j∉T:=(Finset.mem_sdiff.mp hj).2
    have no:¬G.Adj i j:=fun h=>(cv i j h).elim ni nj
    simp [w,no]
  have cross : (∑i∈R,∑j∈T,w G i j)=3*(R\A).card := by
    rw [←mul]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [out i hi,add_zero] using total i
  have eq : load G T + 3*(R\A).card=3*(T\A).card := by
    rw [←cross,←symmetrySum,←mul]
    unfold load
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>total i
  obtain ⟨a,b,ab,at',bt⟩:=PEqualNP.Outside.L_meta_8953.Normal.internalEdge G nb T cv
  have in' := Finset.single_le_sum (f:=fun j=>w G a j) (fun _ _=>Nat.zero_le _) bt
  have outer:=Finset.single_le_sum (f:=fun i=>∑j∈T,w G i j) (fun _ _=>Nat.zero_le _) at'
  have one:w G a b=1:=by simp [w,ab]
  change 6≤∑i∈T,∑j∈T,w G i j
  obtain ⟨k,hk⟩:=doubleLoad G T
  unfold load at eq hk
  omega
end PEqualNP.Outside.L_meta_8953.Excess
