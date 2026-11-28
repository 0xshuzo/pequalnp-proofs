import PEqualNP.Defs

namespace PartialPairs
open scoped BigOperators
abbrev V (k : Nat) := Fin k → ZMod 2
def dot {k : Nat} (a b : V k) : ZMod 2 := ∑ j, a j * b j
theorem left_add {k : Nat} (a b c : V k) : dot (a+b) c = dot a c + dot b c := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem right_add {k : Nat} (a b c : V k) : dot a (b+c) = dot a b + dot a c := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem self_add {k : Nat} (a : V k) : a+a=0 := by
  funext i
  change a i + a i = 0
  rw [← two_mul,show (2 : ZMod 2)=0 by decide,zero_mul]
theorem pairs_cover {k : Nat} (M : Finset (V k)) (h : Fintype.card (V k) < 2*M.card)
    (x : V k) : ∃ a ∈ M, ∃ b ∈ M, x=a+b := by
  classical
  by_contra! no
  let D := M.image (fun a => x+a)
  have dis : Disjoint M D := by
    apply Finset.disjoint_left.mpr
    intro b hb hbd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hbd
    apply no a ha (x+a) hb
    calc x = x+(a+a) := by rw [self_add,add_zero]
         _ = a+(x+a) := by abel
  have hc : D.card = M.card := Finset.card_image_of_injective _ (fun a b eq => add_left_cancel eq)
  have ht := Finset.card_le_card (Finset.subset_univ (M ∪ D))
  rw [Finset.card_union_of_disjoint dis,Finset.card_univ,hc] at ht
  omega
theorem separates {k : Nat} (M : Finset (V k)) (h : Fintype.card (V k) < 2*M.card)
    (u v : V k) (eq : ∀ a ∈ M, dot a u = dot a v) : u=v := by
  classical
  funext i
  let e : V k := fun j => if j=i then 1 else 0
  obtain ⟨a,ha,b,hb,hab⟩ := pairs_cover M h e
  have same : dot e u = dot e v := by rw [hab,left_add,left_add,eq a ha,eq b hb]
  simpa [dot,e,ite_mul] using same

theorem extends {k : Nat} (M : Finset (V k)) (P : V k → V k)
    (large : Fintype.card (V k) < 2*M.card)
    (sym : ∀ a ∈ M, ∀ b ∈ M, dot a (P b) = dot b (P a)) :
    ∃ Q : V k → V k, (∀ a ∈ M, Q a = P a) ∧
      (∀ x y, Q (x+y) = Q x+Q y) ∧ (∀ x y, dot x (Q y) = dot y (Q x)) := by
  classical
  choose a ha b hb hab using pairs_cover M large
  let Q : V k → V k := fun x => P (a x) + P (b x)
  have rule (t : V k) (ht : t∈M) (x : V k) : dot t (Q x) = dot x (P t) := by
    change dot t (P (a x) + P (b x)) = _
    rw [right_add,sym t ht (a x) (ha x),sym t ht (b x) (hb x),← left_add,← hab x]
  refine ⟨Q,?_,?_,?_⟩
  · intro t ht
    apply separates M large
    intro r hr
    rw [rule r hr t,sym t ht r hr]
  · intro x y
    apply separates M large
    intro r hr
    rw [rule r hr (x+y),left_add,right_add,rule r hr x,rule r hr y]
  · intro x y
    calc dot x (Q y) = dot (a x+b x) (Q y) := congrArg (fun t => dot t (Q y)) (hab x)
         _ = dot (a x) (Q y) + dot (b x) (Q y) := left_add _ _ _
         _ = dot y (P (a x)) + dot y (P (b x)) := by rw [rule _ (ha x),rule _ (hb x)]
         _ = dot y (Q x) := (right_add _ _ _).symm
end PartialPairs
