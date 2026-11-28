import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.PrunedComponent
inductive Tree (V A : Type) where
  | leaf (a : A)
  | test (v : V) (zero one : Tree V A)
namespace Tree
variable {V A : Type}
def eval (t : Tree V A) (x : V → Bool) : A :=
  match t with
  | .leaf a => a
  | .test p l r => if x p then r.eval x else l.eval x

def leaves (t : Tree V A) : List A :=
  match t with
  | .leaf a => [a]
  | .test _ l r => l.leaves ++ r.leaves

def join (v : V) (l r : Option (Tree V A)) : Option (Tree V A) :=
  match l,r with
  | none,t => t
  | t,none => t
  | some t,some u => some (.test v t u)

def prune (t : Tree V (Option A)) : Option (Tree V A) :=
  match t with
  | .leaf a => a.map Tree.leaf
  | .test p l r => join p (prune l) (prune r)

theorem eval_pruned (t : Tree V (Option A)) (x : V → Bool) (a : A) (h : t.eval x = some a) :
    ∃ u, t.prune = some u ∧ u.eval x=a := by
  induction t with
  | leaf z =>
    change z=some a at h
    subst z
    exact ⟨.leaf a,rfl,rfl⟩
  | test v l r il ir =>
    cases hv : x v with
    | false =>
      obtain ⟨z,hz,val⟩ := il (by simpa [eval,hv] using h)
      cases hR : r.prune with
      | none => exact ⟨z,by simp [prune,join,hz,hR],val⟩
      | some w => exact ⟨.test v z w,by simp [prune,join,hz,hR],by simp [eval,hv,val]⟩
    | true =>
      obtain ⟨z,hz,val⟩ := ir (by simpa [eval,hv] using h)
      cases hL : l.prune with
      | none => exact ⟨z,by simp [prune,join,hz,hL],val⟩
      | some w => exact ⟨.test v w z,by simp [prune,join,hz,hL],by simp [eval,hv,val]⟩

theorem prune_leaves (t : Tree V (Option A)) :
    (t.prune.map leaves).getD [] = t.leaves.filterMap id := by
  induction t with
  | leaf a => cases a <;> rfl
  | test v l r il ir =>
    cases p : prune l <;> cases q : prune r <;>
      simp_all [prune,join,leaves,List.filterMap_append] <;> first | exact ⟨il,ir⟩ | exact il | exact ir

theorem restricted {t : Tree V (Option A)} {domain : Set (V→Bool)} {fault : A → (V→Bool) → Prop}
    (seed : domain.Nonempty) (correct : ∀ x∈domain, ∃ a,t.eval x=some a ∧ fault a x) :
    ∃ u : Tree V A, u.leaves = t.leaves.filterMap id ∧ ∀ x∈domain,fault (u.eval x) x := by
  obtain ⟨s,hs⟩ := seed
  obtain ⟨a,pa,_⟩ := correct s hs
  obtain ⟨u,pu,_⟩ := eval_pruned t s a pa
  refine ⟨u,by simpa [pu] using prune_leaves t,?_⟩
  intro x hx
  obtain ⟨b,pb,fb⟩ := correct x hx
  obtain ⟨w,pw,eval⟩ := eval_pruned t x b pb
  have eq : w=u := Option.some.inj (pw.symm.trans pu)
  simpa only [← eq,eval] using fb
end Tree
end PEqualNP.Outside.L_pcx_166.PrunedComponent
