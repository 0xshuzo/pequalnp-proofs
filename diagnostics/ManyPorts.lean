import PEqualNP.Outside.L_meta_25875
namespace MorePorts
open Finset PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Semantics
lemma fiber {X Z : Type*} (f : X → Bool) (t : X → Z)
    (h : ∀ a b, t a = t b → f a = f b) : ∃ q : Z → Bool, ∀ a, f a = q (t a) := by
  classical
  let q : Z → Bool := fun z => if hz : ∃ x, t x = z then f (Classical.choose hz) else false
  refine ⟨q, fun a => ?_⟩
  have yes : ∃ x, t x = t a := ⟨a,rfl⟩
  simp only [q,dif_pos yes]
  exact h _ _ (Classical.choose_spec yes).symm

lemma familyPorts {X Z : Type*}
    (N : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit) (R S E : Finset ℕ)
    (hR : R ⊆ Finset.range C.gates.length) (hS : S ⊆ Finset.range N)
    (hback : ∀ j (hj : j < C.gates.length), j ∈ R →
      C.gates[j].left < N + j ∧ C.gates[j].right < N + j)
    (hclosed : ∀ j (hj : j < C.gates.length), j ∈ R → ∀ i,
      i = C.gates[j].left ∨ i = C.gates[j].right →
        i ∈ S ∨ (∃ k ∈ R, i = N + k) ∨ i ∈ E)
    (root : ℕ) (hroot : root ∈ S ∨ ∃ j ∈ R, root = N + j)
    (keep : X → Prop) (input : X → List Bool) (t : X → Z)
    (hlen : ∀ a, keep a → (input a).length = N)
    (hraw : ∀ a, keep a → ∀ b, keep b → ∀ i ∈ S,
      (input a).getD i false = (input b).getD i false)
    (hboundary : ∀ a, keep a → ∀ b, keep b → t a = t b → ∀ i ∈ E,
      PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a) i = PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input b) i) :
    ∃ q : Z → Bool, ∀ a, keep a →
      PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a) root = q (t a) := by
  obtain ⟨q, hq⟩ := fiber
    (fun a : {a : X // keep a} => PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a.val) root)
    (fun a => t a.val) (by
      intro a b hab
      exact binary_region_congr N C R S E hR hS hback hclosed
        (input a.val) (input b.val) (hlen a.val a.property) (hlen b.val b.property)
        (hraw a.val a.property b.val b.property)
        (hboundary a.val a.property b.val b.property hab) root hroot)
  exact ⟨q, fun a ha => hq ⟨a, ha⟩⟩

lemma tensorPorts {A X : Type*}
    (N : ℕ) (C : PEqualNP.MetaComplexity.BinaryCircuit) (R S E : Finset ℕ)
    (cap : ℕ) (K : A → Prop) (P : X → Prop) (input : A → X → List Bool)
    (a₀ : A) (ha₀ : K a₀)
    (hR : R ⊆ Finset.range C.gates.length) (hS : S ⊆ Finset.range N)
    (hback : ∀ j (hj : j < C.gates.length), j ∈ R →
      C.gates[j].left < N + j ∧ C.gates[j].right < N + j)
    (innerClosed : ∀ j (hj : j < C.gates.length), j ∈ R → ∀ i,
      i = C.gates[j].left ∨ i = C.gates[j].right →
        i ∈ S ∨ (∃ k ∈ R, i = N + k) ∨ i ∈ E)
    (hcap : cap ∈ S ∨ ∃ j ∈ R, cap = N + j)
    (outerClosed : ∀ j (hj : j < C.gates.length), j ∉ R →
      ∀ w, w = C.gates[j].left ∨ w = C.gates[j].right →
        w = cap ∨ (w ∉ S ∧ ¬ PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.inside N R w))
    (visible : C.output = cap ∨
      (C.output ∉ S ∧ ¬ PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.inside N R C.output))
    (Port : Type*) (wire : Port → Nat) (covers : ∀ e∈E, ∃ p, wire p=e)
    (hlen : ∀ a, K a → ∀ x, P x → (input a x).length = N)
    (rawInside : ∀ a, K a → ∀ x, P x → ∀ y, P y → ∀ i ∈ S,
      (input a x).getD i false = (input a y).getD i false)
    (rawOutside : ∀ x, P x → ∀ a, K a → ∀ b, K b → ∀ i < N, i ∉ S →
      (input a x).getD i false = (input b x).getD i false)
    (boundaryCommon : ∀ a, K a → ∀ x, P x → ∀ e ∈ E,
      PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a x) e =
        PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a₀ x) e) :
    ∃ t : X → (Port → Bool), ∃ q : A → (Port → Bool) → Bool, ∃ U : X → Bool → Bool,
      ∀ a, K a → ∀ x, P x → C.eval (input a x) = U x (q a (t x)) := by
  classical
  let t : X → (Port → Bool) := fun x p => PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a₀ x) (wire p)
  have inner : ∀ a, ∃ q : (Port → Bool) → Bool, ∀ x, K a → P x →
      PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a x) cap = q (t x) := by
    intro a
    by_cases ha : K a
    · obtain ⟨q, hq⟩ := familyPorts N C R S E hR hS hback
        innerClosed cap hcap P (input a) t (hlen a ha) (rawInside a ha) (by
          intro x hx y hy hxy e he
          obtain ⟨p,rfl⟩ := covers e he
          rw [boundaryCommon a ha x hx _ he, boundaryCommon a ha y hy _ he]
          exact congrFun hxy p)
      exact ⟨q, fun x _ hx => hq x hx⟩
    · exact ⟨fun _ => false, fun x hk _ => False.elim (ha hk)⟩
  choose q hq using inner
  have outer : ∀ x, ∃ U : Bool → Bool, ∀ a, K a → P x →
      C.eval (input a x) = U (PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.value C (input a x) cap) := by
    intro x
    by_cases hx : P x
    · obtain ⟨U, hU⟩ := PEqualNP.Outside.L_meta_25875.CircuitAnalysis.Outer.family_factor N C S R cap outerClosed visible
        K (fun a => input a x) (fun a ha => hlen a ha x hx) (rawOutside x hx)
      exact ⟨U, fun a ha _ => hU a ha⟩
    · exact ⟨fun _ => false, fun a _ hp => False.elim (hx hp)⟩
  choose U hU using outer
  refine ⟨t, q, U, ?_⟩
  intro a ha x hx
  rw [hU x a ha hx, hq a x ha hx]

end MorePorts
