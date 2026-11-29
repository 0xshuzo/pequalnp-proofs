import PEqualNP.MetaComplexity.Helpers.ReadersExport

namespace BypassPeel
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.Readers
abbrev Cube (n : Nat) := Fin n → Bool
def extend {n : Nat} (x : Cube n) (b : Nat → Bool) : (t : Nat) → Cube (n+t)
  | 0 => x
  | t+1 => Fin.snoc (extend x b t) (b t)

theorem extEq {n : Nat} (x : Cube n) (b c : Nat → Bool) (t : Nat)
    (h : ∀ j, j < t → b j = c j) : extend x b t = extend x c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [extend,ih (fun j hj => h j (by omega)),h t (by omega)]

def off (_ : Nat) := false
def on (j k : Nat) := decide (k=j)

theorem snocUpdate {n : Nat} (x : Cube n) (a b : Bool) :
    Function.update (Fin.snoc x a) (Fin.last n) b = Fin.snoc x b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Function.update_of_ne,Fin.castSucc_ne_last]

theorem lastPay {n : Nat} (f : Cube (n+1) → Bool) (s : Nat)
    (edge : ∃ x, f (Fin.snoc x true) ≠ f (Fin.snoc x false))
    (both : ∀ b : Bool, ∃ x y, f (Fin.snoc x b) ≠ f (Fin.snoc y b))
    (hs : HasCircuitSize (n+1) f s) :
    ∃ j, j+1 ≤ s ∧ HasCircuitSize n (fun x => f (Fin.snoc x false)) j := by
  obtain ⟨x,hx⟩ := edge
  have hd : Dep f (Fin.last n) := by
    refine ⟨Fin.snoc x false,?_⟩
    simpa only [Fin.snoc_last,Bool.not_false,snocUpdate] using hx
  have nc (b : Bool) : ∃ x y : Cube (n+1),
      f (Function.update x (Fin.last n) b) ≠ f (Function.update y (Fin.last n) b) := by
    obtain ⟨v,w,h⟩ := both b
    refine ⟨Fin.snoc v b,Fin.snoc w b,?_⟩
    simpa only [snocUpdate] using h
  obtain ⟨gs,o,L,hsize⟩ := exists_least _ f s (dep_nc hd) hs
  obtain ⟨q,hq⟩ := L.dep_read _ hd nc
  have pos := reads_len hq
  cases s with
  | zero => omega
  | succ j => exact ⟨j,by omega,gate_elim n f false j hd (both false) hs⟩

theorem peel {n : Nat} (t : Nat) (f : Cube (n+t) → Bool) (s : Nat)
    (hs : HasCircuitSize (n+t) f s)
    (base : ∃ x y, f (extend x off t) ≠ f (extend y off t))
    (w : ∀ i, i < t → (∃ x, f (extend x (on i) t) ≠ f (extend x off t)) ∧
      (∃ x y, f (extend x (on i) t) ≠ f (extend y (on i) t))) :
    ∃ j, j+t ≤ s ∧ HasCircuitSize n (fun x => f (extend x off t)) j := by
  induction t generalizing f s with
  | zero => exact ⟨s,by omega,hs⟩
  | succ t ih =>
    have top (x : Cube n) : extend x (on t) (t+1) = Fin.snoc (extend x off t) true := by
      have hh : extend x (on t) t = extend x off t := extEq _ _ _ _ (by
        intro k hk; simp [on,off,show k ≠ t by omega])
      simp [extend,hh,on]
    have lower (x : Cube n) (i : Nat) (hi : i < t) :
        extend x (on i) (t+1) = Fin.snoc (extend x (on i) t) false := by
      simp [extend,on,show t ≠ i by omega]
    obtain ⟨⟨x,edge⟩,⟨y,z,diff⟩⟩ := w t (by omega)
    rw [top] at edge
    rw [top,top] at diff
    obtain ⟨a,b,hb⟩ := base
    obtain ⟨s',hs',hc⟩ := lastPay f s ⟨extend x off t,edge⟩ (by
      intro v; cases v with
      | false => exact ⟨extend a off t,extend b off t,hb⟩
      | true => exact ⟨extend y off t,extend z off t,diff⟩) hs
    obtain ⟨j,hj,hc'⟩ := ih (fun x => f (Fin.snoc x false)) s' hc ⟨a,b,hb⟩ (by
      intro i hi
      obtain ⟨⟨u,hu⟩,⟨v,v',hv⟩⟩ := w i (by omega)
      rw [lower u i hi] at hu
      rw [lower v i hi,lower v' i hi] at hv
      exact ⟨⟨u,hu⟩,⟨v,v',hv⟩⟩)
    exact ⟨j,by omega,hc'⟩
end BypassPeel
