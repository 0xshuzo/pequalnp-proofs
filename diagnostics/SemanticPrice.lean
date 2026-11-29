import PEqualNP.Outside.L_meta_971
namespace PEqualNP.Outside.SemanticPrice
open PEqualNP.Outside.L_meta_971_aux

def operation {m : Nat} (andGate : Bool) (a b : BitVec m) : BitVec m :=
  if andGate then a &&& b else a ||| b

theorem physical {n m s k : Nat} (D : Dag) (hs : Strict n D)
    (label : Nat → Fin s) (value : Fin s → BitVec m) (owner : Fin k → Fin s)
    (injective : Function.Injective owner) (self charge : Fin s → BitVec k)
    (address : ∀ v (t : Fin k), (self v).getLsbD t.val = true → v = owner t)
    (inputs : ∀ i, i < n → charge (label i) = 0)
    (law : ∀ typ a b r, value r = operation typ (value a) (value b) →
      charge r &&& (self r ||| charge a ||| charge b) = charge r)
    (X : Fin m → Fin n → Bool)
    (represented : ∀ w, w < n+D.length → ∀ t : Fin m,
        (value (label w)).getLsbD t.val = val D (X t) w)
    (root : Nat) (limit : root < n + D.length)
    (allTokens : ∀ t : Fin k, (charge (label root)).getLsbD t.val = true) :
    k ≤ D.length := by
  classical
  have reach (w : Nat) : w < n+D.length → ∀ t : Fin k,
      (charge (label w)).getLsbD t.val = true →
      ∃ j : Fin D.length, label (n+j.val) = owner t := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw t on
      by_cases small : w<n
      · rw [inputs w small] at on
        simp at on
      · let j := w-n
        have eq : w=n+j := by dsimp [j]; omega
        have hj : j<D.length := by omega
        obtain ⟨ha,hb,_⟩ := hs j hj
        have step : value (label w) = operation (tag D j)
            (value (label (opA D j))) (value (label (opB D j))) := by
          apply BitVec.eq_of_getLsbD_eq
          intro u hu
          rw [represented w hw ⟨u,hu⟩,eq,val_gate hs _ j hj]
          have a := represented (opA D j) (by omega) ⟨u,hu⟩
          have b := represented (opB D j) (by omega) ⟨u,hu⟩
          cases h : tag D j <;>
            simp [operation, gop, h, BitVec.getLsbD_and, BitVec.getLsbD_or] at a b ⊢ <;>
            rw [a,b]
        have e := congrArg (fun x : BitVec k => x.getLsbD t.val) (law _ _ _ _ step)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, on, Bool.true_and,
          Bool.or_eq_true] at e
        rcases e with (own | a) | b
        · exact ⟨⟨j,hj⟩,by simpa only [←eq] using address _ t own⟩
        · exact ih _ (by omega) (by omega) t a
        · exact ih _ (by omega) (by omega) t b
  choose f hf using (fun t => reach root limit t (allTokens t))
  have inj : Function.Injective f := by
    intro t u h
    apply injective
    rw [←hf t,←hf u,h]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.SemanticPrice
