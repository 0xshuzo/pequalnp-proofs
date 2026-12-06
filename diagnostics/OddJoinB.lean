import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_465_aux.OddJoin

def cyc (i j : Fin 5) : Prop := ((i.val+1)%5=j.val) ∨ ((j.val+1)%5=i.val)
instance (i j : Fin 5) : Decidable (cyc i j) := by unfold cyc;infer_instance

abbrev V := Fin 2 ⊕ Fin 5
def before : V→V→Prop
| .inl _,.inl _=>False
| .inr i,.inr j=>cyc i j
| _,_=>True
def localE : V→V→Prop
| .inl i,.inl j=>i≠j
| _,_=>False
instance (i j : V) : Decidable (before i j) := by
  cases i <;> cases j <;> unfold before <;> infer_instance
instance (i j : V) : Decidable (localE i j) := by
  cases i <;> cases j <;> unfold localE <;> infer_instance
def after (a b : V) := before a b ∨ localE a b
def Proper (c : ℕ) (E : V→V→Prop) := ∃f : V→Fin c,∀i j,E i j → f i≠f j

def paint : V→Fin 4
| .inl _=>3
| .inr i=>![0,1,0,1,2] i
theorem before_four : Proper 4 before := by
  refine ⟨paint,?_⟩
  rintro (a|a) (b|b) <;> fin_cases a <;> fin_cases b <;> decide

theorem local_two : Proper 2 localE := by
  refine ⟨fun v=>v.elim id (fun _=>0),?_⟩
  rintro (a|a) (b|b) <;> simp [localE]

private theorem only_third (a b c d e : Fin 4) :
    a≠b → c≠a → c≠b → d≠a → d≠b → d≠c → e≠a → e≠b → e≠d → e=c := by
  have exhaust : ∀ a b c d e : Fin 4,
      a≠b → c≠a → c≠b → d≠a → d≠b → d≠c → e≠a → e≠b → e≠d → e=c := by decide
  exact exhaust a b c d e

theorem after_not_four : ¬Proper 4 after := by
  rintro ⟨f,proper⟩
  let a := f (.inl 0)
  let b := f (.inl 1)
  let v (i : Fin 5) := f (.inr i)
  have ab : a≠b := proper _ _ (Or.inr (by decide))
  have ca (i : Fin 5) : v i≠a := proper _ _ (Or.inl trivial)
  have cb (i : Fin 5) : v i≠b := proper _ _ (Or.inl trivial)
  have step (i j : Fin 5) (e : cyc i j) : v i≠v j := proper _ _ (Or.inl e)
  have two : v 2=v 0 := only_third a b (v 0) (v 1) (v 2) ab (ca _) (cb _) (ca _) (cb _)
    (step _ _ (by decide)) (ca _) (cb _) (step _ _ (by decide))
  have three : v 3=v 1 := only_third a b (v 1) (v 2) (v 3) ab (ca _) (cb _) (ca _) (cb _)
    (step _ _ (by decide)) (ca _) (cb _) (step _ _ (by decide))
  have four : v 4=v 2 := only_third a b (v 2) (v 3) (v 4) ab (ca _) (cb _) (ca _) (cb _)
    (step _ _ (by decide)) (ca _) (cb _) (step _ _ (by decide))
  exact (step 4 0 (by decide)) (four.trans two)

theorem outside_no_triangle : ∀i j k : Fin 5,cyc i j → cyc j k → ¬cyc k i := by decide

end PEqualNP.Outside.L_clb_465_aux.OddJoin
