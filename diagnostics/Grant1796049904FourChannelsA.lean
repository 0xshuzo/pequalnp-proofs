import PEqualNP.Defs
namespace Grant1796049904.FourChannels

def label (rare : Fin 4) (which : Bool) (r : Fin 4) : Bool × Bool :=
  (decide (r=rare), r.val.testBit (if which then 0 else 1))

theorem one_raw_loses : ∀ (rare : Fin 4) (which : Bool), ∃ a b : Fin 4,
    a ≠ b ∧ label rare which a = label rare which b := by
  decide +kernel

def join (i j : Fin 4) (ex ey ez : Bool) (r : Fin 16) : Bool :=
  let x := decide (r.val % 4 = i.val)
  let y := decide (r.val / 4 = j.val)
  (((x != ex) && (y != ey)) != ez)

def count (p : Fin 16 → Bool) := ((List.finRange 16).filter p).length

set_option maxHeartbeats 800000 in
theorem third_count : ∀ (i j : Fin 4) (ex ey ez : Bool),
    count (join i j ex ey ez) ≠ 8 := by
  decide +kernel

def fiber (p : Fin 16 → Bool) := Finset.univ.filter (fun r => p r = true)
theorem transport (e : Fin 16 ≃ Fin 16) (p : Fin 16 → Bool) :
    (fiber (fun r => p (e r))).card = (fiber p).card := by
  classical
  apply Finset.card_bij (fun r _ => e r)
  · intro a ha
    simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  · intro a ha b hb h
    exact e.injective h
  · intro b hb
    refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
    simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,e.apply_symm_apply] using hb

theorem balanced_channel (e : Fin 16 ≃ Fin 16) (i : Fin 4) :
    (fiber (fun r => (e r).val.testBit i.val)).card = 8 := by
  calc
    _ = (fiber (fun t : Fin 16 => t.val.testBit i.val)).card :=
      transport e (fun t => t.val.testBit i.val)
    _ = 8 := by fin_cases i <;> decide +kernel

end Grant1796049904.FourChannels
