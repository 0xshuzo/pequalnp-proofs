import PEqualNP.Defs

namespace SeedSix
abbrev V := Fin 31
abbrev K := Fin 17
abbrev T := Fin 3
abbrev P := Fin 5
def rows : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def bank : List Nat := [1619034128, 281608487, 541068162, 205914684, 286791024, 134861416, 269559504, 304532228, 719340640, 2032474113, 76832834, 1077018888, 50364559, 688808961, 101328896, 86064262, 72618629]
def blank (i j : V) : Prop := (rows.getD i.val 0).testBit j.val = false
instance (i j : V) : Decidable (blank i j) := by unfold blank; infer_instance
def old (s : K) (i : V) : Prop := (bank.getD s.val 0).testBit i.val = true
instance (s : K) (i : V) : Decidable (old s i) := by unfold old; infer_instance
def row (p : P) : V := ![2,14,17,18,19] p
def site (t : T) : K := ![8,9,11] t
def anchor (t : T) : P := ![1,3,2] t
def other (t : T) : V := ![25,9,25] t
def compatible (s : K) (j : V) : Prop := ∀ p : P, old s (row p) → blank (row p) j
instance (s : K) (j : V) : Decidable (compatible s j) := by unfold compatible; infer_instance
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
theorem only : ∀ t : T, ∀ s : K, old s (row (anchor t)) → compatible s (other t) → s = site t := by decide +kernel
theorem demand : ∀ t : T, blank (row (anchor t)) (other t) ∧ ¬blank 5 (other t) := by decide +kernel
theorem hit : blank 5 8 := by decide +kernel
theorem bits : ∀ s : K, (2816:Nat).testBit s.val = true → ∃ t : T, s = site t := by decide +kernel

theorem no_extension (a b : K → V → Prop)
    (legal : ∀ s i j, a s i → b s j → blank i j)
    (cov : ∀ i j, blank i j → ∃ s, a s i ∧ b s j)
    (rowEq : ∀ s p, a s (row p) ↔ old s (row p))
    (colSub : ∀ s, b s 8 → (2816:Nat).testBit s.val = true) : False := by
  have exclusion (t : T) : ¬ a (site t) 5 := by
    obtain ⟨s,hs,ht⟩ := cov _ _ (demand t).1
    have eq : s = site t := only t s ((rowEq s _).mp hs)
      (fun p hp => legal s _ _ ((rowEq s p).mpr hp) ht)
    intro h
    exact (demand t).2 (legal s 5 (other t) (eq.symm ▸ h) ht)
  obtain ⟨s,ha,hb⟩ := cov 5 8 hit
  obtain ⟨t,he⟩ := bits s (colSub s hb)
  exact exclusion t (he ▸ ha)
end SeedSix
