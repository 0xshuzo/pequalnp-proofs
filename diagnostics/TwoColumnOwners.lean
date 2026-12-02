import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_179.TwoColumnOwners
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 2
abbrev Assignment := V → Bool
def mix (a b c : Assignment) : Assignment := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (V)) (a b c : Assignment)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all


theorem closed (C : LinClause V) (x y z : Assignment)
    (hx : ¬LinClauseSat x C) (hy : ¬LinClauseSat y C) (hz : ¬LinClauseSat z C) :
    ¬LinClauseSat (mix x y z) C := by
  simp only [LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q x y z (hx q hq) (hy q hq) (hz q hq)

def pairBoard (f : Fin 2 → Fin 5) : Assignment := fun v => decide (f v.2 = v.1)
def Served (b : Assignment) (r : Fin 5) := ∃ h : Fin 2, b (r,h) = true
def Enough (b : Assignment) := ∃ i j k : Fin 5,
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Served b i ∧ Served b j ∧ Served b k

/-- Two left holes can serve every remaining row once three rows already have right owners. -/
def supplement (i j k : Fin 5) : Assignment := fun v =>
  decide (i ≠ v.1 ∧ j ≠ v.1 ∧ k ≠ v.1 ∧
    ((List.finRange 5).filter (fun r => decide (r < v.1 ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k))).length = v.2.val)

set_option maxHeartbeats 4000000 in
theorem supplement_spec : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    (∀ r : Fin 5, r ≠ i → r ≠ j → r ≠ k → ∃ h : Fin 2, supplement i j k (r,h) = true) ∧
    (∀ a b : Fin 5, ∀ h : Fin 2, supplement i j k (a,h) = true →
      supplement i j k (b,h) = true → a = b) := by decide +kernel

def LeftModels (L R : Assignment) := (∀ r : Fin 5, Served L r ∨ Served R r) ∧
  (∀ a b : Fin 5, ∀ h : Fin 2, L (a,h) = true → L (b,h) = true → a = b)

theorem complete_right {R : Assignment} (h : Enough R) : ∃ L, LeftModels L R := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := h
  obtain ⟨filled,clean⟩ := supplement_spec i j k hij hik hjk
  refine ⟨supplement i j k, ?_, clean⟩
  intro r
  by_cases ri : r = i
  · exact Or.inr (by simpa only [ri] using hi)
  by_cases rj : r = j
  · exact Or.inr (by simpa only [rj] using hj)
  by_cases rk : r = k
  · exact Or.inr (by simpa only [rk] using hk)
  exact Or.inl (filled r ri rj rk)

theorem three_owners (f g k : Fin 2 → Fin 5) (h : Fin 2)
    (fg : f h ≠ g h) (fk : f h ≠ k h) (gk : g h ≠ k h) :
    Enough (mix (pairBoard f) (pairBoard g) (pairBoard k)) := by
  refine ⟨f h,g h,k h,fg,fk,gk,⟨h,?_⟩,⟨h,?_⟩,⟨h,?_⟩⟩
  all_goals simp [mix,pairBoard,fg,fk,gk,Ne.symm fg,Ne.symm fk,Ne.symm gk]

theorem blocked_owner (C : LinClause V)
    (produced : ∀ L R, LeftModels L R → LinClauseSat R C)
    (f g k : Fin 2 → Fin 5) (h : Fin 2)
    (hf : ¬LinClauseSat (pairBoard f) C) (hg : ¬LinClauseSat (pairBoard g) C)
    (hk : ¬LinClauseSat (pairBoard k) C) :
    f h = g h ∨ f h = k h ∨ g h = k h := by
  by_contra! diff
  obtain ⟨L,works⟩ := complete_right (three_owners f g k h diff.1 diff.2.1 diff.2.2)
  exact closed C _ _ _ hf hg hk (produced _ _ works)

end PEqualNP.Outside.L_pcx_179.TwoColumnOwners
