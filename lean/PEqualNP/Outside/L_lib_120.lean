import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_120 :
    ∀ (t : ℕ → ℕ) (L : Language Bool), L ∈ PEqualNP.Library.DTIME t → Lᶜ ∈ PEqualNP.Library.DTIME t := by
  intro t L h
  rcases h with ⟨f, hf, c, hc⟩
  refine ⟨fun x => !f x, ?_, ?_⟩
  · intro x
    change (¬ x ∈ L) ↔ (!f x) = true
    exact (not_congr (hf x)).trans (by cases f x <;> decide)
  · let flip : Bool ≃ Bool :=
      ⟨Bool.not, Bool.not, by intro b; cases b <;> rfl, by intro b; cases b <;> rfl⟩
    refine ⟨{
      tm := c.tm
      inputAlphabet := c.inputAlphabet
      outputAlphabet := c.outputAlphabet.trans flip
      time := c.time
      outputsFun := ?_
    }, hc⟩
    intro x
    change Turing.TM2OutputsInTime c.tm (x.map c.inputAlphabet.invFun)
      (some [c.outputAlphabet.invFun (!(!f x))]) (c.time x.length)
    rw [Bool.not_not]
    exact c.outputsFun x
