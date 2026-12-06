theorem PEqualNP.Outside.L_lib_26685 : (let N : List (List Nat) := [[1, 4], [2, 4, 5], [0, 3, 5, 6], [0, 6], [5, 7], [6, 7], [0, 1, 2, 4, 7], [1, 2]]
¬ (∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : Nat, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hpq⟩
  have hD : ∀ x : Nat, (∃ i, p i = x) → (∃ j, q j = x) → False :=
    fun x ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm)
  have sP : ∀ {x : Nat} {R : Prop}, (∃ i, p i = x) →
      (∀ y, y ∈ ([[1, 4], [2, 4, 5], [0, 3, 5, 6], [0, 6], [5, 7], [6, 7], [0, 1, 2, 4, 7], [1, 2]] : List (List Nat)).getD x [] → (∃ i, p i = y) → R) → R :=
    fun ⟨i, hi⟩ k => k (p (i + 1)) (hi ▸ (hstep i).1) ⟨i + 1, rfl⟩
  have sQ : ∀ {x : Nat} {R : Prop}, (∃ j, q j = x) →
      (∀ y, y ∈ ([[1, 4], [2, 4, 5], [0, 3, 5, 6], [0, 6], [5, 7], [6, 7], [0, 1, 2, 4, 7], [1, 2]] : List (List Nat)).getD x [] → (∃ j, q j = y) → R) → R :=
    fun ⟨j, hj⟩ k => k (q (j + 1)) (hj ▸ (hstep j).2) ⟨j + 1, rfl⟩
  have m0 : ∀ {y : Nat}, y ∈ ([] : List Nat) → False := fun h => nomatch h
  have mSP : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → (∃ i, p i = y) → ((∃ i, p i = a) → R) → (y ∈ l → (∃ i, p i = y) → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have mSQ : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → (∃ j, q j = y) → ((∃ j, q j = a) → R) → (y ∈ l → (∃ j, q j = y) → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have P0 : ∃ i, p i = 0 := ⟨0, hp0⟩
  have Q7 : ∃ j, q j = 7 := ⟨0, hq0⟩
  exact (sP P0 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P1=>sQ Q7 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun Q2=>sP P1 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 2 hz Q2) (fun hy hz=>mSP hy hz (fun P4=>sP P4 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P5=>sP P5 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P6=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))))) hy hz)) (fun hy hz=>mSP hy hz (fun hz=>hD 7 hz Q7) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun hz=>hD 7 hz Q7) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun P5=>sP P5 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P6=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))))) hy hz)) (fun hy hz=>mSP hy hz (fun hz=>hD 7 hz Q7) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h)))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun P4=>sP P4 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P5=>sP P5 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P6=>sQ Q7 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q1=>sQ Q1 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q2=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 4 P4 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun h _=>m0 h)))) hy hz)) (fun hy hz=>mSQ hy hz (fun Q2=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun hz=>hD 7 hz Q7) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun hz=>hD 7 hz Q7) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz))
