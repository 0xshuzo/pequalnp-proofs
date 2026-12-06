theorem PEqualNP.Outside.L_lib_26633 : (let N : List (List Nat) := [[2, 5], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 4, 5, 6]]
¬ (∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : Nat, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hpq⟩
  have hD : ∀ x : Nat, (∃ i, p i = x) → (∃ j, q j = x) → False :=
    fun x ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm)
  have sP : ∀ {x : Nat} {R : Prop}, (∃ i, p i = x) →
      (∀ y, y ∈ ([[2, 5], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 4, 5, 6]] : List (List Nat)).getD x [] → (∃ i, p i = y) → R) → R :=
    fun ⟨i, hi⟩ k => k (p (i + 1)) (hi ▸ (hstep i).1) ⟨i + 1, rfl⟩
  have sQ : ∀ {x : Nat} {R : Prop}, (∃ j, q j = x) →
      (∀ y, y ∈ ([[2, 5], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 2, 4, 5, 6]] : List (List Nat)).getD x [] → (∃ j, q j = y) → R) → R :=
    fun ⟨j, hj⟩ k => k (q (j + 1)) (hj ▸ (hstep j).2) ⟨j + 1, rfl⟩
  have m0 : ∀ {y : Nat}, y ∈ ([] : List Nat) → False := fun h => nomatch h
  have mSP : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → (∃ i, p i = y) → ((∃ i, p i = a) → R) → (y ∈ l → (∃ i, p i = y) → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have mSQ : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → (∃ j, q j = y) → ((∃ j, q j = a) → R) → (y ∈ l → (∃ j, q j = y) → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have P1 : ∃ i, p i = 1 := ⟨0, hp0⟩
  have Q4 : ∃ j, q j = 4 := ⟨0, hq0⟩
  exact (sP P1 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P0=>sP P0 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun P2=>sQ Q4 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 2 P2 hz) (fun hy hz=>mSQ hy hz (fun Q3=>sP P2 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 3 hz Q3) (fun hy hz=>mSP hy hz (fun P6=>sP P6 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 4 hz Q4) (fun hy hz=>mSP hy hz (fun P7=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h)))) hy hz)) (fun hy hz=>mSP hy hz (fun P5=>sP P5 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 4 hz Q4) (fun hy hz=>mSP hy hz (fun P6=>sP P6 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 4 hz Q4) (fun hy hz=>mSP hy hz (fun P7=>sQ Q4 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 0 P0 hz) (fun hy hz=>mSQ hy hz (fun Q2=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h)))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSP hy hz (fun P5=>sP P5 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 4 hz Q4) (fun hy hz=>mSP hy hz (fun P6=>sP P6 (fun _ hy hz=>(fun hy hz=>mSP hy hz (fun hz=>hD 4 hz Q4) (fun hy hz=>mSP hy hz (fun P7=>sQ Q4 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q0=>sQ Q0 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q2=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 5 P5 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun Q2=>sQ Q2 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun hz=>hD 6 P6 hz) (fun h _=>m0 h))) hy hz)) (fun hy hz=>mSQ hy hz (fun Q3=>sQ Q3 (fun _ hy hz=>(fun hy hz=>mSQ hy hz (fun hz=>hD 1 P1 hz) (fun hy hz=>mSQ hy hz (fun hz=>hD 7 P7 hz) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h)))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz)) (fun h _=>m0 h))) hy hz))
