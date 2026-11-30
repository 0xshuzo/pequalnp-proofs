import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177_FirstFiber
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
abbrev I := Fin 24
def boards : I → Nat := ![213000,137220,590400,263040,1320,541185,541184,274440,524880,136320,9480,153600,132120,149520,262664,9345,266880,9240,133380,17040,20520,540930,541200,270345]

def cell (x : Nat) (p : Fin 5) (h : Fin 4) : Bool := x.testBit (4*p.val+h.val)
def model (x : Nat) : Bool :=
  ((List.finRange 5).all (fun p => (List.finRange 4).any (fun h => cell x p h))) &&
  ((List.finRange 4).all (fun h => (List.finRange 5).all (fun p =>
    (List.finRange 5).all (fun q => decide (p=q) || decide (h.val=0) ||
      !cell x p h || !cell x q h))))
def joint (i j k : I) : Nat := boards i ^^^ boards j ^^^ boards k
theorem reaches : ∀ i : I, ∀ p q : Fin 5, ∀ h : Fin 4,
    cell (boards i) p h = true → cell (boards i) q h = true → p=q := by decide +kernel
theorem mono (χ : I → Bool) : ∃ i j k : I, model (joint i j k) = true ∧ χ i = χ j ∧ χ i = χ k := by
  classical
  by_contra bad
  have avoid (i j k : I) (ok : model (joint i j k) = true) {v : Bool}
      (x : χ i = v) (y : χ j = v) (z : χ k = v) : False :=
    bad ⟨i,j,k,ok,x.trans y.symm,x.trans z.symm⟩
  have force (i j k : I) (ok : model (joint i j k) = true) {v : Bool}
      (h1 : χ i = v) (h2 : χ j = v) : χ k = !v := by
    cases v <;> cases h3 : χ k <;> first | rfl | exact False.elim (avoid i j k ok h1 h2 h3)
  cases h5 : χ 5 with
  | false =>
    cases h22 : χ 22 with
    | false =>
      have h1 : χ 1 = true := force 5 22 1 (by decide +kernel) h5 h22
      have h6 : χ 6 = true := force 5 22 6 (by decide +kernel) h5 h22
      have h13 : χ 13 = false := force 1 6 13 (by decide +kernel) h1 h6
      have h9 : χ 9 = true := force 5 22 9 (by decide +kernel) h5 h22
      have h11 : χ 11 = true := force 5 13 11 (by decide +kernel) h5 h13
      have h16 : χ 16 = true := force 5 22 16 (by decide +kernel) h5 h22
      have h21 : χ 21 = true := force 5 22 21 (by decide +kernel) h5 h22
      exact avoid 6 16 21 (by decide +kernel) h6 h16 h21
    | true =>
      cases h13 : χ 13 with
      | false =>
        have h1 : χ 1 = true := force 5 13 1 (by decide +kernel) h5 h13
        have h6 : χ 6 = false := force 1 22 6 (by decide +kernel) h1 h22
        have h9 : χ 9 = true := force 5 6 9 (by decide +kernel) h5 h6
        exact avoid 5 6 13 (by decide +kernel) h5 h6 h13
      | true =>
        cases h23 : χ 23 with
        | false =>
          cases h10 : χ 10 with
          | false =>
            have h17 : χ 17 = true := force 5 10 17 (by decide +kernel) h5 h10
            have h9 : χ 9 = true := force 10 23 9 (by decide +kernel) h10 h23
            have h15 : χ 15 = false := force 9 17 15 (by decide +kernel) h9 h17
            have h0 : χ 0 = true := force 10 15 0 (by decide +kernel) h10 h15
            have h19 : χ 19 = false := force 0 9 19 (by decide +kernel) h0 h9
            have h16 : χ 16 = true := force 5 19 16 (by decide +kernel) h5 h19
            have h6 : χ 6 = true := force 15 19 6 (by decide +kernel) h15 h19
            have h1 : χ 1 = false := force 6 13 1 (by decide +kernel) h6 h13
            have h21 : χ 21 = false := force 6 16 21 (by decide +kernel) h6 h16
            have h7 : χ 7 = true := force 10 15 7 (by decide +kernel) h10 h15
            have h4 : χ 4 = false := force 7 17 4 (by decide +kernel) h7 h17
            cases h2 : χ 2 with
            | false =>
              have h8 : χ 8 = true := force 1 2 8 (by decide +kernel) h1 h2
              have h11 : χ 11 = true := force 2 5 11 (by decide +kernel) h2 h5
              have h14 : χ 14 = false := force 11 13 14 (by decide +kernel) h11 h13
              have h3 : χ 3 = true := force 14 23 3 (by decide +kernel) h14 h23
              have h12 : χ 12 = false := force 3 9 12 (by decide +kernel) h3 h9
              have h18 : χ 18 = true := force 1 12 18 (by decide +kernel) h1 h12
              have h20 : χ 20 = false := force 0 18 20 (by decide +kernel) h0 h18
              exact avoid 4 12 20 (by decide +kernel) h4 h12 h20
            | true =>
              cases h12 : χ 12 with
              | false =>
                have h18 : χ 18 = true := force 1 12 18 (by decide +kernel) h1 h12
                have h20 : χ 20 = false := force 0 18 20 (by decide +kernel) h0 h18
                have h3 : χ 3 = true := force 19 20 3 (by decide +kernel) h19 h20
                exact avoid 4 12 20 (by decide +kernel) h4 h12 h20
              | true =>
                have h20 : χ 20 = false := force 0 12 20 (by decide +kernel) h0 h12
                have h3 : χ 3 = false := force 9 12 3 (by decide +kernel) h9 h12
                have h14 : χ 14 = true := force 3 23 14 (by decide +kernel) h3 h23
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
          | true =>
            cases h7 : χ 7 with
            | false =>
              have h2 : χ 2 = true := force 7 23 2 (by decide +kernel) h7 h23
              have h8 : χ 8 = false := force 2 10 8 (by decide +kernel) h2 h10
              have h3 : χ 3 = true := force 7 23 3 (by decide +kernel) h7 h23
              have h11 : χ 11 = true := force 5 8 11 (by decide +kernel) h5 h8
              exact avoid 7 8 23 (by decide +kernel) h7 h8 h23
            | true =>
              have h12 : χ 12 = false := force 7 10 12 (by decide +kernel) h7 h10
              have h15 : χ 15 = false := force 7 10 15 (by decide +kernel) h7 h10
              have h17 : χ 17 = false := force 7 10 17 (by decide +kernel) h7 h10
              have h9 : χ 9 = true := force 15 17 9 (by decide +kernel) h15 h17
              have h16 : χ 16 = true := force 15 17 16 (by decide +kernel) h15 h17
              have h21 : χ 21 = false := force 16 22 21 (by decide +kernel) h16 h22
              cases h2 : χ 2 with
              | false =>
                have h8 : χ 8 = true := force 2 5 8 (by decide +kernel) h2 h5
                have h11 : χ 11 = true := force 2 5 11 (by decide +kernel) h2 h5
                have h14 : χ 14 = false := force 11 13 14 (by decide +kernel) h11 h13
                have h3 : χ 3 = true := force 14 23 3 (by decide +kernel) h14 h23
                have h18 : χ 18 = false := force 11 13 18 (by decide +kernel) h11 h13
                have h1 : χ 1 = true := force 12 18 1 (by decide +kernel) h12 h18
                have h6 : χ 6 = false := force 1 13 6 (by decide +kernel) h1 h13
                have h19 : χ 19 = true := force 6 15 19 (by decide +kernel) h6 h15
                have h0 : χ 0 = false := force 9 19 0 (by decide +kernel) h9 h19
                have h4 : χ 4 = true := force 0 12 4 (by decide +kernel) h0 h12
                have h20 : χ 20 = true := force 0 12 20 (by decide +kernel) h0 h12
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
              | true =>
                have h8 : χ 8 = false := force 2 10 8 (by decide +kernel) h2 h10
                have h11 : χ 11 = true := force 5 8 11 (by decide +kernel) h5 h8
                have h14 : χ 14 = false := force 11 13 14 (by decide +kernel) h11 h13
                have h3 : χ 3 = true := force 14 23 3 (by decide +kernel) h14 h23
                have h18 : χ 18 = false := force 11 13 18 (by decide +kernel) h11 h13
                have h1 : χ 1 = true := force 12 18 1 (by decide +kernel) h12 h18
                have h6 : χ 6 = false := force 1 13 6 (by decide +kernel) h1 h13
                have h19 : χ 19 = true := force 6 15 19 (by decide +kernel) h6 h15
                have h0 : χ 0 = false := force 9 19 0 (by decide +kernel) h9 h19
                have h4 : χ 4 = true := force 0 12 4 (by decide +kernel) h0 h12
                have h20 : χ 20 = true := force 0 12 20 (by decide +kernel) h0 h12
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
        | true =>
          have h0 : χ 0 = false := force 13 23 0 (by decide +kernel) h13 h23
          have h7 : χ 7 = false := force 13 23 7 (by decide +kernel) h13 h23
          cases h10 : χ 10 with
          | false =>
            have h12 : χ 12 = true := force 0 10 12 (by decide +kernel) h0 h10
            have h15 : χ 15 = true := force 0 10 15 (by decide +kernel) h0 h10
            have h17 : χ 17 = true := force 0 10 17 (by decide +kernel) h0 h10
            have h9 : χ 9 = false := force 15 17 9 (by decide +kernel) h15 h17
            have h19 : χ 19 = true := force 0 9 19 (by decide +kernel) h0 h9
            have h6 : χ 6 = true := force 5 9 6 (by decide +kernel) h5 h9
            have h1 : χ 1 = false := force 6 13 1 (by decide +kernel) h6 h13
            exact avoid 6 15 19 (by decide +kernel) h6 h15 h19
          | true =>
            have h9 : χ 9 = false := force 10 23 9 (by decide +kernel) h10 h23
            have h19 : χ 19 = true := force 0 9 19 (by decide +kernel) h0 h9
            have h6 : χ 6 = true := force 5 9 6 (by decide +kernel) h5 h9
            have h1 : χ 1 = false := force 6 13 1 (by decide +kernel) h6 h13
            have h15 : χ 15 = false := force 6 19 15 (by decide +kernel) h6 h19
            have h4 : χ 4 = true := force 7 15 4 (by decide +kernel) h7 h15
            have h21 : χ 21 = false := force 6 22 21 (by decide +kernel) h6 h22
            have h16 : χ 16 = true := force 5 21 16 (by decide +kernel) h5 h21
            have h17 : χ 17 = true := force 9 15 17 (by decide +kernel) h9 h15
            exact avoid 10 17 23 (by decide +kernel) h10 h17 h23
  | true =>
    cases h22 : χ 22 with
    | false =>
      cases h13 : χ 13 with
      | false =>
        cases h23 : χ 23 with
        | false =>
          have h0 : χ 0 = true := force 13 23 0 (by decide +kernel) h13 h23
          have h7 : χ 7 = true := force 13 23 7 (by decide +kernel) h13 h23
          cases h10 : χ 10 with
          | false =>
            have h9 : χ 9 = true := force 10 23 9 (by decide +kernel) h10 h23
            have h19 : χ 19 = false := force 0 9 19 (by decide +kernel) h0 h9
            have h6 : χ 6 = false := force 5 9 6 (by decide +kernel) h5 h9
            have h1 : χ 1 = true := force 6 13 1 (by decide +kernel) h6 h13
            have h15 : χ 15 = true := force 6 19 15 (by decide +kernel) h6 h19
            have h4 : χ 4 = false := force 7 15 4 (by decide +kernel) h7 h15
            have h21 : χ 21 = true := force 6 22 21 (by decide +kernel) h6 h22
            have h16 : χ 16 = false := force 5 21 16 (by decide +kernel) h5 h21
            have h17 : χ 17 = false := force 9 15 17 (by decide +kernel) h9 h15
            exact avoid 10 17 23 (by decide +kernel) h10 h17 h23
          | true =>
            have h12 : χ 12 = false := force 0 10 12 (by decide +kernel) h0 h10
            have h15 : χ 15 = false := force 0 10 15 (by decide +kernel) h0 h10
            have h17 : χ 17 = false := force 0 10 17 (by decide +kernel) h0 h10
            have h9 : χ 9 = true := force 15 17 9 (by decide +kernel) h15 h17
            have h19 : χ 19 = false := force 0 9 19 (by decide +kernel) h0 h9
            have h6 : χ 6 = false := force 5 9 6 (by decide +kernel) h5 h9
            have h1 : χ 1 = true := force 6 13 1 (by decide +kernel) h6 h13
            exact avoid 6 15 19 (by decide +kernel) h6 h15 h19
        | true =>
          cases h10 : χ 10 with
          | false =>
            cases h7 : χ 7 with
            | false =>
              have h12 : χ 12 = true := force 7 10 12 (by decide +kernel) h7 h10
              have h15 : χ 15 = true := force 7 10 15 (by decide +kernel) h7 h10
              have h17 : χ 17 = true := force 7 10 17 (by decide +kernel) h7 h10
              have h9 : χ 9 = false := force 15 17 9 (by decide +kernel) h15 h17
              have h16 : χ 16 = false := force 15 17 16 (by decide +kernel) h15 h17
              have h21 : χ 21 = true := force 16 22 21 (by decide +kernel) h16 h22
              cases h2 : χ 2 with
              | false =>
                have h8 : χ 8 = true := force 2 10 8 (by decide +kernel) h2 h10
                have h11 : χ 11 = false := force 5 8 11 (by decide +kernel) h5 h8
                have h14 : χ 14 = true := force 11 13 14 (by decide +kernel) h11 h13
                have h3 : χ 3 = false := force 14 23 3 (by decide +kernel) h14 h23
                have h18 : χ 18 = true := force 11 13 18 (by decide +kernel) h11 h13
                have h1 : χ 1 = false := force 12 18 1 (by decide +kernel) h12 h18
                have h6 : χ 6 = true := force 1 13 6 (by decide +kernel) h1 h13
                have h19 : χ 19 = false := force 6 15 19 (by decide +kernel) h6 h15
                have h0 : χ 0 = true := force 9 19 0 (by decide +kernel) h9 h19
                have h4 : χ 4 = false := force 0 12 4 (by decide +kernel) h0 h12
                have h20 : χ 20 = false := force 0 12 20 (by decide +kernel) h0 h12
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
              | true =>
                have h8 : χ 8 = false := force 2 5 8 (by decide +kernel) h2 h5
                have h11 : χ 11 = false := force 2 5 11 (by decide +kernel) h2 h5
                have h14 : χ 14 = true := force 11 13 14 (by decide +kernel) h11 h13
                have h3 : χ 3 = false := force 14 23 3 (by decide +kernel) h14 h23
                have h18 : χ 18 = true := force 11 13 18 (by decide +kernel) h11 h13
                have h1 : χ 1 = false := force 12 18 1 (by decide +kernel) h12 h18
                have h6 : χ 6 = true := force 1 13 6 (by decide +kernel) h1 h13
                have h19 : χ 19 = false := force 6 15 19 (by decide +kernel) h6 h15
                have h0 : χ 0 = true := force 9 19 0 (by decide +kernel) h9 h19
                have h4 : χ 4 = false := force 0 12 4 (by decide +kernel) h0 h12
                have h20 : χ 20 = false := force 0 12 20 (by decide +kernel) h0 h12
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
            | true =>
              have h2 : χ 2 = false := force 7 23 2 (by decide +kernel) h7 h23
              have h8 : χ 8 = true := force 2 10 8 (by decide +kernel) h2 h10
              have h3 : χ 3 = false := force 7 23 3 (by decide +kernel) h7 h23
              have h11 : χ 11 = false := force 5 8 11 (by decide +kernel) h5 h8
              exact avoid 7 8 23 (by decide +kernel) h7 h8 h23
          | true =>
            have h17 : χ 17 = false := force 5 10 17 (by decide +kernel) h5 h10
            have h9 : χ 9 = false := force 10 23 9 (by decide +kernel) h10 h23
            have h15 : χ 15 = true := force 9 17 15 (by decide +kernel) h9 h17
            have h0 : χ 0 = false := force 10 15 0 (by decide +kernel) h10 h15
            have h19 : χ 19 = true := force 0 9 19 (by decide +kernel) h0 h9
            have h16 : χ 16 = false := force 5 19 16 (by decide +kernel) h5 h19
            have h6 : χ 6 = false := force 15 19 6 (by decide +kernel) h15 h19
            have h1 : χ 1 = true := force 6 13 1 (by decide +kernel) h6 h13
            have h21 : χ 21 = true := force 6 16 21 (by decide +kernel) h6 h16
            have h7 : χ 7 = false := force 10 15 7 (by decide +kernel) h10 h15
            have h4 : χ 4 = true := force 7 17 4 (by decide +kernel) h7 h17
            cases h2 : χ 2 with
            | false =>
              cases h12 : χ 12 with
              | false =>
                have h20 : χ 20 = true := force 0 12 20 (by decide +kernel) h0 h12
                have h3 : χ 3 = true := force 9 12 3 (by decide +kernel) h9 h12
                have h14 : χ 14 = false := force 3 23 14 (by decide +kernel) h3 h23
                exact avoid 3 19 20 (by decide +kernel) h3 h19 h20
              | true =>
                have h18 : χ 18 = false := force 1 12 18 (by decide +kernel) h1 h12
                have h20 : χ 20 = true := force 0 18 20 (by decide +kernel) h0 h18
                have h3 : χ 3 = false := force 19 20 3 (by decide +kernel) h19 h20
                exact avoid 4 12 20 (by decide +kernel) h4 h12 h20
            | true =>
              have h8 : χ 8 = false := force 1 2 8 (by decide +kernel) h1 h2
              have h11 : χ 11 = false := force 2 5 11 (by decide +kernel) h2 h5
              have h14 : χ 14 = true := force 11 13 14 (by decide +kernel) h11 h13
              have h3 : χ 3 = false := force 14 23 3 (by decide +kernel) h14 h23
              have h12 : χ 12 = true := force 3 9 12 (by decide +kernel) h3 h9
              have h18 : χ 18 = false := force 1 12 18 (by decide +kernel) h1 h12
              have h20 : χ 20 = true := force 0 18 20 (by decide +kernel) h0 h18
              exact avoid 4 12 20 (by decide +kernel) h4 h12 h20
      | true =>
        have h1 : χ 1 = false := force 5 13 1 (by decide +kernel) h5 h13
        have h6 : χ 6 = true := force 1 22 6 (by decide +kernel) h1 h22
        have h9 : χ 9 = false := force 5 6 9 (by decide +kernel) h5 h6
        exact avoid 5 6 13 (by decide +kernel) h5 h6 h13
    | true =>
      have h1 : χ 1 = false := force 5 22 1 (by decide +kernel) h5 h22
      have h6 : χ 6 = false := force 5 22 6 (by decide +kernel) h5 h22
      have h13 : χ 13 = true := force 1 6 13 (by decide +kernel) h1 h6
      have h9 : χ 9 = false := force 5 22 9 (by decide +kernel) h5 h22
      have h11 : χ 11 = false := force 5 13 11 (by decide +kernel) h5 h13
      have h16 : χ 16 = false := force 5 22 16 (by decide +kernel) h5 h22
      have h21 : χ 21 = false := force 5 22 21 (by decide +kernel) h5 h22
      exact avoid 6 16 21 (by decide +kernel) h6 h16 h21
end PEqualNP.Outside.L_pcx_177_FirstFiber
