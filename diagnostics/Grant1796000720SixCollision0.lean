import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177_FourRows
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
abbrev I := Fin 16
def boards : I → Nat := ![263040,541185,541184,274440,136320,9480,132120,9345,266880,9240,540930,541200,270345,147464,147600,1170]

def cell (x : Nat) (p : Fin 5) (h : Fin 4) : Bool := x.testBit (4*p.val+h.val)
def model (x : Nat) : Bool :=
  ((List.finRange 5).all (fun p => (List.finRange 4).any (fun h => cell x p h))) &&
  ((List.finRange 4).all (fun h => (List.finRange 5).all (fun p =>
    (List.finRange 5).all (fun q => decide (p=q) || decide (h.val=0 ∧ p.val<4 ∧ q.val<4) ||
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
    cases h3 : χ 3 with
    | false =>
      have h6 : χ 6 = true := force 3 5 6 (by decide +kernel) h3 h5
      have h7 : χ 7 = true := force 3 5 7 (by decide +kernel) h3 h5
      have h9 : χ 9 = true := force 3 5 9 (by decide +kernel) h3 h5
      have h15 : χ 15 = true := force 3 5 15 (by decide +kernel) h3 h5
      have h4 : χ 4 = false := force 7 9 4 (by decide +kernel) h7 h9
      have h12 : χ 12 = true := force 4 5 12 (by decide +kernel) h4 h5
      have h8 : χ 8 = false := force 7 9 8 (by decide +kernel) h7 h9
      have h10 : χ 10 = false := force 7 15 10 (by decide +kernel) h7 h15
      have h1 : χ 1 = true := force 8 10 1 (by decide +kernel) h8 h10
      have h2 : χ 2 = true := force 8 10 2 (by decide +kernel) h8 h10
      have h11 : χ 11 = false := force 1 2 11 (by decide +kernel) h1 h2
      have h14 : χ 14 = true := force 4 10 14 (by decide +kernel) h4 h10
      exact avoid 8 10 11 (by decide +kernel) h8 h10 h11
    | true =>
      cases h12 : χ 12 with
      | false =>
        have h4 : χ 4 = true := force 5 12 4 (by decide +kernel) h5 h12
        have h9 : χ 9 = true := force 5 12 9 (by decide +kernel) h5 h12
        have h7 : χ 7 = false := force 4 9 7 (by decide +kernel) h4 h9
        have h13 : χ 13 = true := force 5 7 13 (by decide +kernel) h5 h7
        have h14 : χ 14 = false := force 4 13 14 (by decide +kernel) h4 h13
        exact avoid 5 7 14 (by decide +kernel) h5 h7 h14
      | true =>
        have h0 : χ 0 = false := force 3 12 0 (by decide +kernel) h3 h12
        have h6 : χ 6 = false := force 3 12 6 (by decide +kernel) h3 h12
        have h4 : χ 4 = true := force 0 6 4 (by decide +kernel) h0 h6
        have h8 : χ 8 = true := force 0 6 8 (by decide +kernel) h0 h6
        have h11 : χ 11 = false := force 3 12 11 (by decide +kernel) h3 h12
        cases h1 : χ 1 with
        | false =>
          have h2 : χ 2 = true := force 1 11 2 (by decide +kernel) h1 h11
          have h9 : χ 9 = true := force 1 5 9 (by decide +kernel) h1 h5
          have h10 : χ 10 = true := force 1 11 10 (by decide +kernel) h1 h11
          exact avoid 2 8 10 (by decide +kernel) h2 h8 h10
        | true =>
          have h2 : χ 2 = false := force 1 4 2 (by decide +kernel) h1 h4
          have h14 : χ 14 = false := force 1 4 14 (by decide +kernel) h1 h4
          have h10 : χ 10 = false := force 1 8 10 (by decide +kernel) h1 h8
          exact avoid 2 10 11 (by decide +kernel) h2 h10 h11
  | true =>
    cases h3 : χ 3 with
    | false =>
      cases h12 : χ 12 with
      | false =>
        have h0 : χ 0 = true := force 3 12 0 (by decide +kernel) h3 h12
        have h6 : χ 6 = true := force 3 12 6 (by decide +kernel) h3 h12
        have h4 : χ 4 = false := force 0 6 4 (by decide +kernel) h0 h6
        have h8 : χ 8 = false := force 0 6 8 (by decide +kernel) h0 h6
        have h11 : χ 11 = true := force 3 12 11 (by decide +kernel) h3 h12
        cases h1 : χ 1 with
        | false =>
          have h2 : χ 2 = true := force 1 4 2 (by decide +kernel) h1 h4
          have h14 : χ 14 = true := force 1 4 14 (by decide +kernel) h1 h4
          have h10 : χ 10 = true := force 1 8 10 (by decide +kernel) h1 h8
          exact avoid 2 10 11 (by decide +kernel) h2 h10 h11
        | true =>
          have h2 : χ 2 = false := force 1 11 2 (by decide +kernel) h1 h11
          have h9 : χ 9 = false := force 1 5 9 (by decide +kernel) h1 h5
          have h10 : χ 10 = false := force 1 11 10 (by decide +kernel) h1 h11
          exact avoid 2 8 10 (by decide +kernel) h2 h8 h10
      | true =>
        have h4 : χ 4 = false := force 5 12 4 (by decide +kernel) h5 h12
        have h9 : χ 9 = false := force 5 12 9 (by decide +kernel) h5 h12
        have h7 : χ 7 = true := force 4 9 7 (by decide +kernel) h4 h9
        have h13 : χ 13 = false := force 5 7 13 (by decide +kernel) h5 h7
        have h14 : χ 14 = true := force 4 13 14 (by decide +kernel) h4 h13
        exact avoid 5 7 14 (by decide +kernel) h5 h7 h14
    | true =>
      have h6 : χ 6 = false := force 3 5 6 (by decide +kernel) h3 h5
      have h7 : χ 7 = false := force 3 5 7 (by decide +kernel) h3 h5
      have h9 : χ 9 = false := force 3 5 9 (by decide +kernel) h3 h5
      have h15 : χ 15 = false := force 3 5 15 (by decide +kernel) h3 h5
      have h4 : χ 4 = true := force 7 9 4 (by decide +kernel) h7 h9
      have h12 : χ 12 = false := force 4 5 12 (by decide +kernel) h4 h5
      have h8 : χ 8 = true := force 7 9 8 (by decide +kernel) h7 h9
      have h10 : χ 10 = true := force 7 15 10 (by decide +kernel) h7 h15
      have h1 : χ 1 = false := force 8 10 1 (by decide +kernel) h8 h10
      have h2 : χ 2 = false := force 8 10 2 (by decide +kernel) h8 h10
      have h11 : χ 11 = true := force 1 2 11 (by decide +kernel) h1 h2
      have h14 : χ 14 = false := force 4 10 14 (by decide +kernel) h4 h10
      exact avoid 8 10 11 (by decide +kernel) h8 h10 h11
end PEqualNP.Outside.L_pcx_177_FourRows
