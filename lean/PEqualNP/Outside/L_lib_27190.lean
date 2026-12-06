import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27190

private inductive ColorTree where
  | clash (a b : Nat)
  | branch (v : Nat) (zero one two : ColorTree)

private def reads (assigned : List (Nat × Fin 3)) (v : Nat) : Option (Fin 3) :=
  (assigned.find? (fun p => p.1 == v)).map Prod.snd

private def valid (edges : List (Nat × Nat)) (assigned : List (Nat × Fin 3)) :
    ColorTree → Bool
  | .clash a b =>
      match reads assigned a with
      | none => false
      | some color => edges.contains (a,b) && (reads assigned b == some color)
  | .branch v zero one two =>
      valid edges ((v,0) :: assigned) zero &&
      valid edges ((v,1) :: assigned) one &&
      valid edges ((v,2) :: assigned) two

private def Agrees (col : Nat → Fin 3) (assigned : List (Nat × Fin 3)) : Prop :=
  ∀ v c, reads assigned v = some c → col v = c

private theorem agrees_cons {col : Nat → Fin 3} {assigned : List (Nat × Fin 3)}
    (previous : Agrees col assigned) {v : Nat} {color : Fin 3}
    (chosen : col v = color) : Agrees col ((v,color) :: assigned) := by
  intro u candidate present
  by_cases equal : v = u
  · subst u
    have same : color = candidate := by simpa [reads] using present
    exact chosen.trans same
  · have retained : reads assigned u = some candidate := by
      simpa [reads,equal] using present
    exact previous u candidate retained

private theorem available_colors (color : Fin 3) :
    color = 0 ∨ color = 1 ∨ color = 2 := by
  fin_cases color <;> decide

private theorem rejects (edges : List (Nat × Nat)) (col : Nat → Fin 3)
    (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) (tree : ColorTree)
    (assigned : List (Nat × Fin 3)) (certified : valid edges assigned tree = true)
    (agrees : Agrees col assigned) : False := by
  induction tree generalizing assigned with
  | clash a b =>
    cases chosen : reads assigned a with
    | none => simp [valid,chosen] at certified
    | some color =>
      have checked : (edges.contains (a,b) && (reads assigned b == some color)) = true := by
        simpa only [valid,chosen] using certified
      obtain ⟨edge,same⟩ := Bool.and_eq_true_iff.mp checked
      exact proper (a,b) (List.contains_iff_mem.mp edge)
        ((agrees a color chosen).trans (agrees b color (beq_iff_eq.mp same)).symm)
  | branch v zero one two ih0 ih1 ih2 =>
    have checked :
        ((valid edges ((v,0) :: assigned) zero && valid edges ((v,1) :: assigned) one) &&
        valid edges ((v,2) :: assigned) two) = true := certified
    obtain ⟨firstPair,last⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨first,middle⟩ := Bool.and_eq_true_iff.mp firstPair
    rcases available_colors (col v) with h | h | h
    · exact ih0 _ first (agrees_cons agrees h)
    · exact ih1 _ middle (agrees_cons agrees h)
    · exact ih2 _ last (agrees_cons agrees h)

private def graph : List (Nat × Nat) := [(0, 1), (0, 7), (0, 8), (1, 11), (1, 15), (1, 19), (2, 3), (2, 6), (2, 13), (2, 14), (2, 17), (3, 5), (3, 7), (3, 12), (3, 13), (3, 14), (3, 16), (4, 5), (4, 7), (4, 11), (4, 19), (5, 8), (6, 10), (6, 12), (7, 9), (8, 9), (8, 11), (8, 16), (9, 19), (10, 12), (10, 18), (12, 15), (12, 17), (13, 18), (14, 15), (16, 19), (17, 18)]

set_option maxRecDepth 4000 in
private def certificate : ColorTree :=
  .branch 3
    (.branch 2
      (.clash 2 3)
      (.branch 13
        (.clash 3 13)
        (.clash 2 13)
        (.branch 14
          (.clash 3 14)
          (.clash 2 14)
          (.branch 12
            (.clash 3 12)
            (.branch 15
              (.branch 1
                (.clash 1 15)
                (.branch 7
                  (.clash 3 7)
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.clash 1 19)
                      (.branch 9
                        (.branch 11
                          (.clash 4 11)
                          (.clash 1 11)
                          (.branch 8
                            (.clash 8 9)
                            (.branch 16 (.clash 3 16) (.clash 8 16) (.clash 16 19))
                            (.clash 8 11)))
                        (.clash 7 9)
                        (.clash 9 19)))
                    (.clash 4 7)
                    (.branch 19
                      (.branch 5
                        (.clash 3 5)
                        (.branch 9
                          (.clash 9 19)
                          (.clash 7 9)
                          (.branch 8
                            (.branch 11 (.clash 8 11) (.clash 1 11) (.clash 4 11))
                            (.clash 5 8)
                            (.clash 8 9)))
                        (.clash 4 5))
                      (.clash 1 19)
                      (.clash 4 19)))
                  (.branch 0
                    (.branch 8
                      (.clash 0 8)
                      (.branch 5
                        (.clash 3 5)
                        (.clash 5 8)
                        (.branch 9
                          (.branch 19
                            (.clash 9 19)
                            (.clash 1 19)
                            (.branch 16 (.clash 3 16) (.clash 8 16) (.clash 16 19)))
                          (.clash 8 9)
                          (.clash 7 9)))
                      (.branch 5
                        (.clash 3 5)
                        (.branch 4
                          (.branch 11 (.clash 4 11) (.clash 1 11) (.clash 8 11))
                          (.clash 4 5)
                          (.clash 4 7))
                        (.clash 5 8)))
                    (.clash 0 1)
                    (.clash 0 7)))
                (.branch 7
                  (.clash 3 7)
                  (.branch 0
                    (.branch 8
                      (.clash 0 8)
                      (.branch 5
                        (.clash 3 5)
                        (.clash 5 8)
                        (.branch 4
                          (.branch 11 (.clash 4 11) (.clash 8 11) (.clash 1 11))
                          (.clash 4 7)
                          (.clash 4 5)))
                      (.branch 5
                        (.clash 3 5)
                        (.branch 9
                          (.branch 19
                            (.clash 9 19)
                            (.branch 16 (.clash 3 16) (.clash 16 19) (.clash 8 16))
                            (.clash 1 19))
                          (.clash 7 9)
                          (.clash 8 9))
                        (.clash 5 8)))
                    (.clash 0 7)
                    (.clash 0 1))
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.branch 9
                        (.branch 11
                          (.clash 4 11)
                          (.branch 8
                            (.clash 8 9)
                            (.clash 8 11)
                            (.branch 16 (.clash 3 16) (.clash 16 19) (.clash 8 16)))
                          (.clash 1 11))
                        (.clash 9 19)
                        (.clash 7 9))
                      (.clash 1 19))
                    (.branch 19
                      (.branch 5
                        (.clash 3 5)
                        (.clash 4 5)
                        (.branch 9
                          (.clash 9 19)
                          (.branch 8
                            (.branch 11 (.clash 8 11) (.clash 4 11) (.clash 1 11))
                            (.clash 8 9)
                            (.clash 5 8))
                          (.clash 7 9)))
                      (.clash 4 19)
                      (.clash 1 19))
                    (.clash 4 7))))
              (.clash 12 15)
              (.clash 14 15))
            (.branch 6
              (.branch 10
                (.clash 6 10)
                (.branch 17
                  (.branch 18 (.clash 17 18) (.clash 10 18) (.clash 13 18))
                  (.clash 2 17)
                  (.clash 12 17))
                (.clash 10 12))
              (.clash 2 6)
              (.clash 6 12)))))
      (.branch 13
        (.clash 3 13)
        (.branch 14
          (.clash 3 14)
          (.branch 12
            (.clash 3 12)
            (.branch 6
              (.branch 10
                (.clash 6 10)
                (.clash 10 12)
                (.branch 17
                  (.branch 18 (.clash 17 18) (.clash 13 18) (.clash 10 18))
                  (.clash 12 17)
                  (.clash 2 17)))
              (.clash 6 12)
              (.clash 2 6))
            (.branch 15
              (.branch 1
                (.clash 1 15)
                (.branch 7
                  (.clash 3 7)
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.clash 1 19)
                      (.branch 9
                        (.branch 11
                          (.clash 4 11)
                          (.clash 1 11)
                          (.branch 8
                            (.clash 8 9)
                            (.branch 16 (.clash 3 16) (.clash 8 16) (.clash 16 19))
                            (.clash 8 11)))
                        (.clash 7 9)
                        (.clash 9 19)))
                    (.clash 4 7)
                    (.branch 19
                      (.branch 5
                        (.clash 3 5)
                        (.branch 9
                          (.clash 9 19)
                          (.clash 7 9)
                          (.branch 8
                            (.branch 11 (.clash 8 11) (.clash 1 11) (.clash 4 11))
                            (.clash 5 8)
                            (.clash 8 9)))
                        (.clash 4 5))
                      (.clash 1 19)
                      (.clash 4 19)))
                  (.branch 0
                    (.branch 8
                      (.clash 0 8)
                      (.branch 5
                        (.clash 3 5)
                        (.clash 5 8)
                        (.branch 9
                          (.branch 19
                            (.clash 9 19)
                            (.clash 1 19)
                            (.branch 16 (.clash 3 16) (.clash 8 16) (.clash 16 19)))
                          (.clash 8 9)
                          (.clash 7 9)))
                      (.branch 5
                        (.clash 3 5)
                        (.branch 4
                          (.branch 11 (.clash 4 11) (.clash 1 11) (.clash 8 11))
                          (.clash 4 5)
                          (.clash 4 7))
                        (.clash 5 8)))
                    (.clash 0 1)
                    (.clash 0 7)))
                (.branch 7
                  (.clash 3 7)
                  (.branch 0
                    (.branch 8
                      (.clash 0 8)
                      (.branch 5
                        (.clash 3 5)
                        (.clash 5 8)
                        (.branch 4
                          (.branch 11 (.clash 4 11) (.clash 8 11) (.clash 1 11))
                          (.clash 4 7)
                          (.clash 4 5)))
                      (.branch 5
                        (.clash 3 5)
                        (.branch 9
                          (.branch 19
                            (.clash 9 19)
                            (.branch 16 (.clash 3 16) (.clash 16 19) (.clash 8 16))
                            (.clash 1 19))
                          (.clash 7 9)
                          (.clash 8 9))
                        (.clash 5 8)))
                    (.clash 0 7)
                    (.clash 0 1))
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.branch 9
                        (.branch 11
                          (.clash 4 11)
                          (.branch 8
                            (.clash 8 9)
                            (.clash 8 11)
                            (.branch 16 (.clash 3 16) (.clash 16 19) (.clash 8 16)))
                          (.clash 1 11))
                        (.clash 9 19)
                        (.clash 7 9))
                      (.clash 1 19))
                    (.branch 19
                      (.branch 5
                        (.clash 3 5)
                        (.clash 4 5)
                        (.branch 9
                          (.clash 9 19)
                          (.branch 8
                            (.branch 11 (.clash 8 11) (.clash 4 11) (.clash 1 11))
                            (.clash 8 9)
                            (.clash 5 8))
                          (.clash 7 9)))
                      (.clash 4 19)
                      (.clash 1 19))
                    (.clash 4 7))))
              (.clash 14 15)
              (.clash 12 15)))
          (.clash 2 14))
        (.clash 2 13)))
    (.branch 2
      (.branch 13
        (.clash 2 13)
        (.clash 3 13)
        (.branch 14
          (.clash 2 14)
          (.clash 3 14)
          (.branch 12
            (.branch 15
              (.clash 12 15)
              (.branch 1
                (.branch 7
                  (.branch 4
                    (.clash 4 7)
                    (.branch 19
                      (.clash 1 19)
                      (.clash 4 19)
                      (.branch 9
                        (.clash 7 9)
                        (.branch 11
                          (.clash 1 11)
                          (.clash 4 11)
                          (.branch 8
                            (.branch 16 (.clash 8 16) (.clash 3 16) (.clash 16 19))
                            (.clash 8 9)
                            (.clash 8 11)))
                        (.clash 9 19)))
                    (.branch 19
                      (.clash 1 19)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.clash 9 19)
                          (.branch 8
                            (.clash 5 8)
                            (.branch 11 (.clash 1 11) (.clash 8 11) (.clash 4 11))
                            (.clash 8 9)))
                        (.clash 3 5)
                        (.clash 4 5))
                      (.clash 4 19)))
                  (.clash 3 7)
                  (.branch 0
                    (.clash 0 1)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.clash 3 5)
                        (.branch 9
                          (.clash 8 9)
                          (.branch 19
                            (.clash 1 19)
                            (.clash 9 19)
                            (.branch 16 (.clash 8 16) (.clash 3 16) (.clash 16 19)))
                          (.clash 7 9)))
                      (.clash 0 8)
                      (.branch 5
                        (.branch 4
                          (.clash 4 5)
                          (.branch 11 (.clash 1 11) (.clash 4 11) (.clash 8 11))
                          (.clash 4 7))
                        (.clash 3 5)
                        (.clash 5 8)))
                    (.clash 0 7)))
                (.clash 1 15)
                (.branch 7
                  (.branch 0
                    (.clash 0 7)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.clash 3 5)
                        (.branch 4
                          (.clash 4 7)
                          (.branch 11 (.clash 8 11) (.clash 4 11) (.clash 1 11))
                          (.clash 4 5)))
                      (.clash 0 8)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.branch 19
                            (.branch 16 (.clash 16 19) (.clash 3 16) (.clash 8 16))
                            (.clash 9 19)
                            (.clash 1 19))
                          (.clash 8 9))
                        (.clash 3 5)
                        (.clash 5 8)))
                    (.clash 0 1))
                  (.clash 3 7)
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.branch 5
                        (.clash 4 5)
                        (.clash 3 5)
                        (.branch 9
                          (.branch 8
                            (.clash 8 9)
                            (.branch 11 (.clash 4 11) (.clash 8 11) (.clash 1 11))
                            (.clash 5 8))
                          (.clash 9 19)
                          (.clash 7 9)))
                      (.clash 1 19))
                    (.branch 19
                      (.branch 9
                        (.clash 9 19)
                        (.branch 11
                          (.branch 8
                            (.clash 8 11)
                            (.clash 8 9)
                            (.branch 16 (.clash 16 19) (.clash 3 16) (.clash 8 16)))
                          (.clash 4 11)
                          (.clash 1 11))
                        (.clash 7 9))
                      (.clash 4 19)
                      (.clash 1 19))
                    (.clash 4 7))))
              (.clash 14 15))
            (.clash 3 12)
            (.branch 6
              (.clash 2 6)
              (.branch 10
                (.branch 17
                  (.clash 2 17)
                  (.branch 18 (.clash 10 18) (.clash 17 18) (.clash 13 18))
                  (.clash 12 17))
                (.clash 6 10)
                (.clash 10 12))
              (.clash 6 12)))))
      (.clash 2 3)
      (.branch 13
        (.branch 14
          (.branch 12
            (.branch 6
              (.clash 6 12)
              (.branch 10
                (.clash 10 12)
                (.clash 6 10)
                (.branch 17
                  (.clash 12 17)
                  (.branch 18 (.clash 13 18) (.clash 17 18) (.clash 10 18))
                  (.clash 2 17)))
              (.clash 2 6))
            (.clash 3 12)
            (.branch 15
              (.clash 14 15)
              (.branch 1
                (.branch 7
                  (.branch 4
                    (.clash 4 7)
                    (.branch 19
                      (.clash 1 19)
                      (.clash 4 19)
                      (.branch 9
                        (.clash 7 9)
                        (.branch 11
                          (.clash 1 11)
                          (.clash 4 11)
                          (.branch 8
                            (.branch 16 (.clash 8 16) (.clash 3 16) (.clash 16 19))
                            (.clash 8 9)
                            (.clash 8 11)))
                        (.clash 9 19)))
                    (.branch 19
                      (.clash 1 19)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.clash 9 19)
                          (.branch 8
                            (.clash 5 8)
                            (.branch 11 (.clash 1 11) (.clash 8 11) (.clash 4 11))
                            (.clash 8 9)))
                        (.clash 3 5)
                        (.clash 4 5))
                      (.clash 4 19)))
                  (.clash 3 7)
                  (.branch 0
                    (.clash 0 1)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.clash 3 5)
                        (.branch 9
                          (.clash 8 9)
                          (.branch 19
                            (.clash 1 19)
                            (.clash 9 19)
                            (.branch 16 (.clash 8 16) (.clash 3 16) (.clash 16 19)))
                          (.clash 7 9)))
                      (.clash 0 8)
                      (.branch 5
                        (.branch 4
                          (.clash 4 5)
                          (.branch 11 (.clash 1 11) (.clash 4 11) (.clash 8 11))
                          (.clash 4 7))
                        (.clash 3 5)
                        (.clash 5 8)))
                    (.clash 0 7)))
                (.clash 1 15)
                (.branch 7
                  (.branch 0
                    (.clash 0 7)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.clash 3 5)
                        (.branch 4
                          (.clash 4 7)
                          (.branch 11 (.clash 8 11) (.clash 4 11) (.clash 1 11))
                          (.clash 4 5)))
                      (.clash 0 8)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.branch 19
                            (.branch 16 (.clash 16 19) (.clash 3 16) (.clash 8 16))
                            (.clash 9 19)
                            (.clash 1 19))
                          (.clash 8 9))
                        (.clash 3 5)
                        (.clash 5 8)))
                    (.clash 0 1))
                  (.clash 3 7)
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.branch 5
                        (.clash 4 5)
                        (.clash 3 5)
                        (.branch 9
                          (.branch 8
                            (.clash 8 9)
                            (.branch 11 (.clash 4 11) (.clash 8 11) (.clash 1 11))
                            (.clash 5 8))
                          (.clash 9 19)
                          (.clash 7 9)))
                      (.clash 1 19))
                    (.branch 19
                      (.branch 9
                        (.clash 9 19)
                        (.branch 11
                          (.branch 8
                            (.clash 8 11)
                            (.clash 8 9)
                            (.branch 16 (.clash 16 19) (.clash 3 16) (.clash 8 16)))
                          (.clash 4 11)
                          (.clash 1 11))
                        (.clash 7 9))
                      (.clash 4 19)
                      (.clash 1 19))
                    (.clash 4 7))))
              (.clash 12 15)))
          (.clash 3 14)
          (.clash 2 14))
        (.clash 3 13)
        (.clash 2 13)))
    (.branch 2
      (.branch 13
        (.clash 2 13)
        (.branch 14
          (.clash 2 14)
          (.branch 12
            (.branch 15
              (.clash 12 15)
              (.clash 14 15)
              (.branch 1
                (.branch 7
                  (.branch 4
                    (.clash 4 7)
                    (.branch 19
                      (.clash 1 19)
                      (.clash 4 19)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.branch 8
                            (.clash 5 8)
                            (.clash 8 9)
                            (.branch 11 (.clash 1 11) (.clash 4 11) (.clash 8 11)))
                          (.clash 9 19))
                        (.clash 4 5)
                        (.clash 3 5)))
                    (.branch 19
                      (.clash 1 19)
                      (.branch 9
                        (.clash 7 9)
                        (.clash 9 19)
                        (.branch 11
                          (.clash 1 11)
                          (.branch 8
                            (.branch 16 (.clash 8 16) (.clash 16 19) (.clash 3 16))
                            (.clash 8 11)
                            (.clash 8 9))
                          (.clash 4 11)))
                      (.clash 4 19)))
                  (.branch 0
                    (.clash 0 1)
                    (.clash 0 7)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.branch 9
                          (.clash 8 9)
                          (.clash 7 9)
                          (.branch 19
                            (.clash 1 19)
                            (.branch 16 (.clash 8 16) (.clash 16 19) (.clash 3 16))
                            (.clash 9 19)))
                        (.clash 3 5))
                      (.branch 5
                        (.branch 4
                          (.clash 4 5)
                          (.clash 4 7)
                          (.branch 11 (.clash 1 11) (.clash 8 11) (.clash 4 11)))
                        (.clash 5 8)
                        (.clash 3 5))
                      (.clash 0 8)))
                  (.clash 3 7))
                (.branch 7
                  (.branch 0
                    (.clash 0 7)
                    (.clash 0 1)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.branch 4
                          (.clash 4 7)
                          (.clash 4 5)
                          (.branch 11 (.clash 8 11) (.clash 1 11) (.clash 4 11)))
                        (.clash 3 5))
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.clash 8 9)
                          (.branch 19
                            (.branch 16 (.clash 16 19) (.clash 8 16) (.clash 3 16))
                            (.clash 1 19)
                            (.clash 9 19)))
                        (.clash 5 8)
                        (.clash 3 5))
                      (.clash 0 8)))
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.clash 1 19)
                      (.branch 5
                        (.clash 4 5)
                        (.branch 9
                          (.branch 8
                            (.clash 8 9)
                            (.clash 5 8)
                            (.branch 11 (.clash 4 11) (.clash 1 11) (.clash 8 11)))
                          (.clash 7 9)
                          (.clash 9 19))
                        (.clash 3 5)))
                    (.clash 4 7)
                    (.branch 19
                      (.branch 9
                        (.clash 9 19)
                        (.clash 7 9)
                        (.branch 11
                          (.branch 8
                            (.clash 8 11)
                            (.branch 16 (.clash 16 19) (.clash 8 16) (.clash 3 16))
                            (.clash 8 9))
                          (.clash 1 11)
                          (.clash 4 11)))
                      (.clash 1 19)
                      (.clash 4 19)))
                  (.clash 3 7))
                (.clash 1 15)))
            (.branch 6
              (.clash 2 6)
              (.clash 6 12)
              (.branch 10
                (.branch 17
                  (.clash 2 17)
                  (.clash 12 17)
                  (.branch 18 (.clash 10 18) (.clash 13 18) (.clash 17 18)))
                (.clash 10 12)
                (.clash 6 10)))
            (.clash 3 12))
          (.clash 3 14))
        (.clash 3 13))
      (.branch 13
        (.branch 14
          (.branch 12
            (.branch 6
              (.clash 6 12)
              (.clash 2 6)
              (.branch 10
                (.clash 10 12)
                (.branch 17
                  (.clash 12 17)
                  (.clash 2 17)
                  (.branch 18 (.clash 13 18) (.clash 10 18) (.clash 17 18)))
                (.clash 6 10)))
            (.branch 15
              (.clash 14 15)
              (.clash 12 15)
              (.branch 1
                (.branch 7
                  (.branch 4
                    (.clash 4 7)
                    (.branch 19
                      (.clash 1 19)
                      (.clash 4 19)
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.branch 8
                            (.clash 5 8)
                            (.clash 8 9)
                            (.branch 11 (.clash 1 11) (.clash 4 11) (.clash 8 11)))
                          (.clash 9 19))
                        (.clash 4 5)
                        (.clash 3 5)))
                    (.branch 19
                      (.clash 1 19)
                      (.branch 9
                        (.clash 7 9)
                        (.clash 9 19)
                        (.branch 11
                          (.clash 1 11)
                          (.branch 8
                            (.branch 16 (.clash 8 16) (.clash 16 19) (.clash 3 16))
                            (.clash 8 11)
                            (.clash 8 9))
                          (.clash 4 11)))
                      (.clash 4 19)))
                  (.branch 0
                    (.clash 0 1)
                    (.clash 0 7)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.branch 9
                          (.clash 8 9)
                          (.clash 7 9)
                          (.branch 19
                            (.clash 1 19)
                            (.branch 16 (.clash 8 16) (.clash 16 19) (.clash 3 16))
                            (.clash 9 19)))
                        (.clash 3 5))
                      (.branch 5
                        (.branch 4
                          (.clash 4 5)
                          (.clash 4 7)
                          (.branch 11 (.clash 1 11) (.clash 8 11) (.clash 4 11)))
                        (.clash 5 8)
                        (.clash 3 5))
                      (.clash 0 8)))
                  (.clash 3 7))
                (.branch 7
                  (.branch 0
                    (.clash 0 7)
                    (.clash 0 1)
                    (.branch 8
                      (.branch 5
                        (.clash 5 8)
                        (.branch 4
                          (.clash 4 7)
                          (.clash 4 5)
                          (.branch 11 (.clash 8 11) (.clash 1 11) (.clash 4 11)))
                        (.clash 3 5))
                      (.branch 5
                        (.branch 9
                          (.clash 7 9)
                          (.clash 8 9)
                          (.branch 19
                            (.branch 16 (.clash 16 19) (.clash 8 16) (.clash 3 16))
                            (.clash 1 19)
                            (.clash 9 19)))
                        (.clash 5 8)
                        (.clash 3 5))
                      (.clash 0 8)))
                  (.branch 4
                    (.branch 19
                      (.clash 4 19)
                      (.clash 1 19)
                      (.branch 5
                        (.clash 4 5)
                        (.branch 9
                          (.branch 8
                            (.clash 8 9)
                            (.clash 5 8)
                            (.branch 11 (.clash 4 11) (.clash 1 11) (.clash 8 11)))
                          (.clash 7 9)
                          (.clash 9 19))
                        (.clash 3 5)))
                    (.clash 4 7)
                    (.branch 19
                      (.branch 9
                        (.clash 9 19)
                        (.clash 7 9)
                        (.branch 11
                          (.branch 8
                            (.clash 8 11)
                            (.branch 16 (.clash 16 19) (.clash 8 16) (.clash 3 16))
                            (.clash 8 9))
                          (.clash 1 11)
                          (.clash 4 11)))
                      (.clash 1 19)
                      (.clash 4 19)))
                  (.clash 3 7))
                (.clash 1 15)))
            (.clash 3 12))
          (.clash 2 14)
          (.clash 3 14))
        (.clash 2 13)
        (.clash 3 13))
      (.clash 2 3))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem certificate_valid : valid graph [] certificate = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27190

open PEqualNP.Outside.L_lib_27190 in
theorem PEqualNP.Outside.L_lib_27190 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 8), (1, 11), (1, 15), (1, 19), (2, 3), (2, 6), (2, 13), (2, 14), (2, 17), (3, 5), (3, 7), (3, 12), (3, 13), (3, 14), (3, 16), (4, 5), (4, 7), (4, 11), (4, 19), (5, 8), (6, 10), (6, 12), (7, 9), (8, 9), (8, 11), (8, 16), (9, 19), (10, 12), (10, 18), (12, 15), (12, 17), (13, 18), (14, 15), (16, 19), (17, 18)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E expected colorable
  obtain ⟨col,proper⟩ := colorable
  have same : E = graph := expected
  subst E
  exact rejects graph col proper certificate [] certificate_valid (by simp [Agrees,reads])
