import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25867_aux

private def cp : List (List ℕ) := [
   [0,2,4],
   [0,6,8],
   [2,10,12],
   [2,14,16],
   [18,2,20],
   [18,22,24],
   [26,2,28],
   [30,2,22],
   [32,22,34],
   [36,38,40],
   [32,18,4],
   [36,42,44],
   [4,46,40],
   [38,4,16],
   [18,48,10],
   [30,50,24],
   [52,32,2],
   [52,4,14],
   [18,54,12],
   [18,34,56],
   [32,20,56],
   [36,58,44],
   [60,50,56],
   [2,40,44],
   [22,62,56],
   [64,28,62],
   [48,4,8],
   [36,66,68],
   [70,40,16],
   [6,2,54],
   [26,64,18],
   [6,48,12],
   [42,14,68],
   [32,46,70],
   [32,58,66],
   [26,60,24]]

private def original : List (List ℕ) := [
   [0,2,4],
   [2,6,8],
   [4,8,10],
   [12,14,16],
   [14,18,20],
   [22,16,24],
   [0,26,24],
   [6,4,12],
   [26,8,14],
   [28,30,20],
   [30,12,24],
   [2,12,18],
   [6,14,22],
   [4,22,20],
   [8,16,32],
   [0,28,32],
   [0,8,12],
   [4,30,16],
   [4,14,32],
   [8,18,24],
   [6,10,20],
   [26,30,32]]

private def f (i : ℕ) : ℕ := ([0,8,12,26,24,16,32,18,24,4,10,14,32,0,12,26,6,22,4,30,16,14,32,14,30,30,2,14,20,14,28,18,2,22,20,22] : List ℕ).getD i 0
private def source (i : ℕ) : ℕ := ([16,6,14,19,2,18,16,8,12,17,7,18,3,10,17,21,1,11,18,13,20,18,9,14,4,11,10,13,5,8,0,21,4,12,12,15] : List ℕ).getD i 0
private def occurrence (i : ℕ) : ℕ × ℕ := ([(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,0),(4,2),(5,1),(5,2),(6,0),(6,2),(7,0),(8,0),(8,2),(9,0),(9,1),(9,2),(11,1),(11,2),(12,1),(14,1),(15,1),(16,0),(18,1),(19,2),(21,1),(22,0),(24,1),(25,0),(27,1),(27,2),(28,0)] : List (ℕ × ℕ)).getD i (0,0)
private def witness (i : ℕ) : ℕ := ([21018363736,64848793606,64697798774,56846111860,21882851700,20540794228,24835757428,19500578164,22688288116,56845587828,20406453068,47721141620,30548350324,56846112116,64697798742,19500610932,56779003124,56846111988,64714575886,22688157044,21882852724,56845849972,19467056500,56841655668,22688290164,24835773812,64848793622,64898913652,64899700084,64848793614,20540806516,64832016438,47719044468,30539961716,56308979060,20540798324] : List ℕ).getD i 0

private def row (c : ℕ) := cp.getD c []
private def lit (c p : ℕ) := (row c).getD p 0
private def idx (c p : ℕ) := lit c p / 2
private def value (a : ℕ → Bool) (c p : ℕ) := a (idx c p) != (lit c p % 2 == 1)
private def nae (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < (row c).length, ∃ q < (row c).length, value a c p ≠ value a c q
private def img (l : ℕ) := 2 * (f (l/2)/2) + (f (l/2)%2 + l%2)%2
private def mix (x y z : Bool) : Prop := ¬(x = y ∧ y = z)

private theorem row_three (c : Fin 36) : (row c.val).length = 3 := by
  revert c
  decide

private theorem positive (c : Fin 36) (p : Fin 3) : (lit c.val p.val % 2 == 1) = false := by
  revert c p
  decide

private theorem simplify_value (a : ℕ → Bool) (c : Fin 36) (p : Fin 3) :
    value a c.val p.val = a (idx c.val p.val) := by
  simp [value, positive c p]

private theorem getMix (a : ℕ → Bool) (H : ∀ c < cp.length, nae a c) (i : Fin 36) :
    mix (a (idx i.val 0)) (a (idx i.val 1)) (a (idx i.val 2)) := by
  obtain ⟨p,hp,q,hq,hn⟩ := H i.val i.isLt
  intro h
  have eq (j : ℕ) (hj : j < (row i.val).length) : value a i.val j = a (idx i.val 0) := by
    rw [row_three i] at hj
    have v := simplify_value a i ⟨j,hj⟩
    change value a i.val j = a (idx i.val j) at v
    rw [v]
    interval_cases j
    · rfl
    · exact h.1.symm
    · exact h.2.symm.trans h.1.symm
  exact hn ((eq p hp).trans (eq q hq).symm)

private theorem monochrome {x y z b : Bool} (hm : mix x y z)
    (hx : x = b) (hy : y = b) (hz : z = b) : False :=
  hm ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private theorem forceFirst {x y z b : Bool} (hm : mix x y z)
    (hy : y = b) (hz : z = b) : x = !b := by
  subst y
  subst z
  cases x <;> cases b <;> simp_all [mix]

private theorem forceSecond {x y z b : Bool} (hm : mix x y z)
    (hx : x = b) (hz : z = b) : y = !b := by
  subst x
  subst z
  cases y <;> cases b <;> simp_all [mix]

private theorem forceThird {x y z b : Bool} (hm : mix x y z)
    (hx : x = b) (hy : y = b) : z = !b := by
  subst x
  subst y
  cases z <;> cases b <;> simp_all [mix]

private theorem splitBool (b : Bool) (hf : b = false → False) (ht : b = true → False) : False := by
  cases b
  · exact hf rfl
  · exact ht rfl

private theorem refute (a : ℕ → Bool) (H : ∀ c < cp.length, nae a c) : False := by
  have r0 : mix (a 0) (a 1) (a 2) := by
    simpa only [Fin.val_mk, show idx 0 0 = 0 by decide, show idx 0 1 = 1 by decide, show idx 0 2 = 2 by decide] using (getMix a H ⟨0,by decide⟩)
  have r1 : mix (a 0) (a 3) (a 4) := by
    simpa only [Fin.val_mk, show idx 1 0 = 0 by decide, show idx 1 1 = 3 by decide, show idx 1 2 = 4 by decide] using (getMix a H ⟨1,by decide⟩)
  have r2 : mix (a 1) (a 5) (a 6) := by
    simpa only [Fin.val_mk, show idx 2 0 = 1 by decide, show idx 2 1 = 5 by decide, show idx 2 2 = 6 by decide] using (getMix a H ⟨2,by decide⟩)
  have r3 : mix (a 1) (a 7) (a 8) := by
    simpa only [Fin.val_mk, show idx 3 0 = 1 by decide, show idx 3 1 = 7 by decide, show idx 3 2 = 8 by decide] using (getMix a H ⟨3,by decide⟩)
  have r4 : mix (a 9) (a 1) (a 10) := by
    simpa only [Fin.val_mk, show idx 4 0 = 9 by decide, show idx 4 1 = 1 by decide, show idx 4 2 = 10 by decide] using (getMix a H ⟨4,by decide⟩)
  have r5 : mix (a 9) (a 11) (a 12) := by
    simpa only [Fin.val_mk, show idx 5 0 = 9 by decide, show idx 5 1 = 11 by decide, show idx 5 2 = 12 by decide] using (getMix a H ⟨5,by decide⟩)
  have r6 : mix (a 13) (a 1) (a 14) := by
    simpa only [Fin.val_mk, show idx 6 0 = 13 by decide, show idx 6 1 = 1 by decide, show idx 6 2 = 14 by decide] using (getMix a H ⟨6,by decide⟩)
  have r7 : mix (a 15) (a 1) (a 11) := by
    simpa only [Fin.val_mk, show idx 7 0 = 15 by decide, show idx 7 1 = 1 by decide, show idx 7 2 = 11 by decide] using (getMix a H ⟨7,by decide⟩)
  have r8 : mix (a 16) (a 11) (a 17) := by
    simpa only [Fin.val_mk, show idx 8 0 = 16 by decide, show idx 8 1 = 11 by decide, show idx 8 2 = 17 by decide] using (getMix a H ⟨8,by decide⟩)
  have r9 : mix (a 18) (a 19) (a 20) := by
    simpa only [Fin.val_mk, show idx 9 0 = 18 by decide, show idx 9 1 = 19 by decide, show idx 9 2 = 20 by decide] using (getMix a H ⟨9,by decide⟩)
  have r10 : mix (a 16) (a 9) (a 2) := by
    simpa only [Fin.val_mk, show idx 10 0 = 16 by decide, show idx 10 1 = 9 by decide, show idx 10 2 = 2 by decide] using (getMix a H ⟨10,by decide⟩)
  have r11 : mix (a 18) (a 21) (a 22) := by
    simpa only [Fin.val_mk, show idx 11 0 = 18 by decide, show idx 11 1 = 21 by decide, show idx 11 2 = 22 by decide] using (getMix a H ⟨11,by decide⟩)
  have r12 : mix (a 2) (a 23) (a 20) := by
    simpa only [Fin.val_mk, show idx 12 0 = 2 by decide, show idx 12 1 = 23 by decide, show idx 12 2 = 20 by decide] using (getMix a H ⟨12,by decide⟩)
  have r13 : mix (a 19) (a 2) (a 8) := by
    simpa only [Fin.val_mk, show idx 13 0 = 19 by decide, show idx 13 1 = 2 by decide, show idx 13 2 = 8 by decide] using (getMix a H ⟨13,by decide⟩)
  have r14 : mix (a 9) (a 24) (a 5) := by
    simpa only [Fin.val_mk, show idx 14 0 = 9 by decide, show idx 14 1 = 24 by decide, show idx 14 2 = 5 by decide] using (getMix a H ⟨14,by decide⟩)
  have r15 : mix (a 15) (a 25) (a 12) := by
    simpa only [Fin.val_mk, show idx 15 0 = 15 by decide, show idx 15 1 = 25 by decide, show idx 15 2 = 12 by decide] using (getMix a H ⟨15,by decide⟩)
  have r16 : mix (a 26) (a 16) (a 1) := by
    simpa only [Fin.val_mk, show idx 16 0 = 26 by decide, show idx 16 1 = 16 by decide, show idx 16 2 = 1 by decide] using (getMix a H ⟨16,by decide⟩)
  have r17 : mix (a 26) (a 2) (a 7) := by
    simpa only [Fin.val_mk, show idx 17 0 = 26 by decide, show idx 17 1 = 2 by decide, show idx 17 2 = 7 by decide] using (getMix a H ⟨17,by decide⟩)
  have r18 : mix (a 9) (a 27) (a 6) := by
    simpa only [Fin.val_mk, show idx 18 0 = 9 by decide, show idx 18 1 = 27 by decide, show idx 18 2 = 6 by decide] using (getMix a H ⟨18,by decide⟩)
  have r19 : mix (a 9) (a 17) (a 28) := by
    simpa only [Fin.val_mk, show idx 19 0 = 9 by decide, show idx 19 1 = 17 by decide, show idx 19 2 = 28 by decide] using (getMix a H ⟨19,by decide⟩)
  have r20 : mix (a 16) (a 10) (a 28) := by
    simpa only [Fin.val_mk, show idx 20 0 = 16 by decide, show idx 20 1 = 10 by decide, show idx 20 2 = 28 by decide] using (getMix a H ⟨20,by decide⟩)
  have r21 : mix (a 18) (a 29) (a 22) := by
    simpa only [Fin.val_mk, show idx 21 0 = 18 by decide, show idx 21 1 = 29 by decide, show idx 21 2 = 22 by decide] using (getMix a H ⟨21,by decide⟩)
  have r22 : mix (a 30) (a 25) (a 28) := by
    simpa only [Fin.val_mk, show idx 22 0 = 30 by decide, show idx 22 1 = 25 by decide, show idx 22 2 = 28 by decide] using (getMix a H ⟨22,by decide⟩)
  have r23 : mix (a 1) (a 20) (a 22) := by
    simpa only [Fin.val_mk, show idx 23 0 = 1 by decide, show idx 23 1 = 20 by decide, show idx 23 2 = 22 by decide] using (getMix a H ⟨23,by decide⟩)
  have r24 : mix (a 11) (a 31) (a 28) := by
    simpa only [Fin.val_mk, show idx 24 0 = 11 by decide, show idx 24 1 = 31 by decide, show idx 24 2 = 28 by decide] using (getMix a H ⟨24,by decide⟩)
  have r25 : mix (a 32) (a 14) (a 31) := by
    simpa only [Fin.val_mk, show idx 25 0 = 32 by decide, show idx 25 1 = 14 by decide, show idx 25 2 = 31 by decide] using (getMix a H ⟨25,by decide⟩)
  have r26 : mix (a 24) (a 2) (a 4) := by
    simpa only [Fin.val_mk, show idx 26 0 = 24 by decide, show idx 26 1 = 2 by decide, show idx 26 2 = 4 by decide] using (getMix a H ⟨26,by decide⟩)
  have r27 : mix (a 18) (a 33) (a 34) := by
    simpa only [Fin.val_mk, show idx 27 0 = 18 by decide, show idx 27 1 = 33 by decide, show idx 27 2 = 34 by decide] using (getMix a H ⟨27,by decide⟩)
  have r28 : mix (a 35) (a 20) (a 8) := by
    simpa only [Fin.val_mk, show idx 28 0 = 35 by decide, show idx 28 1 = 20 by decide, show idx 28 2 = 8 by decide] using (getMix a H ⟨28,by decide⟩)
  have r29 : mix (a 3) (a 1) (a 27) := by
    simpa only [Fin.val_mk, show idx 29 0 = 3 by decide, show idx 29 1 = 1 by decide, show idx 29 2 = 27 by decide] using (getMix a H ⟨29,by decide⟩)
  have r30 : mix (a 13) (a 32) (a 9) := by
    simpa only [Fin.val_mk, show idx 30 0 = 13 by decide, show idx 30 1 = 32 by decide, show idx 30 2 = 9 by decide] using (getMix a H ⟨30,by decide⟩)
  have r31 : mix (a 3) (a 24) (a 6) := by
    simpa only [Fin.val_mk, show idx 31 0 = 3 by decide, show idx 31 1 = 24 by decide, show idx 31 2 = 6 by decide] using (getMix a H ⟨31,by decide⟩)
  have r32 : mix (a 21) (a 7) (a 34) := by
    simpa only [Fin.val_mk, show idx 32 0 = 21 by decide, show idx 32 1 = 7 by decide, show idx 32 2 = 34 by decide] using (getMix a H ⟨32,by decide⟩)
  have r33 : mix (a 16) (a 23) (a 35) := by
    simpa only [Fin.val_mk, show idx 33 0 = 16 by decide, show idx 33 1 = 23 by decide, show idx 33 2 = 35 by decide] using (getMix a H ⟨33,by decide⟩)
  have r34 : mix (a 16) (a 29) (a 33) := by
    simpa only [Fin.val_mk, show idx 34 0 = 16 by decide, show idx 34 1 = 29 by decide, show idx 34 2 = 33 by decide] using (getMix a H ⟨34,by decide⟩)
  have r35 : mix (a 13) (a 30) (a 12) := by
    simpa only [Fin.val_mk, show idx 35 0 = 13 by decide, show idx 35 1 = 30 by decide, show idx 35 2 = 12 by decide] using (getMix a H ⟨35,by decide⟩)
  refine splitBool (a 1) (fun h1 => ?_) (fun h1 => ?_)
  ·
    refine splitBool (a 9) (fun h9 => ?_) (fun h9 => ?_)
    ·
      have h10 : a 10 = true := forceThird r4 h9 h1
      refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
      ·
        have h2 : a 2 = true := forceThird r10 h16 h9
        have h26 : a 26 = true := forceFirst r16 h16 h1
        have h7 : a 7 = false := forceThird r17 h26 h2
        have h8 : a 8 = true := forceThird r3 h1 h7
        have h19 : a 19 = false := forceFirst r13 h2 h8
        refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
        ·
          have h18 : a 18 = true := forceFirst r9 h19 h20
          have h22 : a 22 = true := forceThird r23 h1 h20
          have h21 : a 21 = false := forceSecond r11 h18 h22
          have h29 : a 29 = false := forceSecond r21 h18 h22
          have h34 : a 34 = true := forceThird r32 h21 h7
          have h33 : a 33 = false := forceSecond r27 h18 h34
          exact monochrome r34 h16 h29 h33
        ·
          have h23 : a 23 = false := forceSecond r12 h2 h20
          have h35 : a 35 = false := forceFirst r28 h20 h8
          exact monochrome r33 h16 h23 h35
      ·
        have h28 : a 28 = false := forceThird r20 h16 h10
        have h17 : a 17 = true := forceSecond r19 h9 h28
        have h11 : a 11 = false := forceSecond r8 h16 h17
        have h12 : a 12 = true := forceThird r5 h9 h11
        have h15 : a 15 = true := forceFirst r7 h1 h11
        have h25 : a 25 = false := forceSecond r15 h15 h12
        have h30 : a 30 = true := forceFirst r22 h25 h28
        have h31 : a 31 = true := forceSecond r24 h11 h28
        have h13 : a 13 = false := forceFirst r35 h30 h12
        have h14 : a 14 = true := forceThird r6 h13 h1
        have h32 : a 32 = false := forceFirst r25 h14 h31
        exact monochrome r30 h13 h32 h9
    ·
      refine splitBool (a 2) (fun h2 => ?_) (fun h2 => ?_)
      ·
        have h0 : a 0 = true := forceFirst r0 h1 h2
        refine splitBool (a 11) (fun h11 => ?_) (fun h11 => ?_)
        ·
          have h15 : a 15 = true := forceFirst r7 h1 h11
          refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
          ·
            have h17 : a 17 = true := forceThird r8 h16 h11
            have h26 : a 26 = true := forceFirst r16 h16 h1
            have h28 : a 28 = false := forceThird r19 h9 h17
            have h10 : a 10 = true := forceSecond r20 h16 h28
            have h31 : a 31 = true := forceSecond r24 h11 h28
            refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
            ·
              have h23 : a 23 = true := forceSecond r12 h2 h20
              have h22 : a 22 = true := forceThird r23 h1 h20
              refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
              ·
                have h19 : a 19 = true := forceSecond r9 h18 h20
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h27 : a 27 = true := forceThird r29 h3 h1
                  have h6 : a 6 = false := forceThird r18 h9 h27
                  have h5 : a 5 = true := forceSecond r2 h1 h6
                  have h24 : a 24 = false := forceSecond r14 h9 h5
                  have h4 : a 4 = true := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
                ·
                  have h4 : a 4 = false := forceThird r1 h0 h3
                  have h24 : a 24 = true := forceFirst r26 h2 h4
                  have h5 : a 5 = false := forceThird r14 h9 h24
                  have h6 : a 6 = true := forceThird r2 h1 h5
                  have h27 : a 27 = false := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
              ·
                have h21 : a 21 = false := forceSecond r11 h18 h22
                have h29 : a 29 = false := forceSecond r21 h18 h22
                have h33 : a 33 = true := forceThird r34 h16 h29
                have h34 : a 34 = false := forceThird r27 h18 h33
                have h7 : a 7 = true := forceSecond r32 h21 h34
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h27 : a 27 = true := forceThird r29 h3 h1
                  have h6 : a 6 = false := forceThird r18 h9 h27
                  have h5 : a 5 = true := forceSecond r2 h1 h6
                  have h24 : a 24 = false := forceSecond r14 h9 h5
                  have h4 : a 4 = true := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
                ·
                  have h4 : a 4 = false := forceThird r1 h0 h3
                  have h24 : a 24 = true := forceFirst r26 h2 h4
                  have h5 : a 5 = false := forceThird r14 h9 h24
                  have h6 : a 6 = true := forceThird r2 h1 h5
                  have h27 : a 27 = false := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
            ·
              refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
              ·
                have h7 : a 7 = true := forceSecond r3 h1 h8
                have h19 : a 19 = true := forceFirst r13 h2 h8
                have h18 : a 18 = false := forceFirst r9 h19 h20
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h27 : a 27 = true := forceThird r29 h3 h1
                  have h6 : a 6 = false := forceThird r18 h9 h27
                  have h5 : a 5 = true := forceSecond r2 h1 h6
                  have h24 : a 24 = false := forceSecond r14 h9 h5
                  have h4 : a 4 = true := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
                ·
                  have h4 : a 4 = false := forceThird r1 h0 h3
                  have h24 : a 24 = true := forceFirst r26 h2 h4
                  have h5 : a 5 = false := forceThird r14 h9 h24
                  have h6 : a 6 = true := forceThird r2 h1 h5
                  have h27 : a 27 = false := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
              ·
                have h35 : a 35 = false := forceFirst r28 h20 h8
                have h23 : a 23 = true := forceSecond r33 h16 h35
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h27 : a 27 = true := forceThird r29 h3 h1
                  have h6 : a 6 = false := forceThird r18 h9 h27
                  have h5 : a 5 = true := forceSecond r2 h1 h6
                  have h24 : a 24 = false := forceSecond r14 h9 h5
                  have h4 : a 4 = true := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
                ·
                  have h4 : a 4 = false := forceThird r1 h0 h3
                  have h24 : a 24 = true := forceFirst r26 h2 h4
                  have h5 : a 5 = false := forceThird r14 h9 h24
                  have h6 : a 6 = true := forceThird r2 h1 h5
                  have h27 : a 27 = false := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
          ·
            refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
            ·
              have h31 : a 31 = true := forceSecond r24 h11 h28
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                have h23 : a 23 = true := forceSecond r12 h2 h20
                have h22 : a 22 = true := forceThird r23 h1 h20
                have h35 : a 35 = false := forceThird r33 h16 h23
                have h8 : a 8 = true := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h19 : a 19 = true := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h21 : a 21 = false := forceSecond r11 h18 h22
                  have h29 : a 29 = false := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h7 : a 7 = true := forceSecond r3 h1 h8
                  have h19 : a 19 = true := forceFirst r13 h2 h8
                  have h18 : a 18 = false := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h35 : a 35 = false := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
            ·
              have h17 : a 17 = false := forceSecond r19 h9 h28
              have h10 : a 10 = false := forceSecond r20 h16 h28
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                have h23 : a 23 = true := forceSecond r12 h2 h20
                have h22 : a 22 = true := forceThird r23 h1 h20
                have h35 : a 35 = false := forceThird r33 h16 h23
                have h8 : a 8 = true := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h19 : a 19 = true := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h21 : a 21 = false := forceSecond r11 h18 h22
                  have h29 : a 29 = false := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h7 : a 7 = true := forceSecond r3 h1 h8
                  have h19 : a 19 = true := forceFirst r13 h2 h8
                  have h18 : a 18 = false := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h35 : a 35 = false := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
        ·
          have h12 : a 12 = false := forceThird r5 h9 h11
          refine splitBool (a 13) (fun h13 => ?_) (fun h13 => ?_)
          ·
            have h14 : a 14 = true := forceThird r6 h13 h1
            have h30 : a 30 = true := forceSecond r35 h13 h12
            refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
            ·
              refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
              ·
                have h26 : a 26 = true := forceFirst r16 h16 h1
                have h10 : a 10 = true := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    have h33 : a 33 = true := forceThird r34 h16 h29
                    have h34 : a 34 = false := forceThird r27 h18 h33
                    have h7 : a 7 = true := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    have h23 : a 23 = true := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
              ·
                have h17 : a 17 = false := forceThird r8 h16 h11
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  have h35 : a 35 = false := forceThird r33 h16 h23
                  have h8 : a 8 = true := forceThird r28 h35 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
            ·
              have h17 : a 17 = false := forceSecond r19 h9 h28
              have h25 : a 25 = false := forceSecond r22 h30 h28
              have h15 : a 15 = true := forceFirst r15 h25 h12
              have h31 : a 31 = false := forceSecond r24 h11 h28
              refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
              ·
                have h26 : a 26 = true := forceFirst r16 h16 h1
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    have h33 : a 33 = true := forceThird r34 h16 h29
                    have h34 : a 34 = false := forceThird r27 h18 h33
                    have h7 : a 7 = true := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    have h23 : a 23 = true := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
              ·
                have h10 : a 10 = false := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  have h35 : a 35 = false := forceThird r33 h16 h23
                  have h8 : a 8 = true := forceThird r28 h35 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
          ·
            have h32 : a 32 = false := forceSecond r30 h13 h9
            refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
            ·
              have h26 : a 26 = true := forceFirst r16 h16 h1
              refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
              ·
                have h10 : a 10 = true := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    have h33 : a 33 = true := forceThird r34 h16 h29
                    have h34 : a 34 = false := forceThird r27 h18 h33
                    have h7 : a 7 = true := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    have h23 : a 23 = true := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
              ·
                have h17 : a 17 = false := forceSecond r19 h9 h28
                have h31 : a 31 = false := forceSecond r24 h11 h28
                have h14 : a 14 = true := forceSecond r25 h32 h31
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  have h23 : a 23 = true := forceSecond r12 h2 h20
                  have h22 : a 22 = true := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h19 : a 19 = true := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h21 : a 21 = false := forceSecond r11 h18 h22
                    have h29 : a 29 = false := forceSecond r21 h18 h22
                    have h33 : a 33 = true := forceThird r34 h16 h29
                    have h34 : a 34 = false := forceThird r27 h18 h33
                    have h7 : a 7 = true := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h7 : a 7 = true := forceSecond r3 h1 h8
                    have h19 : a 19 = true := forceFirst r13 h2 h8
                    have h18 : a 18 = false := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h35 : a 35 = false := forceFirst r28 h20 h8
                    have h23 : a 23 = true := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h27 : a 27 = true := forceThird r29 h3 h1
                      have h6 : a 6 = false := forceThird r18 h9 h27
                      have h5 : a 5 = true := forceSecond r2 h1 h6
                      have h24 : a 24 = false := forceSecond r14 h9 h5
                      have h4 : a 4 = true := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h4 : a 4 = false := forceThird r1 h0 h3
                      have h24 : a 24 = true := forceFirst r26 h2 h4
                      have h5 : a 5 = false := forceThird r14 h9 h24
                      have h6 : a 6 = true := forceThird r2 h1 h5
                      have h27 : a 27 = false := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
            ·
              have h17 : a 17 = false := forceThird r8 h16 h11
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                have h23 : a 23 = true := forceSecond r12 h2 h20
                have h22 : a 22 = true := forceThird r23 h1 h20
                have h35 : a 35 = false := forceThird r33 h16 h23
                have h8 : a 8 = true := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h19 : a 19 = true := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h21 : a 21 = false := forceSecond r11 h18 h22
                  have h29 : a 29 = false := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h7 : a 7 = true := forceSecond r3 h1 h8
                  have h19 : a 19 = true := forceFirst r13 h2 h8
                  have h18 : a 18 = false := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                ·
                  have h35 : a 35 = false := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h27 : a 27 = true := forceThird r29 h3 h1
                    have h6 : a 6 = false := forceThird r18 h9 h27
                    have h5 : a 5 = true := forceSecond r2 h1 h6
                    have h24 : a 24 = false := forceSecond r14 h9 h5
                    have h4 : a 4 = true := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h4 : a 4 = false := forceThird r1 h0 h3
                    have h24 : a 24 = true := forceFirst r26 h2 h4
                    have h5 : a 5 = false := forceThird r14 h9 h24
                    have h6 : a 6 = true := forceThird r2 h1 h5
                    have h27 : a 27 = false := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
      ·
        have h16 : a 16 = false := forceFirst r10 h9 h2
        have h26 : a 26 = true := forceFirst r16 h16 h1
        have h7 : a 7 = false := forceThird r17 h26 h2
        have h8 : a 8 = true := forceThird r3 h1 h7
        have h19 : a 19 = false := forceFirst r13 h2 h8
        refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
        ·
          have h18 : a 18 = true := forceFirst r9 h19 h20
          have h22 : a 22 = true := forceThird r23 h1 h20
          have h21 : a 21 = false := forceSecond r11 h18 h22
          have h29 : a 29 = false := forceSecond r21 h18 h22
          have h34 : a 34 = true := forceThird r32 h21 h7
          have h33 : a 33 = false := forceSecond r27 h18 h34
          exact monochrome r34 h16 h29 h33
        ·
          have h23 : a 23 = false := forceSecond r12 h2 h20
          have h35 : a 35 = false := forceFirst r28 h20 h8
          exact monochrome r33 h16 h23 h35
  ·
    refine splitBool (a 9) (fun h9 => ?_) (fun h9 => ?_)
    ·
      refine splitBool (a 2) (fun h2 => ?_) (fun h2 => ?_)
      ·
        have h16 : a 16 = true := forceFirst r10 h9 h2
        have h26 : a 26 = false := forceFirst r16 h16 h1
        have h7 : a 7 = true := forceThird r17 h26 h2
        have h8 : a 8 = false := forceThird r3 h1 h7
        have h19 : a 19 = true := forceFirst r13 h2 h8
        refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
        ·
          have h23 : a 23 = true := forceSecond r12 h2 h20
          have h35 : a 35 = true := forceFirst r28 h20 h8
          exact monochrome r33 h16 h23 h35
        ·
          have h18 : a 18 = false := forceFirst r9 h19 h20
          have h22 : a 22 = false := forceThird r23 h1 h20
          have h21 : a 21 = true := forceSecond r11 h18 h22
          have h29 : a 29 = true := forceSecond r21 h18 h22
          have h34 : a 34 = false := forceThird r32 h21 h7
          have h33 : a 33 = true := forceSecond r27 h18 h34
          exact monochrome r34 h16 h29 h33
      ·
        have h0 : a 0 = false := forceFirst r0 h1 h2
        refine splitBool (a 11) (fun h11 => ?_) (fun h11 => ?_)
        ·
          have h12 : a 12 = true := forceThird r5 h9 h11
          refine splitBool (a 13) (fun h13 => ?_) (fun h13 => ?_)
          ·
            have h32 : a 32 = true := forceSecond r30 h13 h9
            refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
            ·
              have h17 : a 17 = true := forceThird r8 h16 h11
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h35 : a 35 = true := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h7 : a 7 = false := forceSecond r3 h1 h8
                  have h19 : a 19 = false := forceFirst r13 h2 h8
                  have h18 : a 18 = true := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
              ·
                have h23 : a 23 = false := forceSecond r12 h2 h20
                have h22 : a 22 = false := forceThird r23 h1 h20
                have h35 : a 35 = true := forceThird r33 h16 h23
                have h8 : a 8 = false := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h21 : a 21 = true := forceSecond r11 h18 h22
                  have h29 : a 29 = true := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h19 : a 19 = false := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
            ·
              have h26 : a 26 = false := forceFirst r16 h16 h1
              refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
              ·
                have h17 : a 17 = true := forceSecond r19 h9 h28
                have h31 : a 31 = true := forceSecond r24 h11 h28
                have h14 : a 14 = false := forceSecond r25 h32 h31
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    have h23 : a 23 = false := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    have h33 : a 33 = false := forceThird r34 h16 h29
                    have h34 : a 34 = true := forceThird r27 h18 h33
                    have h7 : a 7 = false := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
              ·
                have h10 : a 10 = false := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    have h23 : a 23 = false := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    have h33 : a 33 = false := forceThird r34 h16 h29
                    have h34 : a 34 = true := forceThird r27 h18 h33
                    have h7 : a 7 = false := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
          ·
            have h14 : a 14 = false := forceThird r6 h13 h1
            have h30 : a 30 = false := forceSecond r35 h13 h12
            refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
            ·
              have h17 : a 17 = true := forceSecond r19 h9 h28
              have h25 : a 25 = true := forceSecond r22 h30 h28
              have h15 : a 15 = false := forceFirst r15 h25 h12
              have h31 : a 31 = true := forceSecond r24 h11 h28
              refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
              ·
                have h10 : a 10 = true := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  have h35 : a 35 = true := forceThird r33 h16 h23
                  have h8 : a 8 = false := forceThird r28 h35 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
              ·
                have h26 : a 26 = false := forceFirst r16 h16 h1
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    have h23 : a 23 = false := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    have h33 : a 33 = false := forceThird r34 h16 h29
                    have h34 : a 34 = true := forceThird r27 h18 h33
                    have h7 : a 7 = false := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
            ·
              refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
              ·
                have h17 : a 17 = true := forceThird r8 h16 h11
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  have h35 : a 35 = true := forceThird r33 h16 h23
                  have h8 : a 8 = false := forceThird r28 h35 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
              ·
                have h26 : a 26 = false := forceFirst r16 h16 h1
                have h10 : a 10 = false := forceSecond r20 h16 h28
                refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
                ·
                  refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                  ·
                    have h35 : a 35 = true := forceFirst r28 h20 h8
                    have h23 : a 23 = false := forceSecond r33 h16 h35
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h7 : a 7 = false := forceSecond r3 h1 h8
                    have h19 : a 19 = false := forceFirst r13 h2 h8
                    have h18 : a 18 = true := forceFirst r9 h19 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                ·
                  have h23 : a 23 = false := forceSecond r12 h2 h20
                  have h22 : a 22 = false := forceThird r23 h1 h20
                  refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                  ·
                    have h21 : a 21 = true := forceSecond r11 h18 h22
                    have h29 : a 29 = true := forceSecond r21 h18 h22
                    have h33 : a 33 = false := forceThird r34 h16 h29
                    have h34 : a 34 = true := forceThird r27 h18 h33
                    have h7 : a 7 = false := forceSecond r32 h21 h34
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
                  ·
                    have h19 : a 19 = false := forceSecond r9 h18 h20
                    refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                    ·
                      have h4 : a 4 = true := forceThird r1 h0 h3
                      have h24 : a 24 = false := forceFirst r26 h2 h4
                      have h5 : a 5 = true := forceThird r14 h9 h24
                      have h6 : a 6 = false := forceThird r2 h1 h5
                      have h27 : a 27 = true := forceSecond r18 h9 h6
                      exact monochrome r31 h3 h24 h6
                    ·
                      have h27 : a 27 = false := forceThird r29 h3 h1
                      have h6 : a 6 = true := forceThird r18 h9 h27
                      have h5 : a 5 = false := forceSecond r2 h1 h6
                      have h24 : a 24 = true := forceSecond r14 h9 h5
                      have h4 : a 4 = false := forceThird r26 h24 h2
                      exact monochrome r31 h3 h24 h6
        ·
          have h15 : a 15 = false := forceFirst r7 h1 h11
          refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
          ·
            refine splitBool (a 28) (fun h28 => ?_) (fun h28 => ?_)
            ·
              have h17 : a 17 = true := forceSecond r19 h9 h28
              have h10 : a 10 = true := forceSecond r20 h16 h28
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h35 : a 35 = true := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h7 : a 7 = false := forceSecond r3 h1 h8
                  have h19 : a 19 = false := forceFirst r13 h2 h8
                  have h18 : a 18 = true := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
              ·
                have h23 : a 23 = false := forceSecond r12 h2 h20
                have h22 : a 22 = false := forceThird r23 h1 h20
                have h35 : a 35 = true := forceThird r33 h16 h23
                have h8 : a 8 = false := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h21 : a 21 = true := forceSecond r11 h18 h22
                  have h29 : a 29 = true := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h19 : a 19 = false := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
            ·
              have h31 : a 31 = false := forceSecond r24 h11 h28
              refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
              ·
                refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
                ·
                  have h35 : a 35 = true := forceFirst r28 h20 h8
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h7 : a 7 = false := forceSecond r3 h1 h8
                  have h19 : a 19 = false := forceFirst r13 h2 h8
                  have h18 : a 18 = true := forceFirst r9 h19 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
              ·
                have h23 : a 23 = false := forceSecond r12 h2 h20
                have h22 : a 22 = false := forceThird r23 h1 h20
                have h35 : a 35 = true := forceThird r33 h16 h23
                have h8 : a 8 = false := forceThird r28 h35 h20
                refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
                ·
                  have h21 : a 21 = true := forceSecond r11 h18 h22
                  have h29 : a 29 = true := forceSecond r21 h18 h22
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
                ·
                  have h19 : a 19 = false := forceSecond r9 h18 h20
                  refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                  ·
                    have h4 : a 4 = true := forceThird r1 h0 h3
                    have h24 : a 24 = false := forceFirst r26 h2 h4
                    have h5 : a 5 = true := forceThird r14 h9 h24
                    have h6 : a 6 = false := forceThird r2 h1 h5
                    have h27 : a 27 = true := forceSecond r18 h9 h6
                    exact monochrome r31 h3 h24 h6
                  ·
                    have h27 : a 27 = false := forceThird r29 h3 h1
                    have h6 : a 6 = true := forceThird r18 h9 h27
                    have h5 : a 5 = false := forceSecond r2 h1 h6
                    have h24 : a 24 = true := forceSecond r14 h9 h5
                    have h4 : a 4 = false := forceThird r26 h24 h2
                    exact monochrome r31 h3 h24 h6
          ·
            have h17 : a 17 = false := forceThird r8 h16 h11
            have h26 : a 26 = false := forceFirst r16 h16 h1
            have h28 : a 28 = true := forceThird r19 h9 h17
            have h10 : a 10 = false := forceSecond r20 h16 h28
            have h31 : a 31 = false := forceSecond r24 h11 h28
            refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
            ·
              refine splitBool (a 8) (fun h8 => ?_) (fun h8 => ?_)
              ·
                have h35 : a 35 = true := forceFirst r28 h20 h8
                have h23 : a 23 = false := forceSecond r33 h16 h35
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h4 : a 4 = true := forceThird r1 h0 h3
                  have h24 : a 24 = false := forceFirst r26 h2 h4
                  have h5 : a 5 = true := forceThird r14 h9 h24
                  have h6 : a 6 = false := forceThird r2 h1 h5
                  have h27 : a 27 = true := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
                ·
                  have h27 : a 27 = false := forceThird r29 h3 h1
                  have h6 : a 6 = true := forceThird r18 h9 h27
                  have h5 : a 5 = false := forceSecond r2 h1 h6
                  have h24 : a 24 = true := forceSecond r14 h9 h5
                  have h4 : a 4 = false := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
              ·
                have h7 : a 7 = false := forceSecond r3 h1 h8
                have h19 : a 19 = false := forceFirst r13 h2 h8
                have h18 : a 18 = true := forceFirst r9 h19 h20
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h4 : a 4 = true := forceThird r1 h0 h3
                  have h24 : a 24 = false := forceFirst r26 h2 h4
                  have h5 : a 5 = true := forceThird r14 h9 h24
                  have h6 : a 6 = false := forceThird r2 h1 h5
                  have h27 : a 27 = true := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
                ·
                  have h27 : a 27 = false := forceThird r29 h3 h1
                  have h6 : a 6 = true := forceThird r18 h9 h27
                  have h5 : a 5 = false := forceSecond r2 h1 h6
                  have h24 : a 24 = true := forceSecond r14 h9 h5
                  have h4 : a 4 = false := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
            ·
              have h23 : a 23 = false := forceSecond r12 h2 h20
              have h22 : a 22 = false := forceThird r23 h1 h20
              refine splitBool (a 18) (fun h18 => ?_) (fun h18 => ?_)
              ·
                have h21 : a 21 = true := forceSecond r11 h18 h22
                have h29 : a 29 = true := forceSecond r21 h18 h22
                have h33 : a 33 = false := forceThird r34 h16 h29
                have h34 : a 34 = true := forceThird r27 h18 h33
                have h7 : a 7 = false := forceSecond r32 h21 h34
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h4 : a 4 = true := forceThird r1 h0 h3
                  have h24 : a 24 = false := forceFirst r26 h2 h4
                  have h5 : a 5 = true := forceThird r14 h9 h24
                  have h6 : a 6 = false := forceThird r2 h1 h5
                  have h27 : a 27 = true := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
                ·
                  have h27 : a 27 = false := forceThird r29 h3 h1
                  have h6 : a 6 = true := forceThird r18 h9 h27
                  have h5 : a 5 = false := forceSecond r2 h1 h6
                  have h24 : a 24 = true := forceSecond r14 h9 h5
                  have h4 : a 4 = false := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
              ·
                have h19 : a 19 = false := forceSecond r9 h18 h20
                refine splitBool (a 3) (fun h3 => ?_) (fun h3 => ?_)
                ·
                  have h4 : a 4 = true := forceThird r1 h0 h3
                  have h24 : a 24 = false := forceFirst r26 h2 h4
                  have h5 : a 5 = true := forceThird r14 h9 h24
                  have h6 : a 6 = false := forceThird r2 h1 h5
                  have h27 : a 27 = true := forceSecond r18 h9 h6
                  exact monochrome r31 h3 h24 h6
                ·
                  have h27 : a 27 = false := forceThird r29 h3 h1
                  have h6 : a 6 = true := forceThird r18 h9 h27
                  have h5 : a 5 = false := forceSecond r2 h1 h6
                  have h24 : a 24 = true := forceSecond r14 h9 h5
                  have h4 : a 4 = false := forceThird r26 h24 h2
                  exact monochrome r31 h3 h24 h6
    ·
      have h10 : a 10 = false := forceThird r4 h9 h1
      refine splitBool (a 16) (fun h16 => ?_) (fun h16 => ?_)
      ·
        have h28 : a 28 = true := forceThird r20 h16 h10
        have h17 : a 17 = false := forceSecond r19 h9 h28
        have h11 : a 11 = true := forceSecond r8 h16 h17
        have h12 : a 12 = false := forceThird r5 h9 h11
        have h15 : a 15 = false := forceFirst r7 h1 h11
        have h25 : a 25 = true := forceSecond r15 h15 h12
        have h30 : a 30 = false := forceFirst r22 h25 h28
        have h31 : a 31 = false := forceSecond r24 h11 h28
        have h13 : a 13 = true := forceFirst r35 h30 h12
        have h14 : a 14 = false := forceThird r6 h13 h1
        have h32 : a 32 = true := forceFirst r25 h14 h31
        exact monochrome r30 h13 h32 h9
      ·
        have h2 : a 2 = false := forceThird r10 h16 h9
        have h26 : a 26 = false := forceFirst r16 h16 h1
        have h7 : a 7 = true := forceThird r17 h26 h2
        have h8 : a 8 = false := forceThird r3 h1 h7
        have h19 : a 19 = true := forceFirst r13 h2 h8
        refine splitBool (a 20) (fun h20 => ?_) (fun h20 => ?_)
        ·
          have h23 : a 23 = true := forceSecond r12 h2 h20
          have h35 : a 35 = true := forceFirst r28 h20 h8
          exact monochrome r33 h16 h23 h35
        ·
          have h18 : a 18 = false := forceFirst r9 h19 h20
          have h22 : a 22 = false := forceThird r23 h1 h20
          have h21 : a 21 = true := forceSecond r11 h18 h22
          have h29 : a 29 = true := forceSecond r21 h18 h22
          have h34 : a 34 = false := forceThird r32 h21 h7
          have h33 : a 33 = true := forceSecond r27 h18 h34
          exact monochrome r34 h16 h29 h33

private theorem bounded : ∀ (c : Fin 36) (p : Fin 3), idx c.val p.val < 36 := by decide

private theorem used : ∀ v : Fin 36, let w := occurrence v.val
    w.1 < 36 ∧ w.2 < 3 ∧ idx w.1 w.2 = v.val := by decide

private theorem folds : ∀ c : Fin 36, source c.val < original.length ∧
    (row c.val).map img = original.getD (source c.val) [] := by decide

private def readMask (c i : ℕ) : Bool := (witness c).testBit i
private def test (a : ℕ → Bool) (c : ℕ) : Bool :=
    (value a c 0 != value a c 1) || (value a c 1 != value a c 2)

set_option maxRecDepth 16000 in
private theorem deletionTable : ∀ c d : Fin 36, d.val ≠ c.val → test (readMask c.val) d.val = true := by
  decide

private theorem deletion (c : ℕ) (hc : c < cp.length) :
    ∃ a : ℕ → Bool, ∀ d < cp.length, d ≠ c → nae a d := by
  refine ⟨readMask c, ?_⟩
  intro d hd hdc
  have h := deletionTable ⟨c,hc⟩ ⟨d,hd⟩ hdc
  have hlen := row_three ⟨d,hd⟩
  change (row d).length = 3 at hlen
  unfold test at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ⟨0,by omega,1,by omega,bne_iff_ne.mp h⟩
  · exact ⟨1,by omega,2,by omega,bne_iff_ne.mp h⟩

end PEqualNP.Outside.L_lib_25867_aux

open PEqualNP.Outside.L_lib_25867_aux in
theorem PEqualNP.Outside.L_lib_25867 : (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 44) := by
  intro Cl hCl
  subst Cl
  dsimp only
  refine ⟨cp, f, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, by decide⟩
  · intro c hc p hp
    have hlen := row_three ⟨c,hc⟩
    change (row c).length = 3 at hlen
    change p < (row c).length at hp
    exact bounded ⟨c,hc⟩ ⟨p,by omega⟩
  · intro v hv
    obtain ⟨hc,hp,he⟩ := used ⟨v,hv⟩
    have hlen := row_three ⟨(occurrence v).1,hc⟩
    change (row (occurrence v).1).length = 3 at hlen
    refine ⟨(occurrence v).1, hc, (occurrence v).2, ?_, he⟩
    change (occurrence v).2 < (row (occurrence v).1).length
    rw [hlen]
    exact hp
  · rintro ⟨a,ha⟩
    exact refute a ha
  · exact deletion
  · intro c hc
    exact ⟨source c,folds ⟨c,hc⟩⟩
