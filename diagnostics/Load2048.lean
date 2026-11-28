import PEqualNP.Defs
namespace PEqualNP.Outside.Overlap9829
abbrev P := Fin 13
def select (s j : Nat) : Nat := if s.testBit j then 1 else 0
def width (s : Nat) : Nat := select s 0 + select s 1 + select s 2 + select s 3 + select s 4 + select s 5 + select s 6 + select s 7 + select s 8 + select s 9 + select s 10
def degree (s : Nat) : P → Nat := ![select s 2 + select s 8 + select s 10,select s 3 + select s 9,select s 0 + select s 4 + select s 10,select s 0 + select s 1 + select s 5,select s 1 + select s 2 + select s 6,select s 0 + select s 2 + select s 3 + select s 7,select s 1 + select s 3 + select s 4 + select s 8,select s 2 + select s 4 + select s 5 + select s 9,select s 3 + select s 5 + select s 6 + select s 10,select s 4 + select s 6 + select s 7,select s 5 + select s 7 + select s 8,select s 0 + select s 6 + select s 8 + select s 9,select s 1 + select s 7 + select s 9 + select s 10]
def excess (s : Nat) : Nat := (degree s 0 - 2) + (degree s 1 - 2) + (degree s 2 - 2) + (degree s 3 - 2) + (degree s 4 - 2) + (degree s 5 - 2) + (degree s 6 - 2) + (degree s 7 - 2) + (degree s 8 - 2) + (degree s 9 - 2) + (degree s 10 - 2) + (degree s 11 - 2) + (degree s 12 - 2)
def test (s : Nat) : Bool :=
  decide ((width s ≤ 1 → excess s = 0) ∧ (2 ≤ width s → excess s + 4 ≤ 2 * width s))
def page (q : Nat) : Bool := (List.range 32).all (fun j => test (32*q+j))
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000 in
private theorem g0 : page 0 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g1 : page 1 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g2 : page 2 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g3 : page 3 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g4 : page 4 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g5 : page 5 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g6 : page 6 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g7 : page 7 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g8 : page 8 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g9 : page 9 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g10 : page 10 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g11 : page 11 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g12 : page 12 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g13 : page 13 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g14 : page 14 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g15 : page 15 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g16 : page 16 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g17 : page 17 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g18 : page 18 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g19 : page 19 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g20 : page 20 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g21 : page 21 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g22 : page 22 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g23 : page 23 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g24 : page 24 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g25 : page 25 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g26 : page 26 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g27 : page 27 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g28 : page 28 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g29 : page 29 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g30 : page 30 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g31 : page 31 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g32 : page 32 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g33 : page 33 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g34 : page 34 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g35 : page 35 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g36 : page 36 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g37 : page 37 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g38 : page 38 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g39 : page 39 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g40 : page 40 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g41 : page 41 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g42 : page 42 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g43 : page 43 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g44 : page 44 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g45 : page 45 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g46 : page 46 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g47 : page 47 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g48 : page 48 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g49 : page 49 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g50 : page 50 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g51 : page 51 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g52 : page 52 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g53 : page 53 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g54 : page 54 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g55 : page 55 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g56 : page 56 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g57 : page 57 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g58 : page 58 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g59 : page 59 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g60 : page 60 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g61 : page 61 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g62 : page 62 = true := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem g63 : page 63 = true := by decide +kernel
theorem complete (q : Fin 64) : page q = true := by
  fin_cases q
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20
  · exact g21
  · exact g22
  · exact g23
  · exact g24
  · exact g25
  · exact g26
  · exact g27
  · exact g28
  · exact g29
  · exact g30
  · exact g31
  · exact g32
  · exact g33
  · exact g34
  · exact g35
  · exact g36
  · exact g37
  · exact g38
  · exact g39
  · exact g40
  · exact g41
  · exact g42
  · exact g43
  · exact g44
  · exact g45
  · exact g46
  · exact g47
  · exact g48
  · exact g49
  · exact g50
  · exact g51
  · exact g52
  · exact g53
  · exact g54
  · exact g55
  · exact g56
  · exact g57
  · exact g58
  · exact g59
  · exact g60
  · exact g61
  · exact g62
  · exact g63
theorem geometry (s : Nat) (bound : s < 2048) :
    (width s ≤ 1 → excess s = 0) ∧ (2 ≤ width s → excess s + 4 ≤ 2 * width s) := by
  let q : Fin 64 := ⟨s/32, by omega⟩
  have hw : (List.range 32).all (fun j => test (32*(s/32)+j)) = true := complete q
  have ind : s%32 ∈ List.range 32 := List.mem_range.mpr (by omega)
  have done := List.all_eq_true.mp hw (s%32) ind
  change test (32*(s/32) + s%32) = true at done
  rw [Nat.div_add_mod] at done
  exact of_decide_eq_true done
end PEqualNP.Outside.Overlap9829
