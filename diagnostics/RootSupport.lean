import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822_aux.RootSupport

def inc (a b : Nat) : Bool := a &&& b == a
def edges : List Nat := [6, 24, 17, 33, 66, 132, 264, 528, 160, 640, 576, 320, 288]
def covers : List Nat := [973, 946, 915, 907, 884, 822, 815, 747, 636, 621, 500, 498, 469, 467, 252, 250]
def split (T : List Nat) (a b : Nat) : Bool :=
  T.all (fun t => inc t a || inc t b) && T.any (fun t => inc t a) && T.any (fun t => inc t b)
def parents (a : Nat) (p : Fin 11) : Nat :=
  (1023-a) ||| (if p.val = 10 then 0 else 2^p.val)
def scan (q i : Fin 32) (p : Fin 11) : Bool :=
  let a := 32*q.val+i.val
  let b := parents a p
  !(split edges a b || split covers a b)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan0 : ∀ i p, scan 0 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan1 : ∀ i p, scan 1 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan2 : ∀ i p, scan 2 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan3 : ∀ i p, scan 3 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan4 : ∀ i p, scan 4 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan5 : ∀ i p, scan 5 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan6 : ∀ i p, scan 6 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan7 : ∀ i p, scan 7 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan8 : ∀ i p, scan 8 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan9 : ∀ i p, scan 9 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan10 : ∀ i p, scan 10 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan11 : ∀ i p, scan 11 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan12 : ∀ i p, scan 12 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan13 : ∀ i p, scan 13 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan14 : ∀ i p, scan 14 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan15 : ∀ i p, scan 15 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan16 : ∀ i p, scan 16 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan17 : ∀ i p, scan 17 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan18 : ∀ i p, scan 18 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan19 : ∀ i p, scan 19 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan20 : ∀ i p, scan 20 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan21 : ∀ i p, scan 21 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan22 : ∀ i p, scan 22 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan23 : ∀ i p, scan 23 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan24 : ∀ i p, scan 24 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan25 : ∀ i p, scan 25 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan26 : ∀ i p, scan 26 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan27 : ∀ i p, scan 27 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan28 : ∀ i p, scan 28 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan29 : ∀ i p, scan 29 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan30 : ∀ i p, scan 30 i p = true := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem scan31 : ∀ i p, scan 31 i p = true := by decide +kernel
theorem sparse (q i : Fin 32) (p : Fin 11) : scan q i p = true := by
  fin_cases q
  · exact scan0 i p
  · exact scan1 i p
  · exact scan2 i p
  · exact scan3 i p
  · exact scan4 i p
  · exact scan5 i p
  · exact scan6 i p
  · exact scan7 i p
  · exact scan8 i p
  · exact scan9 i p
  · exact scan10 i p
  · exact scan11 i p
  · exact scan12 i p
  · exact scan13 i p
  · exact scan14 i p
  · exact scan15 i p
  · exact scan16 i p
  · exact scan17 i p
  · exact scan18 i p
  · exact scan19 i p
  · exact scan20 i p
  · exact scan21 i p
  · exact scan22 i p
  · exact scan23 i p
  · exact scan24 i p
  · exact scan25 i p
  · exact scan26 i p
  · exact scan27 i p
  · exact scan28 i p
  · exact scan29 i p
  · exact scan30 i p
  · exact scan31 i p

theorem blocked (q i : Fin 32) (p : Fin 11) (T : List Nat) (kind : T = edges ∨ T = covers)
    (legal : split T (32*q.val+i.val) (parents (32*q.val+i.val) p) = true) : False := by
  have hh := sparse q i p
  rcases kind with rfl|rfl <;> simp [scan,legal] at hh

def audit : Bool :=
  (List.finRange 10).all fun a => (List.finRange 10).all fun b =>
    covers.any (fun t => t.testBit a.val && t.testBit b.val)
theorem everyPair : audit = true := by decide +kernel

theorem and_children_full {U V : Nat} (hk : split covers U V = true)
    (a b : Fin 10) (ha : U.testBit a.val = false) (hb : V.testBit b.val = false) : False := by
  have E := everyPair
  simp only [audit,List.all_eq_true] at E
  have E' := E a (by simp) b (by simp)
  obtain ⟨t,ht,hab⟩ := List.any_eq_true.mp E'
  obtain ⟨ta,tb⟩ := Bool.and_eq_true_iff.mp hab
  simp only [split,Bool.and_eq_true,List.all_eq_true] at hk
  have hk' := hk.1.1 t ht
  have transfer (a s : Nat) (k : Nat) (sub : inc a s = true) (h : a.testBit k = true) :
      s.testBit k = true := by
    have e : a &&& s = a := by simpa [inc] using sub
    have z := congrArg (fun w : Nat => w.testBit k) e
    change (a &&& s).testBit k = a.testBit k at z
    simpa [Nat.testBit_and,h] using z
  rcases Bool.or_eq_true_iff.mp hk' with ua|vb
  · have bad := transfer _ _ _ ua ta
    rw [ha] at bad
    cases bad
  · have bad := transfer _ _ _ vb tb
    rw [hb] at bad
    cases bad
end PEqualNP.Outside.L_meta_9822_aux.RootSupport
