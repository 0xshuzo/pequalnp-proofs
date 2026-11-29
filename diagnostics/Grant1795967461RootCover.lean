import PEqualNP.Defs
namespace SignedRoot
abbrev V := Fin 12
abbrev X := V → Bool
def goal (x : X) : Bool := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def row (m : Nat) : X := fun i => m.testBit i.val
def high (r : X) (i : V) : X := fun j => if j=i then true else r j
def misses (a : X → Bool) (i : V) : Prop := ∀ r, a (high r i) = a r
def samples : List Nat := [128, 192, 640, 384, 130, 2064, 136, 132, 64, 576, 320, 1056, 65, 72, 68, 512, 514, 513, 528, 1032, 256, 258, 257, 260, 2, 3, 10, 6, 1, 9, 5, 8, 4]
def good (i j : V) (m : Nat) : Bool := !goal (row m) && goal (high (row m) i) && goal (high (row m) j)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem witnesses : ∀ i j : V, samples.any (good i j) = true := by decide +kernel

theorem cut {a b : X → Bool} (real : ∀ r, (a r && b r) = goal r) :
    (∀ i, ¬ misses a i) ∨ (∀ j, ¬ misses b j) := by
  classical
  by_cases h : ∀ i, ¬ misses a i
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨i,am⟩ := h
    intro j bm
    obtain ⟨m,_,hm⟩ := List.any_eq_true.mp (witnesses i j)
    let r := row m
    have st : (!goal r && goal (high r i) && goal (high r j)) = true := hm
    have v0 : goal r = false := by cases v : goal r <;> simp_all
    have va : goal (high r i) = true := by cases v : goal (high r i) <;> simp_all
    have vb : goal (high r j) = true := by cases v : goal (high r j) <;> simp_all
    have ea := real (high r i)
    have eb := real (high r j)
    have eo := real r
    rw [am r,va] at ea
    rw [bm r,vb] at eb
    rw [v0] at eo
    cases a r <;> cases b r <;> simp_all

theorem care {a b : X → Bool} (real : ∀ r, (a r && b r) = goal r)
    {i : V} (bm : misses b i) (r : X) (on : goal (high r i) = true) :
    a r = goal r := by
  have hb := real (high r i)
  rw [bm r,on] at hb
  have eq := real r
  cases b r <;> simp_all
end SignedRoot
