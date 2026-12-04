import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.ThreeOutputs

def seeds (b : Nat) := 0 :: ([1,2,4,8] : List Nat).map (fun i => i &&& b)
def targets (b : Nat) := ([11,13,14] : List Nat).map (fun i => i &&& b)
def price : Fin 16 → Nat := ![0,0,0,1,0,1,1,3,0,1,1,3,1,3,3,5]
def complete (t s : List Nat) := t.all (fun x => s.contains x)
def next (mixed : Bool) (s : List Nat) (z : Nat) :=
  !s.contains z && s.any (fun a => s.any (fun b =>
    (z == (a ||| b)) || (mixed && (z == (a &&& b)))))
def search (mixed : Bool) (t : List Nat) : Nat → List Nat → Bool
  | 0, s => complete t s
  | k+1, s => complete t s || (List.range 16).any (fun z =>
    next mixed s z && search mixed t k (z :: s))

inductive Program (mixed : Bool) (t : List Nat) : Nat → List Nat → Prop where
  | done {n s} : complete t s = true → Program mixed t n s
  | gate {n s z} : z < 16 → next mixed s z = true →
      Program mixed t n (z :: s) → Program mixed t (n+1) s

theorem early (mixed : Bool) (t s : List Nat) (n : Nat) (h : complete t s = true) :
    search mixed t n s = true := by
  cases n <;> simp [search,h]

theorem sound {mixed : Bool} {t s : List Nat} {n : Nat}
    (pr : Program mixed t n s) : search mixed t n s = true := by
  induction pr with
  | done h => exact early _ _ _ _ h
  | gate hz step _ ih =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    exact ⟨_,List.mem_range.mpr hz,by simp [step,ih]⟩

set_option maxHeartbeats 2400000 in
theorem finite_prices : ∀ b : Fin 16,
    search false (targets b.val) (price b) (seeds b.val) = true ∧
    (price b > 0 → search true (targets b.val) (price b - 1) (seeds b.val) = false) := by
  decide

theorem no_saving (b : Fin 16) (pos : 0 < price b) :
    ¬ Program true (targets b.val) (price b - 1) (seeds b.val) := by
  intro pr
  have lb := (finite_prices b).2 pos
  rw [sound pr] at lb
  contradiction

end PEqualNP.Outside.L_meta_9743.ThreeOutputs
