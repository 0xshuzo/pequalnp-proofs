import PEqualNP.Defs
namespace Patches9743
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
abbrev V := Fin 42
def masks : Array Nat := #[2474236706816, 550433193984, 1100866387968, 2201732775936, 5421137920, 10842275840, 21684551680, 43369103360, 86738206720, 173476413440, 346952826880, 693905653760, 1387811307520, 2775622615040, 1153200816128, 2306401632256, 214758850560, 429517701120, 859035402240, 1718070804480, 3436141608960, 81938, 163878, 327756, 655512, 1311024, 524897, 1049794, 2437, 4874, 9748, 19496, 38992, 77984, 155968, 311936, 623872, 1247744, 398337, 796674, 1593348, 1089545]
def graph (u v : V) := (masks[u.val]!).testBit v.val
def onPair (s : Nat) (u v : V) := s.testBit u.val || s.testBit v.val
def cross (s t : Nat) (u v : V) := onPair s u v && onPair t u v
def wrongFive (u v : V) := cross 0x10c84200001 0x4000 u v
def fixedFive (u v : V) := cross 0x10c80200000 0x4000 u v
def leftCross (u v : V) := cross 0x24014000000 1 u v
def rightCross (u v : V) := cross 0x80261 0x4000000 u v
def wrongDouble (u v : V) := cross 0x24014000000 0x80261 u v
theorem small (u v : V) (e : graph u v = true) :
    wrongFive u v = fixedFive u v := by
  have allRows : ∀ i j : V, graph i j = true → wrongFive i j = fixedFive i j := by decide +kernel
  exact allRows _ _ e
theorem double (u v : V) (e : graph u v = true) :
    wrongDouble u v = (leftCross u v || rightCross u v) := by
  have allRows : ∀ i j : V, graph i j = true → wrongDouble i j = (leftCross i j || rightCross i j) := by decide +kernel
  exact allRows _ _ e
theorem valid : ∀ i j : V, (fixedFive i j || leftCross i j || rightCross i j) = true →
    graph i j = true := by decide +kernel
-- Truth on an arbitrary larger assignment follows from existence of a selected
-- endpoint on each shore and the pointwise edge condition on those two endpoints.
def activated (s : Nat) (x : V → Bool) := ∃ v : V,s.testBit v.val = true ∧ x v = true
theorem global_safe (s t : Nat)
    (clean : ∀ u v : V, cross s t u v = true → graph u v = true) (x : V → Bool)
    (a : activated s x) (b : activated t x) :
    ∃ u v : V, graph u v = true ∧ x u = true ∧ x v = true := by
  obtain ⟨u,hu,xu⟩ := a
  obtain ⟨v,hv,xv⟩ := b
  exact ⟨u,v,clean _ _ (by simp [cross,onPair,hu,hv]),xu,xv⟩
end Patches9743
