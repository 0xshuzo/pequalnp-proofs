import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_pcx_179.FourCube

abbrev Mask := BitVec 8
def flat (x : Mask) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 12 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 20 ∨ x = 24 ∨ x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 36 ∨ x = 40 ∨ x = 48 ∨ x = 51 ∨ x = 60 ∨ x = 64 ∨ x = 65 ∨ x = 66 ∨ x = 68 ∨ x = 72 ∨ x = 80 ∨ x = 85 ∨ x = 90 ∨ x = 96 ∨ x = 102 ∨ x = 105 ∨ x = 128 ∨ x = 129 ∨ x = 130 ∨ x = 132 ∨ x = 136 ∨ x = 144 ∨ x = 150 ∨ x = 153 ∨ x = 160 ∨ x = 165 ∨ x = 170 ∨ x = 192 ∨ x = 195 ∨ x = 204 ∨ x = 240 ∨ x = 255
def sub (x y : Mask) : Prop := (x &&& y) = x
def step0 (a : Mask) : Prop :=
  sub a (5 ||| 66) ∨ sub a (5 ||| 40) ∨ sub a (5 ||| 144) ∨ sub a (66 ||| 40) ∨ sub a (66 ||| 144) ∨ sub a (40 ||| 144)
def step1 (x : Mask) (a : Mask) : Prop :=
  sub a (5 ||| 66) ∨ sub a (5 ||| 40) ∨ sub a (5 ||| 144) ∨ sub a (5 ||| x) ∨ sub a (66 ||| 40) ∨ sub a (66 ||| 144) ∨ sub a (66 ||| x) ∨ sub a (40 ||| 144) ∨ sub a (40 ||| x) ∨ sub a (144 ||| x)
def step2 (x y : Mask) (a : Mask) : Prop :=
  sub a (5 ||| 66) ∨ sub a (5 ||| 40) ∨ sub a (5 ||| 144) ∨ sub a (5 ||| x) ∨ sub a (5 ||| y) ∨ sub a (66 ||| 40) ∨ sub a (66 ||| 144) ∨ sub a (66 ||| x) ∨ sub a (66 ||| y) ∨ sub a (40 ||| 144) ∨ sub a (40 ||| x) ∨ sub a (40 ||| y) ∨ sub a (144 ||| x) ∨ sub a (144 ||| y) ∨ sub a (x ||| y)
def step3 (x y z : Mask) (a : Mask) : Prop :=
  sub a (5 ||| 66) ∨ sub a (5 ||| 40) ∨ sub a (5 ||| 144) ∨ sub a (5 ||| x) ∨ sub a (5 ||| y) ∨ sub a (5 ||| z) ∨ sub a (66 ||| 40) ∨ sub a (66 ||| 144) ∨ sub a (66 ||| x) ∨ sub a (66 ||| y) ∨ sub a (66 ||| z) ∨ sub a (40 ||| 144) ∨ sub a (40 ||| x) ∨ sub a (40 ||| y) ∨ sub a (40 ||| z) ∨ sub a (144 ||| x) ∨ sub a (144 ||| y) ∨ sub a (144 ||| z) ∨ sub a (x ||| y) ∨ sub a (x ||| z) ∨ sub a (y ||| z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem noFour (x y z : Mask) : ¬ (flat x ∧ step0 x ∧ flat y ∧ step1 x y ∧
    flat z ∧ step2 x y z ∧ step3 x y z 255) := by
  simp only [flat, step0, step1, step2, step3, sub]
  bv_decide
def board (i : Fin 8) (v : Fin 5 × Fin 4) : Bool :=
  (([1712, 3024, 2912, 1536, 96, 3328, 3504, 208] : List Nat).getD i.val 0).testBit (4*v.1.val+v.2.val)
def rawPorts : List (PEqualNP.ProofComplexity.LinClause (Fin 5 × Fin 4)) := [{({(1,1)}, false), ({(2,1)}, false)}, {({(1,0)}, false), ({(2,0)}, false)}, {({(1,0)}, true), ({(1,1)}, true), ({(1,2)}, true), ({(1,3)}, true)}, {({(2,0)}, true), ({(2,1)}, true), ({(2,2)}, true), ({(2,3)}, true)}]
def goal : PEqualNP.ProofComplexity.LinClause (Fin 5 × Fin 4) := {({(1,0), (1,3)}, true), ({(2,0), (2,3)}, true), ({(1,0), (1,1), (2,1), (2,3)}, false), ({(1,2), (2,1), (2,3)}, false), ({(2,1), (2,2), (2,3)}, true)}
open PEqualNP.ProofComplexity
def affineIndex (a b c : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val ^^^ c.val) % 8, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem probe_affine : ∀ (a b c : Fin 8) (v : Fin 5 × Fin 4),
    board (affineIndex a b c) v = ((board a v ^^ board b v) ^^ board c v) := by decide +kernel
def fails (a : Fin 8) (c : LinClause (Fin 5 × Fin 4)) : Bool :=
  !(c.toList.any (fun q => (decide (Odd (q.1.filter (fun v => board a v = true)).card) == q.2)))
set_option maxRecDepth 65536 in
theorem probes : (∀ (i : Fin 4) (a : Fin 8), fails a (rawPorts.getD i.val ∅) =
  (([5,66,40,144] : List Nat).getD i.val 0).testBit a.val) ∧
  (∀ a : Fin 8, fails a goal = true) := by decide +kernel
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Assignment (V : Type) := V → Bool
def mix (a b c : Assignment V) : Assignment V := fun i => (a i ^^ b i) ^^ c i
private def parity (s : Finset (V)) (a : Assignment V) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : V} {s : Finset (V)} (hi : i ∉ s)
    (a : Assignment V) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (V)) (a b c : Assignment V) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment V) (q : LinEq (V)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (V)) (a b c : Assignment V)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all


theorem closed (C : LinClause V) (x y z : Assignment V)
    (hx : ¬LinClauseSat x C) (hy : ¬LinClauseSat y C) (hz : ¬LinClauseSat z C) :
    ¬LinClauseSat (mix x y z) C := by
  simp only [LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q x y z (hx q hq) (hy q hq) (hz q hq)


def rep (C : LinClause (Fin 5 × Fin 4)) (w : Mask) : Prop :=
  ∀ i : Fin 8, w.getLsbD i.val = true ↔ ¬LinClauseSat (board i) C

def ternary (w : Mask) : Prop := ∀ a b c : Fin 8,
  w.getLsbD a.val = true → w.getLsbD b.val = true → w.getLsbD c.val = true →
  w.getLsbD (affineIndex a b c).val = true
instance (w : Mask) : Decidable (ternary w) := by unfold ternary; infer_instance
instance (w : Mask) : Decidable (flat w) := by unfold flat; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem flatOfTernary : ∀ w : Mask, ternary w → flat w := by decide +kernel

theorem representedFlat {C : LinClause (Fin 5 × Fin 4)} {w : Mask} (h : rep C w) : flat w := by
  apply flatOfTernary
  intro a b c ha hb hc
  apply (h _).2
  have eqn : board (affineIndex a b c) = mix (board a) (board b) (board c) := by
    funext v
    exact probe_affine a b c v
  rw [eqn]
  exact closed C _ _ _ ((h a).1 ha) ((h b).1 hb) ((h c).1 hc)

end PEqualNP.Outside.L_pcx_179.FourCube
