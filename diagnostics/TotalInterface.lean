import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.TotalInterface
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


abbrev Cell := Fin 5 × Fin 4
abbrev Key := Fin 32
def pairGroup (k : Bool) (p : Fin 5) : Bool :=
  decide (p=0 ∨ p=(if k then 4 else 1))
def common (k : Bool) (a : Assignment Cell) : Prop :=
  (∀ p : Fin 5, p ≠ 4 → ∃ h : Fin 4, a (p,h)=true) ∧
  ∀ p q : Fin 5, ∀ h : Fin 4, p≠q →
    (h≠3 ∨ pairGroup k p=pairGroup k q) → a (p,h)=false ∨ a (q,h)=false
instance (k : Bool) (a : Assignment Cell) : Decidable (common k a) := by
  unfold common
  infer_instance
def testBoard (k : Bool) (a : Assignment Cell) : Prop :=
  (parity Finset.univ a = false ∧ ∃ h : Fin 4, a (4,h)=true) ∨
  (parity Finset.univ a = true ∧
   ∀ p q : Fin 5, pairGroup k p ≠ pairGroup k q → a (p,3)=false ∨ a (q,3)=false)
instance (k : Bool) (a : Assignment Cell) : Decidable (testBoard k a) := by
  unfold testBoard
  infer_instance
def dx (x y : Key) : Key := Fin.ofNat 32 (x.val ^^^ y.val)
def boardA : Array Nat := #[18465,84000,149536,215073,280608,346145,411681,477216,542752,608289,673825,739360,804897,870432,935968,1001505,18464,84001,149537,215072,280609,346144,411680,477217,542753,608288,673824,739361,804896,870433,935969,1001504]
def boardB : Array Nat := #[16920,82457,147993,213528,279065,344600,410136,475673,541209,606744,672280,737817,803352,868889,934425,999960,16921,82456,147992,213529,279064,344601,410137,475672,541208,606745,672281,737816,803353,868888,934424,999961]
def affineBoard (k : Bool) (x : Key) : Assignment Cell := fun v =>
  (if k then boardB[x.val]! else boardA[x.val]!).testBit (4*v.1.val+v.2.val)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem origin : ∀ k : Bool, common k (affineBoard k 0) := by decide +kernel
private theorem away : ∀ k : Bool, ∀ x : Key, x≠0 → testBoard k (affineBoard k x) := by
  decide +kernel
private theorem distinct_shift : ∀ x y : Key, x≠y → dx x y ≠ 0 := by decide +kernel
private theorem chart_xor : ∀ k : Bool, ∀ x y : Key, ∀ v : Cell,
    affineBoard k (dx x y) v = mix (affineBoard k x) (affineBoard k y) (affineBoard k 0) v := by
  decide +kernel

theorem four_clauses_leave_a_board (k : Bool) (C : Fin 4 → LinClause Cell)
    (valid : ∀ a, common k a → ∀ i, LinClauseSat a (C i)) :
    ∃ a, testBoard k a ∧ ∀ i, LinClauseSat a (C i) := by
  classical
  have hs : ∀ i, ∃ q ∈ C i, LinEqSat (affineBoard k 0) q :=
    valid _ (origin k)
  choose q hq sq using hs
  let sig : Key → Fin 4 → Bool := fun x i => parity (q i).1 (affineBoard k x)
  have collision : ∃ x y : Key, x ≠ y ∧ sig x = sig y := by
    by_contra none
    have inject : Function.Injective sig := by
      intro x y he
      by_contra hne
      exact none ⟨x,y,hne,he⟩
    have card := Fintype.card_le_of_injective sig inject
    have closed : ¬ (Fintype.card Key ≤ Fintype.card (Fin 4 → Bool)) := by decide
    exact closed card
  obtain ⟨x,y,hne,he⟩ := collision
  refine ⟨affineBoard k (dx x y),away k _ (distinct_shift _ _ hne),?_⟩
  intro i
  refine ⟨q i,hq i,(eqsat_iff _ _).mpr ?_⟩
  have eqp : parity (q i).1 (affineBoard k x) = parity (q i).1 (affineBoard k y) :=
    congrFun he i
  have lift : affineBoard k (dx x y) =
      mix (affineBoard k x) (affineBoard k y) (affineBoard k 0) := funext (chart_xor k x y)
  rw [lift,mix_parity,eqp]
  simpa using (eqsat_iff _ _).mp (sq i)

end PEqualNP.Outside.L_pcx_177.TotalInterface
