import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingInputInterfaces

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def sat (assignment : ℕ) (c : Clause) : Prop :=
  ∃ l ∈ c, assignment.testBit l.1 = l.2

instance (assignment : ℕ) (c : Clause) : Decidable (sat assignment c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, assignment.testBit l.1 = l.2))

theorem resolution_sound (F : List Clause) (w : ℕ) (c : Clause) (m : ℕ)
    (ok : ∀ a ∈ F, sat m a) (der : Der F w c) : sat m c := by
  apply der (sat m) ok
  intro p n x hp hn _ _ _ _
  cases hx : m.testBit x
  · obtain ⟨l,hl,he⟩ := hp
    have ne : l ≠ (x,true) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩
  · obtain ⟨l,hl,he⟩ := hn
    have ne : l ≠ (x,false) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩





def gs : Array Clause := #[{(20, true), (40, false), (60, true), (80, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (60, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(40, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}]

def boundary : List Clause := [{(0, true)}, {(80, false), (40, false), (20, true), (60, true), (100, true)}, {(81, false), (41, false), (1, false), (21, true), (61, true)}, {(82, false), (42, false), (2, false), (22, true), (62, true)}, {(43, false), (3, false), (23, true), (63, true)}, {(44, false), (4, false), (24, true), (64, true)}, {(45, false), (5, false), (25, true)}, {(145, false), (105, false), (65, false), (25, false), (45, true), (85, true), (125, true)}, {(145, false), (105, false), (65, false), (5, false), (25, true), (85, true), (125, true)}, {(145, false), (105, false), (65, false), (5, false), (45, true), (85, true), (125, true)}, {(46, false), (6, false), (26, true)}, {(146, false), (106, false), (66, false), (26, false), (46, true), (86, true), (126, true)}, {(146, false), (106, false), (66, false), (6, false), (26, true), (86, true), (126, true)}, {(146, false), (106, false), (66, false), (6, false), (46, true), (86, true), (126, true)}, {(7, false), (27, true)}, {(107, false), (67, false), (27, false), (47, true), (87, true), (127, true)}, {(107, false), (67, false), (7, false), (47, true), (87, true), (127, true)}, {(8, false), (28, true)}, {(108, false), (68, false), (28, false), (48, true), (88, true), (128, true)}, {(108, false), (68, false), (8, false), (48, true), (88, true), (128, true)}, {(9, false)}, {(109, false), (69, false), (29, false), (49, true), (89, true)}, {(10, false)}, {(110, false), (70, false), (30, false), (50, true), (90, true)}, {(71, false), (31, false), (11, true), (51, true), (91, true)}, {(72, false), (32, false), (12, true), (52, true), (92, true)}, {(73, false), (33, false), (13, true), (53, true)}, {(74, false), (34, false), (14, true), (54, true)}, {(35, false), (15, true), (55, true)}, {(135, false), (95, false), (55, false), (15, true), (75, true), (115, true), (155, true)}, {(135, false), (95, false), (55, false), (35, true), (75, true), (115, true), (155, true)}, {(135, false), (95, false), (35, false), (15, true), (75, true), (115, true), (155, true)}, {(36, false), (16, true), (56, true)}, {(136, false), (96, false), (56, false), (16, true), (76, true), (116, true), (156, true)}, {(136, false), (96, false), (56, false), (36, true), (76, true), (116, true), (156, true)}, {(136, false), (96, false), (36, false), (16, true), (76, true), (116, true), (156, true)}, {(37, false), (17, true)}, {(137, false), (97, false), (57, false), (17, true), (77, true), (117, true)}, {(137, false), (97, false), (57, false), (37, true), (77, true), (117, true)}, {(38, false), (18, true)}, {(138, false), (98, false), (58, false), (18, true), (78, true), (118, true)}, {(138, false), (98, false), (58, false), (38, true), (78, true), (118, true)}, {(19, true)}, {(99, false), (59, false), (39, true), (79, true), (119, true)}]

def values : Array (Array ℕ) := #[#[1393796574909431598155136441057747984187393, 1393796574909431598155136441057747984187393, 1393796574909431596946210621443118809481217, 1393796574909431596946211774364623416328193, 1393796574909431596946211774363523904700417], #[4181389724728294792047557683943985602101251, 4181389724728294792047557683943985602101251, 4181389724728294790838631864329356427395075, 4181389724728294790838635323091671224680451, 4181389724728294790838635323090571713052675], #[9756576024366021179832400169716460837928967, 9756576024366021179832400169716460837928967, 9756576024366021178623474350101831663222791, 9756576024366021178623477808866345483763719, 9756576024366021178623482420544667329757191], #[20906948623641473955402094364633448164360207, 20906948623641473955402094364633448164360207, 20906948623641473954193168545018818989654031, 20906948623641473954193172003783332810194959, 20906948623641473954193176615457256609677327], #[43207693822192379506541482754467422817222687, 43207693822192379506541482754467422817222687, 43207693822192379505332556934852793642516511, 43207693822192379505332560393617307463057439, 43207693822192379505332565005300027355562015]]

def goal (i : Fin 5) := gs[i.val]?.getD ∅
def model (c i : Fin 5) := (values[c.val]?.getD #[])[i.val]?.getD 0
def inputs : List (Clause × ℕ) := (Cls (Ring 9 20) 0 10).zipIdx
def atInterface (c j : ℕ) : Prop := 2 ≤ j ∧ (j-2)%180%20 = c
instance (c j : ℕ) : Decidable (atInterface c j) := inferInstanceAs (Decidable (2 ≤ j ∧ (j-2)%180%20=c))
def allowed (I : Finset ℕ) := ((inputs.filter fun a => decide (a.2 ∈ I)).map Prod.fst) ++ boundary

def check (c i : Fin 5) : Bool := decide (
  ¬ sat (model c i) (goal i) ∧
  (∀ a ∈ inputs, ¬ atInterface c.val a.2 → sat (model c i) a.1) ∧
  ∀ a ∈ boundary, sat (model c i) a)

private theorem data_ok : ∀ c i : Fin 5, check c i = true := by decide +kernel

theorem all_five_interfaces (I : Finset ℕ) (w : ℕ) (g : Fin 5) (t : Clause)
    (small : t ⊆ goal g) (der : Der (allowed I) w t) :
    ∀ c : Fin 5, ∃ j ∈ I, j < 362 ∧ atInterface c.val j := by
  intro c
  by_contra absent
  have checked : ¬ sat (model c g) (goal g) ∧
      (∀ a ∈ inputs, ¬ atInterface c.val a.2 → sat (model c g) a.1) ∧
      ∀ a ∈ boundary, sat (model c g) a := of_decide_eq_true (data_ok c g)
  have bounded : ∀ a ∈ inputs, a.2 < 362 := by decide +kernel
  apply checked.1
  have good : ∀ a ∈ allowed I, sat (model c g) a := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨raw,selected⟩ := List.mem_filter.mp hb
      exact checked.2.1 b raw (fun occurs => absent ⟨b.2,of_decide_eq_true selected,bounded b raw,occurs⟩)
    · exact checked.2.2 a h
  obtain ⟨l,hl,he⟩ := resolution_sound _ _ _ _ good der
  exact ⟨l,small hl,he⟩

end RingInputInterfaces
