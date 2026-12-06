import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27183

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit

def opposite (l : Lit) : Lit := (l.1, !l.2)
private def sat (A : ℕ → Bool) (cl : Clause) : Prop :=
  ∃ l ∈ cl, A l.1 = l.2

private def agrees (A : ℕ → Bool) (env : List Lit) : Prop :=
  ∀ v b, (v, b) ∈ env → A v = b

private def unit (env : List Lit) (cl : Clause) (forced : Lit) : Bool :=
  decide (forced ∈ cl ∧ ∀ l ∈ cl, l ≠ forced → opposite l ∈ env)

private def conflict (env : List Lit) (cl : Clause) : Bool :=
  decide (∀ l ∈ cl, opposite l ∈ env)

private theorem unit_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    {forced : Lit} (henv : agrees A env) (hsat : sat A cl)
    (hu : unit env cl forced = true) : A forced.1 = forced.2 := by
  have hunit := of_decide_eq_true hu
  obtain ⟨l, hl, hval⟩ := hsat
  by_cases he : l = forced
  · simpa [he] using hval
  · have hfalse := henv l.1 (!l.2) (hunit.2 l hl he)
    cases l with
    | mk v b => cases b <;> simp_all

private theorem conflict_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    (henv : agrees A env) (hsat : sat A cl)
    (hbad : conflict env cl = true) : False := by
  have hfalse := of_decide_eq_true hbad
  obtain ⟨l, hl, hval⟩ := hsat
  have hneg := henv l.1 (!l.2) (hfalse l hl)
  cases l with
  | mk v b => cases b <;> simp_all

def run (db : List Clause) (env : List Lit) : List (ℕ × Lit) → ℕ → Bool
  | [], last => decide (last < db.length) && conflict env (db.getD last [])
  | (i, forced) :: hints, last =>
      decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last

private theorem db_get_mem {db : List Clause} {i : ℕ} (hi : i < db.length) :
    db.getD i [] ∈ db := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem run_sound {db : List Clause} {A : ℕ → Bool}
    (hdb : ∀ cl ∈ db, sat A cl) :
    ∀ (env : List Lit) (hints : List (ℕ × Lit)) (last : ℕ),
      agrees A env → run db env hints last = true → False := by
  intro env hints
  induction hints generalizing env with
  | nil =>
      intro last henv hrun
      change decide (last < db.length) && conflict env (db.getD last []) = true at hrun
      have hi : last < db.length := of_decide_eq_true (Bool.and_eq_true_iff.mp hrun).1
      exact conflict_sound henv (hdb _ (db_get_mem hi)) (Bool.and_eq_true_iff.mp hrun).2
  | cons pair hints ih =>
      obtain ⟨i, forced⟩ := pair
      intro last henv hrun
      change decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last = true at hrun
      have hi : i < db.length :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).1
      have hu : unit env (db.getD i []) forced = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).2
      have hnext : run db (forced :: env) hints last = true :=
        (Bool.and_eq_true_iff.mp hrun).2
      have hforced := unit_sound henv (hdb _ (db_get_mem hi)) hu
      apply ih (forced :: env) last
      · intro w b hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem
        · exact hforced
        · exact henv w b hmem
      · exact hnext

abbrev Step := Clause × List (ℕ × Lit) × ℕ

def check (db : List Clause) : List Step → Bool
  | [] => decide (([] : Clause) ∈ db)
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && check (db ++ [row]) steps

private theorem check_sound {A : ℕ → Bool} :
    ∀ (steps : List Step) (db : List Clause),
      (∀ cl ∈ db, sat A cl) → check db steps = true → False := by
  intro steps
  induction steps with
  | nil =>
      intro db hdb hcheck
      have he : ([] : Clause) ∈ db := of_decide_eq_true hcheck
      obtain ⟨l, hl, _⟩ := hdb [] he
      cases hl
  | cons step steps ih =>
      obtain ⟨row, hints, last⟩ := step
      intro db hdb hcheck
      change run db (row.map opposite) hints last &&
          check (db ++ [row]) steps = true at hcheck
      obtain ⟨hrun, htail⟩ := Bool.and_eq_true_iff.mp hcheck
      have hrow : sat A row := by
        by_contra hnot
        have henv : agrees A (row.map opposite) := by
          intro v b hmem
          obtain ⟨lit, hlit, hpair⟩ := List.mem_map.mp hmem
          have hneq : A lit.1 ≠ lit.2 := by
            intro heq
            exact hnot ⟨lit, hlit, heq⟩
          cases lit with
          | mk w t =>
              dsimp [opposite] at hpair
              cases t <;> cases hv : A w <;> simp_all
        exact run_sound hdb _ hints last henv hrun
      apply ih (db ++ [row])
      · intro cl hcl
        rcases List.mem_append.mp hcl with hcl | hcl
        · exact hdb cl hcl
        · have hEq : cl = row := by simpa using hcl
          subst cl
          exact hrow
      · exact htail

def extend (db : List Clause) (steps : List Step) : List Clause :=
  db ++ steps.map (fun s => s.1)

def prefixOK (db : List Clause) : List Step → Bool
  | [] => true
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && prefixOK (db ++ [row]) steps

theorem append_checked (db : List Clause) (first rest : List Step)
    (h : prefixOK db first = true) (ht : check (extend db first) rest = true) :
    check db (first ++ rest) = true := by
  induction first generalizing db with
  | nil => simpa [extend] using ht
  | cons step first ih =>
    rcases step with ⟨row, hints, last⟩
    simp only [prefixOK, Bool.and_eq_true] at h
    simp only [List.cons_append, check, Bool.and_eq_true]
    refine ⟨h.1, ih (db ++ [row]) h.2 ?_⟩
    simpa [extend, List.append_assoc] using ht

private def assign (col : ℕ → Fin 3) (v : ℕ) : Bool :=
  decide (col (v / 3) = (⟨v % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

private theorem assign_var (col : ℕ → Fin 3) (v : ℕ) (c : Fin 3) :
    assign col (3 * v + c.val) = decide (col v = c) := by
  have hc := c.isLt
  have hdiv : (3 * v + c.val) / 3 = v := by omega
  have hmod : (3 * v + c.val) % 3 = c.val := by omega
  simp only [assign, hdiv, hmod]

private def positive (v : ℕ) : Clause :=
  (List.finRange 3).map (fun c => (3 * v + c.val, true))

private def edgeClauses (e : ℕ × ℕ) : List Clause :=
  (List.finRange 3).map (fun c => [(3 * e.1 + c.val, false), (3 * e.2 + c.val, false)])

private def encode (vertices : List ℕ) (edges : List (ℕ × ℕ)) : List Clause :=
  vertices.map positive ++ edges.flatMap edgeClauses

private theorem encode_sat (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ cl ∈ encode vertices edges, sat (assign col) cl := by
  intro cl hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    let c := col v
    refine ⟨(3 * v + c.val, true), List.mem_map.mpr ⟨c, by simp, rfl⟩, ?_⟩
    change assign col (3 * v + c.val) = true
    rw [assign_var]
    simp [c]
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    by_cases h : col e.1 = c
    · have h' : col e.2 ≠ c := fun h' => proper e he (h.trans h'.symm)
      refine ⟨(3 * e.2 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.2 + c.val) = false
      rw [assign_var]
      simp [h']
    · refine ⟨(3 * e.1 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.1 + c.val) = false
      rw [assign_var]
      simp [h]

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  exact check_sound steps db (hdb ▸ encode_sat vertices edges col proper) hcheck

private def db0 : List Clause := [
  [(0, true), (1, true), (2, true)],
  [(3, true), (4, true), (5, true)],
  [(6, true), (7, true), (8, true)],
  [(9, true), (10, true), (11, true)],
  [(12, true), (13, true), (14, true)],
  [(15, true), (16, true), (17, true)],
  [(18, true), (19, true), (20, true)],
  [(21, true), (22, true), (23, true)],
  [(24, true), (25, true), (26, true)],
  [(27, true), (28, true), (29, true)],
  [(30, true), (31, true), (32, true)],
  [(33, true), (34, true), (35, true)],
  [(36, true), (37, true), (38, true)],
  [(39, true), (40, true), (41, true)],
  [(42, true), (43, true), (44, true)],
  [(45, true), (46, true), (47, true)],
  [(48, true), (49, true), (50, true)],
  [(51, true), (52, true), (53, true)],
  [(54, true), (55, true), (56, true)],
  [(0, false), (12, false)],
  [(1, false), (13, false)],
  [(2, false), (14, false)],
  [(0, false), (15, false)],
  [(1, false), (16, false)],
  [(2, false), (17, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (48, false)],
  [(4, false), (49, false)],
  [(5, false), (50, false)],
  [(6, false), (15, false)],
  [(7, false), (16, false)],
  [(8, false), (17, false)],
  [(6, false), (18, false)],
  [(7, false), (19, false)],
  [(8, false), (20, false)],
  [(6, false), (21, false)],
  [(7, false), (22, false)],
  [(8, false), (23, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(6, false), (30, false)],
  [(7, false), (31, false)],
  [(8, false), (32, false)],
  [(6, false), (33, false)],
  [(7, false), (34, false)],
  [(8, false), (35, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(12, false), (33, false)],
  [(13, false), (34, false)],
  [(14, false), (35, false)],
  [(12, false), (54, false)],
  [(13, false), (55, false)],
  [(14, false), (56, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (30, false)],
  [(16, false), (31, false)],
  [(17, false), (32, false)],
  [(15, false), (54, false)],
  [(16, false), (55, false)],
  [(17, false), (56, false)],
  [(18, false), (21, false)],
  [(19, false), (22, false)],
  [(20, false), (23, false)],
  [(18, false), (33, false)],
  [(19, false), (34, false)],
  [(20, false), (35, false)],
  [(18, false), (42, false)],
  [(19, false), (43, false)],
  [(20, false), (44, false)],
  [(18, false), (48, false)],
  [(19, false), (49, false)],
  [(20, false), (50, false)],
  [(21, false), (30, false)],
  [(22, false), (31, false)],
  [(23, false), (32, false)],
  [(21, false), (39, false)],
  [(22, false), (40, false)],
  [(23, false), (41, false)],
  [(24, false), (33, false)],
  [(25, false), (34, false)],
  [(26, false), (35, false)],
  [(24, false), (39, false)],
  [(25, false), (40, false)],
  [(26, false), (41, false)],
  [(27, false), (36, false)],
  [(28, false), (37, false)],
  [(29, false), (38, false)],
  [(27, false), (45, false)],
  [(28, false), (46, false)],
  [(29, false), (47, false)],
  [(27, false), (51, false)],
  [(28, false), (52, false)],
  [(29, false), (53, false)],
  [(30, false), (39, false)],
  [(31, false), (40, false)],
  [(32, false), (41, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(36, false), (42, false)],
  [(37, false), (43, false)],
  [(38, false), (44, false)],
  [(36, false), (51, false)],
  [(37, false), (52, false)],
  [(38, false), (53, false)],
  [(42, false), (48, false)],
  [(43, false), (49, false)],
  [(44, false), (50, false)],
  [(42, false), (51, false)],
  [(43, false), (52, false)],
  [(44, false), (53, false)],
  [(45, false), (48, false)],
  [(46, false), (49, false)],
  [(47, false), (50, false)],
  [(45, false), (54, false)],
  [(46, false), (55, false)],
  [(47, false), (56, false)]
]

private def steps0 : List Step := [
  ([(39, false), (31, true), (22, true)], [(25, (0, false)), (55, (9, false)), (88, (21, false)), (7, (23, true)), (42, (8, false)), (75, (20, false)), (87, (32, false)), (10, (30, true)), (46, (6, false)), (2, (7, true)), (35, (16, false)), (38, (19, false)), (6, (18, true)), (28, (3, false)), (44, (25, false)), (50, (34, false)), (67, (15, false)), (5, (17, true)), (24, (2, false)), (0, (1, true)), (20, (13, false)), (26, (40, false)), (66, (29, false)), (72, (56, false)), (76, (33, false)), (11, (35, true)), (54, (11, false)), (3, (10, true)), (60, (14, false)), (4, (12, true)), (61, (54, false)), (18, (55, true)), (79, (42, false)), (82, (48, false)), (90, (41, false)), (93, (26, false)), (8, (24, true))], 94),
  ([(23, false), (31, true), (7, true)], [(42, (8, false)), (2, (6, true)), (34, (15, false)), (37, (18, false)), (40, (21, false)), (43, (24, false)), (46, (30, false)), (10, (32, true)), (49, (33, false)), (69, (17, false)), (5, (16, true)), (23, (1, false)), (65, (28, false)), (71, (55, false)), (75, (20, false)), (6, (19, true)), (29, (4, false)), (74, (22, false)), (77, (34, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (80, (43, false)), (83, (49, false))], 87),
  ([(29, false), (18, true), (42, true), (36, true), (15, true)], [(66, (17, false)), (5, (16, true)), (23, (1, false)), (35, (7, false)), (65, (28, false)), (68, (31, false)), (71, (55, false)), (99, (38, false)), (12, (37, true)), (102, (47, false)), (105, (53, false)), (113, (43, false)), (14, (44, true)), (81, (20, false)), (6, (19, true)), (29, (4, false)), (74, (22, false)), (77, (34, false)), (83, (49, false)), (116, (52, false)), (17, (51, true)), (103, (27, false)), (120, (50, false)), (16, (48, true)), (31, (3, false)), (1, (5, true)), (124, (45, false)), (15, (46, true)), (130, (39, false)), (131, (23, false)), (7, (21, true)), (40, (6, false)), (2, (8, true)), (45, (26, false)), (48, (32, false)), (10, (30, true)), (51, (35, false)), (11, (33, true)), (52, (9, false)), (58, (12, false))], 85),
  ([(30, false), (23, true), (8, true)], [(46, (6, false)), (2, (7, true)), (35, (16, false)), (38, (19, false)), (41, (22, false)), (7, (21, true)), (44, (25, false)), (47, (31, false)), (50, (34, false)), (67, (15, false)), (5, (17, true)), (24, (2, false)), (66, (29, false)), (69, (32, false)), (72, (56, false)), (73, (18, false)), (6, (20, true)), (30, (5, false)), (78, (35, false)), (11, (33, true)), (52, (9, false)), (58, (12, false)), (81, (44, false)), (84, (50, false))], 85)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(18, true), (42, true), (36, true), (15, true), (27, true)], [(132, (29, false)), (9, (28, true)), (65, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (69, (32, false)), (72, (56, false)), (98, (37, false)), (12, (38, true)), (101, (46, false)), (104, (52, false)), (114, (44, false)), (14, (43, true)), (80, (19, false)), (6, (20, true)), (30, (5, false)), (75, (23, false)), (78, (35, false)), (84, (50, false)), (117, (53, false)), (17, (51, true)), (119, (49, false)), (16, (48, true)), (31, (3, false)), (1, (4, true)), (124, (45, false)), (15, (47, true)), (133, (30, false)), (10, (31, true)), (47, (7, false)), (2, (6, true)), (40, (21, false)), (7, (22, true)), (43, (24, false)), (49, (33, false)), (11, (34, true)), (53, (10, false)), (59, (13, false))], 86),
  ([(22, false), (30, true), (6, true)], [(41, (7, false)), (2, (8, true)), (36, (17, false)), (39, (20, false)), (42, (23, false)), (45, (26, false)), (48, (32, false)), (10, (31, true)), (51, (35, false)), (68, (16, false)), (5, (15, true)), (22, (0, false)), (64, (27, false)), (70, (54, false)), (74, (19, false)), (6, (18, true)), (28, (3, false)), (73, (21, false)), (76, (33, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (79, (42, false)), (82, (48, false))], 86),
  ([(30, true), (6, true), (21, true)], [(135, (22, false)), (7, (23, true)), (42, (8, false)), (2, (7, true)), (35, (16, false)), (38, (19, false)), (44, (25, false)), (47, (31, false)), (10, (32, true)), (50, (34, false)), (69, (17, false)), (5, (15, true)), (22, (0, false)), (64, (27, false)), (70, (54, false)), (75, (20, false)), (6, (18, true)), (28, (3, false)), (76, (33, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (79, (42, false)), (82, (48, false))], 87),
  ([(28, false), (48, true), (42, true), (45, true), (36, true)], [(65, (16, false)), (98, (37, false)), (12, (38, true)), (99, (29, false)), (101, (46, false)), (15, (47, true)), (104, (52, false)), (114, (44, false)), (14, (43, true)), (80, (19, false)), (117, (53, false)), (17, (51, true)), (103, (27, false)), (119, (49, false)), (16, (50, true)), (33, (5, false)), (84, (20, false)), (6, (18, true)), (28, (3, false)), (1, (4, true)), (37, (6, false)), (73, (21, false)), (76, (33, false))], 126)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(51, false), (45, true), (15, true)], [(103, (27, false)), (115, (36, false)), (121, (42, false)), (134, (18, true)), (28, (3, false)), (37, (6, false)), (73, (21, false)), (76, (33, false)), (82, (48, false)), (136, (30, true)), (106, (39, false)), (137, (28, false)), (9, (29, true)), (66, (17, false)), (5, (16, true)), (23, (1, false)), (35, (7, false)), (2, (8, true)), (39, (20, false)), (42, (23, false)), (7, (22, true)), (45, (26, false)), (48, (32, false)), (51, (35, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (68, (31, false)), (71, (55, false)), (74, (19, false)), (89, (40, false)), (13, (41, true)), (27, (2, false)), (0, (0, true)), (19, (12, false)), (4, (14, true)), (57, (11, false)), (3, (9, true)), (63, (56, false)), (18, (54, true)), (92, (25, false)), (8, (24, true)), (99, (38, false)), (12, (37, true)), (102, (47, false)), (15, (46, true)), (105, (53, false)), (113, (43, false)), (14, (44, true)), (116, (52, false)), (120, (50, false)), (16, (49, true)), (32, (4, false)), (1, (5, true))], 125),
  ([(8, false), (18, true), (21, true)], [(36, (17, false)), (39, (20, false)), (6, (19, true)), (29, (4, false)), (38, (7, false)), (42, (23, false)), (7, (22, true)), (45, (26, false)), (48, (32, false)), (51, (35, false))], 74),
  ([(18, true), (30, false)], [(46, (6, false)), (67, (15, false)), (85, (21, false)), (106, (39, false)), (139, (8, false)), (2, (7, true)), (35, (16, false)), (5, (17, true)), (24, (2, false)), (38, (19, false)), (6, (20, true)), (30, (5, false)), (41, (22, false)), (7, (23, true)), (44, (25, false)), (47, (31, false)), (50, (34, false)), (66, (29, false)), (69, (32, false)), (72, (56, false))], 75),
  ([(44, false), (29, true), (51, true)], [(81, (20, false)), (114, (38, false)), (120, (50, false)), (123, (53, false)), (17, (52, true)), (104, (28, false)), (9, (27, true)), (64, (15, false)), (97, (36, false)), (12, (37, true)), (100, (45, false)), (113, (43, false))], 116)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(29, true), (48, true), (51, true), (45, true), (42, true)], [(141, (44, false)), (14, (43, true)), (80, (19, false)), (113, (37, false)), (119, (49, false)), (16, (50, true)), (33, (5, false)), (84, (20, false)), (6, (18, true)), (28, (3, false)), (1, (4, true)), (37, (6, false)), (73, (21, false)), (76, (33, false)), (122, (52, false)), (17, (53, true)), (117, (38, false)), (12, (36, true)), (97, (27, false)), (9, (28, true)), (65, (16, false)), (101, (46, false)), (15, (47, true))], 126),
  ([(18, false), (51, true), (45, true)], [(28, (3, false)), (37, (6, false)), (73, (21, false)), (76, (33, false)), (79, (42, false)), (82, (48, false)), (136, (30, true)), (67, (15, false)), (106, (39, false)), (142, (29, true)), (66, (17, false)), (5, (16, true)), (23, (1, false)), (35, (7, false)), (2, (8, true)), (39, (20, false)), (42, (23, false)), (7, (22, true)), (45, (26, false)), (48, (32, false)), (51, (35, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (65, (28, false)), (68, (31, false)), (71, (55, false)), (74, (19, false)), (89, (40, false)), (13, (41, true)), (27, (2, false)), (0, (0, true)), (19, (12, false)), (4, (14, true)), (57, (11, false)), (3, (9, true)), (63, (56, false)), (18, (54, true)), (92, (25, false)), (8, (24, true)), (99, (38, false)), (102, (47, false)), (15, (46, true)), (105, (53, false)), (17, (52, true)), (116, (37, false)), (12, (36, true)), (97, (27, false)), (122, (43, false)), (14, (44, true)), (120, (50, false)), (16, (49, true)), (32, (4, false)), (1, (5, true))], 125),
  ([(44, false), (15, true), (18, true), (51, true)], [(81, (20, false)), (6, (19, true)), (29, (4, false)), (38, (7, false)), (74, (22, false)), (77, (34, false)), (80, (43, false)), (83, (49, false)), (114, (38, false)), (120, (50, false)), (16, (48, true)), (31, (3, false)), (1, (5, true)), (118, (42, false)), (123, (53, false)), (17, (52, true)), (104, (28, false)), (116, (37, false)), (12, (36, true)), (97, (27, false)), (9, (29, true)), (66, (17, false)), (5, (16, true)), (23, (1, false)), (68, (31, false)), (71, (55, false)), (102, (47, false)), (124, (45, false)), (15, (46, true)), (130, (39, false)), (131, (23, false)), (7, (21, true)), (40, (6, false)), (2, (8, true)), (45, (26, false)), (48, (32, false)), (10, (30, true)), (51, (35, false)), (11, (33, true)), (52, (9, false)), (58, (12, false))], 85),
  ([(29, false), (44, true), (51, true)], [(66, (17, false)), (99, (38, false)), (102, (47, false)), (105, (53, false)), (17, (52, true)), (104, (28, false)), (116, (37, false)), (12, (36, true)), (97, (27, false)), (112, (42, false)), (14, (43, true)), (80, (19, false)), (119, (49, false))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(7, false), (30, true), (15, true)], [(35, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (38, (19, false)), (41, (22, false)), (44, (25, false)), (47, (31, false)), (10, (32, true)), (50, (34, false)), (66, (29, false))], 69),
  ([(32, false), (12, true), (18, true), (15, true)], [(48, (8, false)), (69, (17, false)), (5, (16, true)), (23, (1, false)), (35, (7, false)), (2, (6, true)), (40, (21, false)), (43, (24, false)), (46, (30, false)), (49, (33, false)), (65, (28, false)), (68, (31, false)), (71, (55, false)), (87, (23, false)), (7, (22, true)), (74, (19, false)), (6, (20, true)), (30, (5, false)), (78, (35, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (4, (14, true)), (21, (2, false)), (0, (0, true)), (25, (39, false)), (63, (56, false)), (18, (54, true)), (81, (44, false)), (84, (50, false)), (89, (40, false)), (13, (41, true)), (57, (11, false)), (3, (9, true)), (92, (25, false)), (8, (26, true))], 96),
  ([(54, false)], [(61, (12, false)), (70, (15, false)), (127, (45, false)), (138, (51, false)), (143, (18, false)), (140, (30, false)), (144, (44, false)), (145, (29, false)), (146, (7, false)), (147, (32, false)), (10, (31, true)), (68, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (2, (6, true)), (40, (21, false)), (43, (24, false)), (49, (33, false)), (72, (56, false)), (86, (22, false)), (7, (23, true)), (75, (20, false)), (6, (19, true)), (29, (4, false)), (77, (34, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (4, (13, true)), (20, (1, false)), (0, (0, true)), (25, (39, false)), (62, (55, false)), (80, (43, false)), (14, (42, true)), (83, (49, false)), (90, (41, false)), (13, (40, true)), (56, (10, false)), (3, (9, true)), (93, (26, false)), (8, (25, true))], 95),
  ([(51, true), (29, true), (46, true), (49, true), (43, true), (15, true), (18, true)], [(140, (30, false)), (141, (44, false)), (14, (42, true)), (112, (36, false)), (118, (48, false)), (16, (50, true)), (33, (5, false)), (84, (20, false)), (6, (19, true)), (29, (4, false)), (1, (3, true)), (38, (7, false)), (74, (22, false)), (77, (34, false)), (126, (47, false)), (15, (45, true)), (100, (27, false)), (9, (28, true)), (65, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (2, (6, true)), (40, (21, false)), (7, (23, true)), (43, (24, false)), (49, (33, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (69, (32, false)), (10, (31, true)), (72, (56, false)), (90, (41, false)), (93, (26, false)), (8, (25, true)), (95, (40, false)), (13, (39, true)), (25, (0, false)), (0, (1, true)), (20, (13, false)), (4, (12, true)), (55, (9, false)), (3, (10, true)), (61, (54, false)), (18, (55, true)), (98, (37, false)), (12, (38, true)), (104, (52, false)), (17, (53, true))], 117)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(18, true), (15, true), (7, true), (32, true)], [(140, (30, false)), (10, (31, true)), (68, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (2, (6, true)), (40, (21, false)), (43, (24, false)), (49, (33, false)), (66, (29, false)), (72, (56, false)), (86, (22, false)), (7, (23, true)), (75, (20, false)), (6, (19, true)), (29, (4, false)), (77, (34, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (80, (43, false)), (83, (49, false)), (90, (41, false)), (93, (26, false)), (8, (25, true)), (95, (40, false)), (13, (39, true)), (25, (0, false)), (0, (1, true)), (20, (13, false)), (4, (12, true)), (55, (9, false)), (3, (10, true)), (61, (54, false)), (18, (55, true)), (128, (46, false)), (149, (51, true)), (103, (27, false)), (9, (28, true)), (98, (37, false)), (104, (52, false)), (115, (36, false)), (12, (38, true)), (114, (44, false)), (14, (42, true)), (117, (53, false)), (118, (48, false)), (16, (50, true)), (33, (5, false)), (1, (3, true))], 121),
  ([(15, true), (32, true), (7, true)], [(148, (54, false)), (150, (18, true)), (28, (3, false)), (37, (6, false)), (2, (8, true)), (36, (17, false)), (5, (16, true)), (23, (1, false)), (39, (20, false)), (42, (23, false)), (45, (26, false)), (51, (35, false)), (65, (28, false)), (68, (31, false)), (10, (30, true)), (71, (55, false)), (18, (56, true)), (63, (14, false)), (73, (21, false)), (7, (22, true)), (74, (19, false)), (76, (33, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (4, (12, true)), (19, (0, false)), (0, (2, true)), (27, (41, false)), (79, (42, false)), (82, (48, false)), (89, (40, false)), (13, (39, true)), (55, (9, false)), (3, (11, true)), (92, (25, false)), (8, (24, true))], 94),
  ([(51, false), (46, true), (43, true), (49, true)], [(103, (27, false)), (115, (36, false)), (121, (42, false)), (14, (44, true)), (81, (20, false)), (114, (38, false)), (12, (37, true)), (98, (28, false)), (9, (29, true)), (66, (17, false)), (102, (47, false)), (15, (45, true)), (105, (53, false)), (116, (52, false)), (120, (50, false)), (16, (48, true)), (31, (3, false)), (82, (18, false)), (6, (19, true)), (29, (4, false)), (1, (5, true)), (38, (7, false)), (74, (22, false)), (77, (34, false))], 124),
  ([(29, false), (49, true), (46, true), (51, true)], [(66, (17, false)), (99, (38, false)), (102, (47, false)), (15, (45, true)), (100, (27, false)), (105, (53, false)), (17, (52, true)), (104, (28, false)), (116, (37, false)), (12, (36, true)), (112, (42, false)), (122, (43, false)), (14, (44, true)), (81, (20, false)), (120, (50, false)), (16, (48, true)), (31, (3, false)), (82, (18, false)), (6, (19, true)), (29, (4, false)), (1, (5, true)), (38, (7, false)), (74, (22, false)), (77, (34, false))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(32, true), (7, true)], [(148, (54, false)), (151, (15, true)), (22, (0, false)), (34, (6, false)), (2, (8, true)), (36, (17, false)), (39, (20, false)), (42, (23, false)), (45, (26, false)), (51, (35, false)), (64, (27, false)), (67, (30, false)), (10, (31, true)), (68, (16, false)), (86, (22, false)), (7, (21, true)), (73, (18, false)), (6, (19, true)), (29, (4, false)), (77, (34, false)), (11, (33, true)), (52, (9, false)), (58, (12, false)), (80, (43, false)), (83, (49, false)), (88, (39, false)), (91, (24, false)), (8, (25, true)), (95, (40, false)), (13, (41, true)), (27, (2, false)), (0, (1, true)), (20, (13, false)), (4, (14, true)), (57, (11, false)), (3, (10, true)), (63, (56, false)), (18, (55, true)), (128, (46, false)), (152, (51, false)), (153, (29, false)), (9, (28, true)), (98, (37, false)), (104, (52, false)), (17, (53, true)), (117, (38, false)), (12, (36, true)), (112, (42, false)), (14, (44, true)), (120, (50, false)), (16, (48, true)), (31, (3, false)), (1, (5, true))], 123),
  ([(51, true), (44, true), (50, true), (47, true), (28, true)], [(145, (29, false)), (9, (27, true)), (64, (15, false)), (97, (36, false)), (100, (45, false)), (15, (46, true)), (125, (49, false)), (16, (48, true)), (31, (3, false)), (82, (18, false)), (118, (42, false)), (14, (43, true)), (80, (19, false)), (6, (20, true)), (30, (5, false)), (1, (4, true)), (39, (8, false)), (75, (23, false)), (78, (35, false)), (113, (37, false)), (12, (38, true)), (117, (53, false)), (17, (52, true))], 122),
  ([(7, true)], [(148, (54, false)), (154, (32, true)), (48, (8, false)), (2, (6, true)), (34, (15, false)), (37, (18, false)), (40, (21, false)), (43, (24, false)), (46, (30, false)), (49, (33, false)), (69, (17, false)), (5, (16, true)), (23, (1, false)), (65, (28, false)), (68, (31, false)), (71, (55, false)), (18, (56, true)), (63, (14, false)), (87, (23, false)), (7, (22, true)), (74, (19, false)), (6, (20, true)), (30, (5, false)), (78, (35, false)), (11, (34, true)), (53, (10, false)), (59, (13, false)), (4, (12, true)), (19, (0, false)), (0, (2, true)), (27, (41, false)), (81, (44, false)), (84, (50, false)), (89, (40, false)), (13, (39, true)), (55, (9, false)), (3, (11, true)), (92, (25, false)), (8, (26, true)), (129, (47, false)), (155, (51, true)), (103, (27, false)), (9, (29, true)), (99, (38, false)), (105, (53, false)), (115, (36, false)), (12, (37, true)), (113, (43, false)), (14, (42, true)), (116, (52, false)), (118, (48, false)), (16, (49, true)), (32, (4, false)), (1, (3, true))], 121),
  ([(18, false)], [(28, (3, false)), (37, (6, false)), (73, (21, false)), (76, (33, false)), (79, (42, false)), (82, (48, false)), (136, (30, true)), (67, (15, false)), (106, (39, false)), (148, (54, false)), (156, (7, true)), (35, (16, false)), (5, (17, true)), (24, (2, false)), (36, (8, false)), (38, (19, false)), (41, (22, false)), (7, (23, true)), (44, (25, false)), (47, (31, false)), (50, (34, false)), (11, (35, true)), (54, (11, false)), (60, (14, false)), (66, (29, false)), (69, (32, false)), (72, (56, false)), (18, (55, true)), (62, (13, false)), (4, (12, true)), (19, (0, false)), (0, (1, true)), (26, (40, false)), (13, (41, true)), (75, (20, false))], 90)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(51, false)], [(103, (27, false)), (115, (36, false)), (121, (42, false)), (148, (54, false)), (156, (7, true)), (35, (16, false)), (38, (19, false)), (41, (22, false)), (44, (25, false)), (47, (31, false)), (50, (34, false)), (130, (39, false)), (157, (18, false)), (6, (20, true)), (30, (5, false)), (39, (8, false)), (75, (23, false)), (7, (21, true)), (40, (6, false)), (78, (35, false)), (11, (33, true)), (52, (9, false)), (58, (12, false)), (81, (44, false)), (14, (43, true)), (84, (50, false)), (85, (30, false)), (10, (32, true)), (69, (17, false)), (5, (15, true)), (22, (0, false)), (91, (24, false)), (8, (26, true)), (96, (41, false)), (13, (40, true)), (26, (1, false)), (0, (2, true)), (21, (14, false)), (4, (13, true)), (56, (10, false)), (3, (11, true)), (62, (55, false)), (18, (56, true)), (113, (37, false)), (12, (38, true)), (99, (29, false)), (9, (28, true)), (101, (46, false)), (104, (52, false)), (117, (53, false)), (119, (49, false)), (16, (48, true)), (31, (3, false)), (1, (4, true)), (124, (45, false)), (15, (47, true))], 129),
  ([], [(148, (54, false)), (156, (7, true)), (35, (16, false)), (38, (19, false)), (41, (22, false)), (44, (25, false)), (47, (31, false)), (50, (34, false)), (130, (39, false)), (157, (18, false)), (6, (20, true)), (30, (5, false)), (39, (8, false)), (75, (23, false)), (7, (21, true)), (40, (6, false)), (78, (35, false)), (11, (33, true)), (52, (9, false)), (58, (12, false)), (81, (44, false)), (84, (50, false)), (85, (30, false)), (10, (32, true)), (69, (17, false)), (5, (15, true)), (22, (0, false)), (64, (27, false)), (91, (24, false)), (8, (26, true)), (96, (41, false)), (13, (40, true)), (26, (1, false)), (0, (2, true)), (21, (14, false)), (4, (13, true)), (56, (10, false)), (3, (11, true)), (62, (55, false)), (18, (56, true)), (129, (47, false)), (158, (51, false)), (145, (29, false)), (9, (28, true)), (98, (37, false)), (101, (46, false)), (15, (45, true)), (104, (52, false)), (17, (53, true)), (117, (38, false)), (12, (36, true)), (112, (42, false)), (14, (43, true)), (119, (49, false)), (16, (48, true)), (31, (3, false)), (1, (4, true))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : check db7 steps7 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27183

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27183 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (0, 13), (1, 6), (1, 16), (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (2, 11), (3, 11), (3, 13), (4, 11), (4, 18), (5, 9), (5, 10), (5, 18), (6, 7), (6, 11), (6, 14), (6, 16), (7, 10), (7, 13), (8, 11), (8, 13), (9, 12), (9, 15), (9, 17), (10, 13), (11, 13), (12, 14), (12, 17), (14, 16), (14, 17), (15, 16), (15, 18)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27183.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] _ PEqualNP.Outside.L_lib_27183.db0 (PEqualNP.Outside.L_lib_27183.steps0 ++ (PEqualNP.Outside.L_lib_27183.steps1 ++ (PEqualNP.Outside.L_lib_27183.steps2 ++ (PEqualNP.Outside.L_lib_27183.steps3 ++ (PEqualNP.Outside.L_lib_27183.steps4 ++ (PEqualNP.Outside.L_lib_27183.steps5 ++ (PEqualNP.Outside.L_lib_27183.steps6 ++ PEqualNP.Outside.L_lib_27183.steps7))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass0 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass1 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass2 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass3 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass4 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass5 ?_
  refine PEqualNP.Outside.L_lib_27183.append_checked _ _ _ PEqualNP.Outside.L_lib_27183.pass6 ?_
  exact PEqualNP.Outside.L_lib_27183.pass7
