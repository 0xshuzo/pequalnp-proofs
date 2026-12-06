import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27181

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
  [(0, false), (6, false)],
  [(1, false), (7, false)],
  [(2, false), (8, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (42, false)],
  [(1, false), (43, false)],
  [(2, false), (44, false)],
  [(0, false), (54, false)],
  [(1, false), (55, false)],
  [(2, false), (56, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (24, false)],
  [(4, false), (25, false)],
  [(5, false), (26, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(3, false), (45, false)],
  [(4, false), (46, false)],
  [(5, false), (47, false)],
  [(6, false), (30, false)],
  [(7, false), (31, false)],
  [(8, false), (32, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(9, false), (51, false)],
  [(10, false), (52, false)],
  [(11, false), (53, false)],
  [(12, false), (21, false)],
  [(13, false), (22, false)],
  [(14, false), (23, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (51, false)],
  [(13, false), (52, false)],
  [(14, false), (53, false)],
  [(12, false), (54, false)],
  [(13, false), (55, false)],
  [(14, false), (56, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (39, false)],
  [(16, false), (40, false)],
  [(17, false), (41, false)],
  [(15, false), (51, false)],
  [(16, false), (52, false)],
  [(17, false), (53, false)],
  [(18, false), (33, false)],
  [(19, false), (34, false)],
  [(20, false), (35, false)],
  [(18, false), (39, false)],
  [(19, false), (40, false)],
  [(20, false), (41, false)],
  [(18, false), (48, false)],
  [(19, false), (49, false)],
  [(20, false), (50, false)],
  [(21, false), (39, false)],
  [(22, false), (40, false)],
  [(23, false), (41, false)],
  [(21, false), (48, false)],
  [(22, false), (49, false)],
  [(23, false), (50, false)],
  [(21, false), (54, false)],
  [(22, false), (55, false)],
  [(23, false), (56, false)],
  [(24, false), (45, false)],
  [(25, false), (46, false)],
  [(26, false), (47, false)],
  [(24, false), (54, false)],
  [(25, false), (55, false)],
  [(26, false), (56, false)],
  [(27, false), (30, false)],
  [(28, false), (31, false)],
  [(29, false), (32, false)],
  [(27, false), (36, false)],
  [(28, false), (37, false)],
  [(29, false), (38, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(36, false), (42, false)],
  [(37, false), (43, false)],
  [(38, false), (44, false)],
  [(36, false), (45, false)],
  [(37, false), (46, false)],
  [(38, false), (47, false)],
  [(36, false), (54, false)],
  [(37, false), (55, false)],
  [(38, false), (56, false)],
  [(45, false), (51, false)],
  [(46, false), (52, false)],
  [(47, false), (53, false)],
  [(48, false), (54, false)],
  [(49, false), (55, false)],
  [(50, false), (56, false)]
]

private def steps0 : List Step := [
  ([(46, false), (0, true), (36, true), (24, true)], [(41, (4, false)), (98, (25, false)), (8, (26, true)), (24, (2, false)), (0, (1, true)), (20, (7, false)), (26, (43, false)), (29, (55, false)), (36, (5, false)), (1, (3, true)), (31, (6, false)), (2, (8, true)), (37, (27, false)), (40, (45, false)), (45, (32, false)), (99, (47, false)), (102, (56, false)), (18, (54, true)), (67, (12, false)), (94, (21, false)), (116, (37, false)), (12, (38, true)), (108, (29, false)), (9, (28, true)), (104, (31, false)), (10, (30, true)), (109, (42, false)), (14, (44, true))], 114),
  ([(11, false), (51, true), (21, true), (12, true), (48, true)], [(48, (35, false)), (51, (41, false)), (54, (50, false)), (16, (49, true)), (53, (10, false)), (57, (53, false)), (17, (52, true)), (65, (13, false)), (4, (14, true)), (60, (23, false)), (7, (22, true)), (69, (56, false)), (77, (16, false)), (86, (19, false)), (89, (40, false)), (13, (39, true)), (49, (9, false)), (73, (15, false)), (5, (17, true)), (82, (18, false)), (6, (20, true))], 92),
  ([(14, false), (11, true), (51, true), (21, true)], [(60, (23, false)), (7, (22, true)), (59, (13, false)), (63, (41, false)), (66, (53, false)), (17, (52, true)), (56, (10, false)), (3, (9, true)), (46, (33, false)), (49, (39, false)), (13, (40, true)), (52, (48, false)), (69, (56, false)), (74, (16, false)), (83, (19, false))], 89),
  ([(51, true), (48, true), (21, true), (12, true)], [(128, (11, false)), (129, (14, false)), (4, (13, true)), (59, (22, false)), (7, (23, true)), (62, (40, false)), (65, (52, false)), (17, (53, true)), (68, (55, false)), (78, (17, false)), (90, (41, false)), (13, (39, true)), (49, (9, false)), (3, (10, true)), (47, (34, false)), (53, (49, false)), (16, (50, true)), (73, (15, false)), (5, (16, true)), (82, (18, false)), (87, (20, false)), (6, (19, true))], 93)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(54, false)], [(28, (0, false)), (67, (12, false)), (94, (21, false)), (100, (24, false)), (118, (36, false)), (124, (48, false)), (127, (46, false)), (130, (51, true)), (55, (9, false)), (76, (15, false)), (121, (45, false)), (15, (47, true)), (42, (5, false)), (99, (26, false)), (8, (25, true)), (23, (1, false)), (0, (2, true)), (21, (8, false)), (27, (44, false)), (30, (56, false)), (35, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (27, false)), (44, (31, false)), (101, (55, false)), (117, (38, false)), (12, (37, true)), (107, (28, false)), (9, (29, true)), (105, (32, false)), (10, (30, true)), (109, (42, false)), (14, (43, true))], 113),
  ([(50, false), (21, true)], [(54, (11, false)), (87, (20, false)), (93, (23, false)), (7, (22, true)), (59, (13, false)), (89, (40, false)), (92, (49, false)), (95, (55, false)), (126, (56, false)), (18, (54, true)), (28, (0, false)), (67, (12, false)), (4, (14, true)), (63, (41, false)), (13, (39, true)), (49, (9, false)), (3, (10, true)), (47, (34, false)), (56, (52, false)), (66, (53, false)), (17, (51, true)), (73, (15, false)), (82, (18, false)), (6, (19, true)), (100, (24, false)), (118, (36, false)), (121, (45, false)), (124, (48, false)), (127, (46, false)), (15, (47, true)), (42, (5, false)), (99, (26, false)), (8, (25, true)), (23, (1, false)), (0, (2, true)), (21, (8, false)), (27, (44, false)), (35, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (27, false)), (44, (31, false)), (117, (38, false)), (12, (37, true)), (107, (28, false)), (9, (29, true)), (105, (32, false)), (10, (30, true)), (109, (42, false)), (14, (43, true))], 113),
  ([(22, false), (12, true)], [(59, (13, false)), (4, (14, true)), (60, (23, false)), (63, (41, false)), (66, (53, false)), (69, (56, false)), (89, (40, false)), (13, (39, true)), (49, (9, false)), (73, (15, false)), (82, (18, false)), (88, (21, false)), (92, (49, false)), (95, (55, false)), (18, (54, true)), (28, (0, false)), (100, (24, false)), (118, (36, false)), (124, (48, false)), (16, (50, true)), (54, (11, false)), (3, (10, true)), (47, (34, false)), (56, (52, false)), (17, (51, true)), (87, (20, false)), (6, (19, true)), (121, (45, false)), (127, (46, false)), (15, (47, true)), (42, (5, false)), (99, (26, false)), (8, (25, true)), (23, (1, false)), (0, (2, true)), (21, (8, false)), (27, (44, false)), (35, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (27, false)), (44, (31, false)), (117, (38, false)), (12, (37, true)), (107, (28, false)), (9, (29, true)), (105, (32, false)), (10, (30, true)), (109, (42, false)), (14, (43, true))], 113),
  ([(23, false), (12, true)], [(60, (14, false)), (4, (13, true)), (59, (22, false)), (62, (40, false)), (65, (52, false)), (68, (55, false)), (90, (41, false)), (13, (39, true)), (49, (9, false)), (73, (15, false)), (82, (18, false)), (88, (21, false)), (93, (50, false)), (96, (56, false)), (18, (54, true)), (28, (0, false)), (100, (24, false)), (118, (36, false)), (124, (48, false)), (16, (49, true)), (53, (10, false)), (3, (11, true)), (48, (35, false)), (57, (53, false)), (17, (51, true)), (86, (19, false)), (6, (20, true)), (121, (45, false)), (127, (46, false)), (15, (47, true)), (42, (5, false)), (99, (26, false)), (8, (25, true)), (23, (1, false)), (0, (2, true)), (21, (8, false)), (27, (44, false)), (35, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (27, false)), (44, (31, false)), (117, (38, false)), (12, (37, true)), (107, (28, false)), (9, (29, true)), (105, (32, false)), (10, (30, true)), (109, (42, false)), (14, (43, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(13, false), (48, true), (9, true), (39, true)], [(59, (22, false)), (62, (40, false)), (13, (41, true)), (51, (11, false)), (3, (10, true)), (47, (34, false)), (53, (49, false)), (16, (50, true)), (56, (52, false)), (63, (14, false)), (68, (55, false)), (75, (17, false)), (84, (20, false)), (90, (23, false)), (7, (21, true)), (58, (12, false)), (94, (54, false)), (18, (56, true)), (30, (2, false)), (102, (26, false)), (120, (38, false))], 126),
  ([(51, false)], [(55, (9, false)), (64, (12, false)), (76, (15, false)), (121, (45, false)), (131, (54, false)), (133, (22, false)), (134, (23, false)), (7, (21, true)), (88, (39, false)), (91, (48, false)), (135, (13, false)), (4, (14, true)), (63, (41, false)), (13, (40, true)), (50, (10, false)), (3, (11, true)), (48, (35, false)), (54, (50, false)), (16, (49, true)), (57, (53, false)), (69, (56, false)), (18, (55, true)), (29, (1, false)), (74, (16, false)), (5, (17, true)), (83, (19, false)), (101, (25, false)), (119, (37, false))], 125),
  ([(42, false), (46, true), (25, true), (37, true), (1, true)], [(25, (0, false)), (0, (2, true)), (21, (8, false)), (24, (26, false)), (8, (24, true)), (27, (44, false)), (30, (56, false)), (34, (3, false)), (97, (45, false)), (15, (47, true)), (42, (5, false)), (1, (4, true)), (32, (7, false)), (2, (6, true)), (38, (28, false)), (43, (30, false)), (100, (54, false)), (18, (55, true)), (68, (13, false)), (95, (22, false)), (112, (36, false)), (12, (38, true)), (108, (29, false)), (9, (27, true))], 117),
  ([(24, false), (42, true), (37, true), (46, true), (1, true)], [(22, (0, false)), (0, (2, true)), (21, (8, false)), (24, (26, false)), (27, (44, false)), (14, (43, true)), (30, (56, false)), (34, (3, false)), (97, (45, false)), (15, (47, true)), (42, (5, false)), (1, (4, true)), (32, (7, false)), (2, (6, true)), (35, (25, false)), (38, (28, false)), (43, (30, false)), (100, (54, false)), (18, (55, true)), (68, (13, false)), (95, (22, false)), (110, (31, false)), (10, (32, true)), (105, (29, false)), (9, (27, true)), (106, (36, false)), (12, (38, true))], 117)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(46, true), (37, true), (1, true), (25, true)], [(131, (54, false)), (136, (51, false)), (137, (42, false)), (138, (24, false)), (8, (26, true)), (24, (2, false)), (0, (0, true)), (19, (6, false)), (36, (5, false)), (99, (47, false)), (15, (45, true)), (40, (3, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (38, (28, false)), (45, (32, false)), (102, (56, false)), (18, (55, true)), (68, (13, false)), (95, (22, false)), (115, (36, false)), (12, (38, true)), (108, (29, false)), (9, (27, true)), (103, (30, false)), (10, (31, true)), (110, (43, false)), (14, (44, true))], 114),
  ([(55, false)], [(29, (1, false)), (68, (13, false)), (95, (22, false)), (101, (25, false)), (119, (37, false)), (125, (49, false)), (131, (54, false)), (136, (51, false)), (139, (46, true)), (41, (4, false)), (122, (52, false)), (17, (53, true)), (57, (11, false)), (66, (14, false)), (4, (12, true)), (58, (21, false)), (7, (23, true)), (61, (39, false)), (78, (17, false)), (90, (41, false)), (13, (40, true)), (50, (10, false)), (3, (9, true)), (46, (33, false)), (52, (48, false)), (16, (50, true)), (74, (16, false)), (5, (15, true)), (83, (19, false)), (87, (20, false)), (6, (18, true))], 93),
  ([(46, false)], [(41, (4, false)), (98, (25, false)), (116, (37, false)), (122, (52, false)), (131, (54, false)), (136, (51, false)), (17, (53, true)), (57, (11, false)), (66, (14, false)), (78, (17, false)), (123, (47, false)), (140, (55, false)), (18, (56, true)), (30, (2, false)), (96, (23, false)), (102, (26, false)), (8, (24, true)), (22, (0, false)), (0, (1, true)), (20, (7, false)), (26, (43, false)), (34, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (29, false)), (43, (30, false)), (97, (45, false)), (120, (38, false)), (12, (36, true)), (106, (27, false)), (9, (28, true)), (104, (31, false)), (10, (32, true)), (111, (44, false)), (14, (42, true))], 112),
  ([(52, false)], [(56, (10, false)), (65, (13, false)), (77, (16, false)), (122, (46, false)), (131, (54, false)), (136, (51, false)), (140, (55, false)), (18, (56, true)), (30, (2, false)), (69, (14, false)), (4, (12, true)), (58, (21, false)), (61, (39, false)), (96, (23, false)), (7, (22, true)), (89, (40, false)), (13, (41, true)), (51, (11, false)), (3, (9, true)), (46, (33, false)), (52, (48, false)), (75, (17, false)), (5, (15, true)), (84, (20, false)), (92, (49, false)), (16, (50, true)), (102, (26, false)), (120, (38, false))], 126)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([], [(131, (54, false)), (136, (51, false)), (140, (55, false)), (18, (56, true)), (30, (2, false)), (69, (14, false)), (96, (23, false)), (102, (26, false)), (120, (38, false)), (126, (50, false)), (141, (46, false)), (142, (52, false)), (17, (53, true)), (57, (11, false)), (78, (17, false)), (123, (47, false)), (15, (45, true)), (40, (3, false)), (97, (24, false)), (8, (25, true)), (23, (1, false)), (0, (0, true)), (19, (6, false)), (25, (42, false)), (35, (4, false)), (1, (5, true)), (33, (8, false)), (2, (7, true)), (39, (29, false)), (44, (31, false)), (115, (36, false)), (12, (37, true)), (107, (28, false)), (9, (27, true)), (103, (30, false)), (10, (32, true)), (111, (44, false)), (14, (43, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : check db4 steps4 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27181

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27181 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 8), (0, 14), (0, 18), (1, 2), (1, 8), (1, 9), (1, 15), (2, 10), (3, 11), (3, 13), (3, 16), (3, 17), (4, 7), (4, 13), (4, 17), (4, 18), (5, 11), (5, 13), (5, 17), (6, 11), (6, 13), (6, 16), (7, 13), (7, 16), (7, 18), (8, 15), (8, 18), (9, 10), (9, 12), (10, 14), (12, 14), (12, 15), (12, 18), (15, 17), (16, 18)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27181.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] _ PEqualNP.Outside.L_lib_27181.db0 (PEqualNP.Outside.L_lib_27181.steps0 ++ (PEqualNP.Outside.L_lib_27181.steps1 ++ (PEqualNP.Outside.L_lib_27181.steps2 ++ (PEqualNP.Outside.L_lib_27181.steps3 ++ PEqualNP.Outside.L_lib_27181.steps4)))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27181.append_checked _ _ _ PEqualNP.Outside.L_lib_27181.pass0 ?_
  refine PEqualNP.Outside.L_lib_27181.append_checked _ _ _ PEqualNP.Outside.L_lib_27181.pass1 ?_
  refine PEqualNP.Outside.L_lib_27181.append_checked _ _ _ PEqualNP.Outside.L_lib_27181.pass2 ?_
  refine PEqualNP.Outside.L_lib_27181.append_checked _ _ _ PEqualNP.Outside.L_lib_27181.pass3 ?_
  exact PEqualNP.Outside.L_lib_27181.pass4
