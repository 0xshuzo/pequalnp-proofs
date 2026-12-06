import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27186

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
  [(57, true), (58, true), (59, true)],
  [(0, false), (15, false)],
  [(1, false), (16, false)],
  [(2, false), (17, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (27, false)],
  [(1, false), (28, false)],
  [(2, false), (29, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (33, false)],
  [(4, false), (34, false)],
  [(5, false), (35, false)],
  [(3, false), (42, false)],
  [(4, false), (43, false)],
  [(5, false), (44, false)],
  [(6, false), (36, false)],
  [(7, false), (37, false)],
  [(8, false), (38, false)],
  [(6, false), (45, false)],
  [(7, false), (46, false)],
  [(8, false), (47, false)],
  [(6, false), (51, false)],
  [(7, false), (52, false)],
  [(8, false), (53, false)],
  [(9, false), (30, false)],
  [(10, false), (31, false)],
  [(11, false), (32, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(12, false), (21, false)],
  [(13, false), (22, false)],
  [(14, false), (23, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (42, false)],
  [(13, false), (43, false)],
  [(14, false), (44, false)],
  [(15, false), (18, false)],
  [(16, false), (19, false)],
  [(17, false), (20, false)],
  [(15, false), (21, false)],
  [(16, false), (22, false)],
  [(17, false), (23, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(18, false), (30, false)],
  [(19, false), (31, false)],
  [(20, false), (32, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(18, false), (45, false)],
  [(19, false), (46, false)],
  [(20, false), (47, false)],
  [(21, false), (33, false)],
  [(22, false), (34, false)],
  [(23, false), (35, false)],
  [(21, false), (48, false)],
  [(22, false), (49, false)],
  [(23, false), (50, false)],
  [(24, false), (36, false)],
  [(25, false), (37, false)],
  [(26, false), (38, false)],
  [(24, false), (51, false)],
  [(25, false), (52, false)],
  [(26, false), (53, false)],
  [(27, false), (45, false)],
  [(28, false), (46, false)],
  [(29, false), (47, false)],
  [(27, false), (51, false)],
  [(28, false), (52, false)],
  [(29, false), (53, false)],
  [(30, false), (45, false)],
  [(31, false), (46, false)],
  [(32, false), (47, false)],
  [(30, false), (54, false)],
  [(31, false), (55, false)],
  [(32, false), (56, false)],
  [(30, false), (57, false)],
  [(31, false), (58, false)],
  [(32, false), (59, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(33, false), (57, false)],
  [(34, false), (58, false)],
  [(35, false), (59, false)],
  [(39, false), (54, false)],
  [(40, false), (55, false)],
  [(41, false), (56, false)],
  [(42, false), (48, false)],
  [(43, false), (49, false)],
  [(44, false), (50, false)],
  [(42, false), (54, false)],
  [(43, false), (55, false)],
  [(44, false), (56, false)],
  [(42, false), (57, false)],
  [(43, false), (58, false)],
  [(44, false), (59, false)]
]

private def steps0 : List Step := [
  ([(40, false), (18, true), (24, true), (21, true), (30, true), (33, true), (9, true)], [(54, (10, false)), (3, (11, true)), (34, (5, false)), (52, (32, false)), (10, (31, true)), (30, (1, false)), (55, (41, false)), (58, (50, false)), (63, (13, false)), (78, (19, false)), (6, (20, true)), (70, (17, false)), (82, (38, false)), (85, (47, false)), (105, (46, false)), (15, (45, true)), (44, (6, false)), (98, (27, false)), (108, (55, false)), (111, (58, false)), (114, (34, false)), (11, (35, true)), (88, (23, false)), (7, (22, true)), (72, (16, false)), (5, (15, true)), (20, (0, false)), (0, (2, true)), (25, (26, false)), (8, (25, true)), (28, (29, false)), (9, (28, true)), (74, (36, false)), (12, (37, true)), (42, (7, false)), (2, (8, true)), (49, (53, false)), (90, (49, false)), (16, (48, true))], 93),
  ([(18, true), (21, true), (24, true), (30, true), (33, true), (9, true), (39, true)], [(131, (40, false)), (13, (41, true)), (55, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (10, (32, true)), (31, (2, false)), (57, (49, false)), (64, (14, false)), (79, (20, false)), (6, (19, true)), (69, (16, false)), (81, (37, false)), (84, (46, false)), (106, (47, false)), (15, (45, true)), (44, (6, false)), (98, (27, false)), (109, (56, false)), (112, (59, false)), (115, (35, false)), (11, (34, true)), (87, (22, false)), (7, (23, true)), (73, (17, false)), (5, (15, true)), (20, (0, false)), (0, (1, true)), (24, (25, false)), (8, (26, true)), (27, (28, false)), (9, (29, true)), (74, (36, false)), (12, (38, true)), (43, (8, false)), (2, (7, true)), (48, (52, false)), (91, (50, false)), (16, (48, true))], 94),
  ([(38, false), (9, true), (39, true), (33, true), (30, true), (21, true), (45, true), (15, true), (6, true)], [(43, (8, false)), (2, (7, true)), (42, (37, false)), (45, (46, false)), (15, (47, true)), (48, (52, false)), (76, (17, false)), (5, (16, true)), (21, (1, false)), (69, (19, false)), (72, (22, false)), (7, (23, true)), (61, (14, false)), (82, (20, false)), (6, (18, true)), (80, (36, false)), (88, (35, false)), (11, (34, true)), (36, (4, false)), (91, (50, false)), (94, (26, false)), (100, (29, false)), (106, (32, false)), (10, (31, true)), (51, (10, false)), (3, (11, true)), (34, (5, false)), (1, (3, true)), (38, (42, false)), (55, (41, false)), (13, (40, true)), (63, (13, false)), (4, (12, true)), (108, (55, false)), (111, (58, false))], 114),
  ([(48, false), (6, true), (33, true), (30, true), (39, true), (24, true)], [(56, (9, false)), (89, (21, false)), (122, (42, false)), (132, (18, true)), (68, (15, false)), (80, (36, false)), (83, (45, false)), (133, (38, false)), (12, (37, true)), (42, (7, false)), (2, (8, true)), (46, (47, false)), (15, (46, true)), (49, (53, false)), (75, (16, false)), (5, (17, true)), (22, (2, false)), (70, (20, false)), (73, (23, false)), (7, (22, true)), (60, (13, false)), (81, (19, false)), (87, (34, false)), (11, (35, true)), (37, (5, false)), (90, (49, false)), (93, (25, false)), (8, (26, true)), (99, (28, false)), (105, (31, false)), (10, (32, true)), (52, (11, false)), (3, (10, true)), (33, (4, false)), (1, (3, true)), (54, (40, false)), (13, (41, true)), (64, (14, false)), (4, (12, true)), (109, (56, false)), (112, (59, false))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(10, false), (48, true), (33, true), (42, true), (39, true)], [(33, (4, false)), (51, (31, false)), (54, (40, false)), (13, (41, true)), (55, (11, false)), (57, (49, false)), (16, (50, true)), (64, (14, false)), (91, (23, false)), (115, (35, false)), (11, (34, true)), (87, (22, false)), (7, (21, true)), (59, (12, false)), (4, (13, true)), (66, (43, false)), (14, (44, true)), (40, (5, false)), (1, (3, true)), (32, (9, false)), (71, (15, false)), (117, (58, false)), (121, (56, false))], 124),
  ([(34, false), (12, true), (42, true), (10, true), (39, true)], [(36, (4, false)), (87, (22, false)), (114, (40, false)), (13, (41, true)), (55, (11, false)), (3, (9, true)), (32, (3, false)), (1, (5, true)), (37, (35, false)), (40, (44, false)), (14, (43, true)), (50, (30, false)), (56, (48, false)), (64, (14, false)), (4, (13, true))], 66),
  ([(12, true), (48, true), (42, true), (39, true), (33, true)], [(135, (10, false)), (136, (34, false)), (11, (35, true)), (37, (5, false)), (88, (23, false)), (115, (41, false)), (13, (40, true)), (63, (13, false)), (4, (14, true)), (67, (44, false)), (14, (43, true)), (39, (4, false)), (1, (3, true)), (32, (9, false)), (3, (11, true)), (52, (32, false)), (58, (50, false)), (16, (49, true)), (90, (22, false)), (7, (21, true)), (71, (15, false)), (118, (59, false)), (120, (55, false))], 123),
  ([(35, false), (10, true), (42, true), (48, true), (21, true)], [(37, (5, false)), (88, (23, false)), (7, (22, true)), (60, (13, false)), (72, (16, false)), (87, (34, false)), (90, (49, false)), (16, (50, true)), (58, (11, false)), (3, (9, true)), (32, (3, false)), (1, (4, true)), (39, (43, false)), (14, (44, true)), (50, (30, false)), (53, (39, false)), (67, (14, false)), (4, (12, true)), (115, (41, false)), (13, (40, true)), (118, (59, false)), (120, (55, false))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(48, true), (39, true), (42, true), (33, true)], [(135, (10, false)), (137, (12, true)), (59, (21, false)), (138, (35, false)), (11, (34, true)), (36, (4, false)), (87, (22, false)), (7, (23, true)), (61, (14, false)), (73, (17, false)), (91, (50, false)), (16, (49, true)), (114, (40, false)), (13, (41, true)), (55, (11, false)), (3, (9, true)), (32, (3, false)), (1, (5, true)), (40, (44, false)), (14, (43, true)), (50, (30, false)), (66, (13, false)), (117, (58, false)), (121, (56, false))], 123),
  ([(15, false), (46, true), (19, true), (9, true), (1, true), (30, true), (33, true), (40, false)], [(20, (0, false)), (0, (2, true)), (22, (17, false)), (25, (26, false)), (28, (29, false)), (31, (32, false)), (10, (31, true)), (51, (10, false)), (3, (11, true)), (34, (5, false)), (55, (41, false)), (58, (50, false)), (63, (13, false)), (68, (18, false)), (6, (20, true)), (71, (21, false)), (74, (36, false)), (82, (38, false)), (12, (37, true)), (42, (7, false)), (75, (16, false)), (85, (47, false)), (15, (45, true)), (44, (6, false)), (2, (8, true)), (49, (53, false)), (93, (25, false)), (8, (24, true)), (95, (51, false)), (17, (52, true)), (98, (27, false)), (9, (28, true))], 102),
  ([(11, false), (39, true), (30, true), (33, true), (48, false)], [(34, (5, false)), (52, (32, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (55, (41, false)), (13, (40, true)), (56, (9, false)), (58, (50, false)), (63, (13, false)), (78, (19, false)), (89, (21, false)), (105, (46, false)), (108, (55, false)), (111, (58, false)), (114, (34, false)), (11, (35, true)), (88, (23, false)), (7, (22, true)), (72, (16, false)), (90, (49, false)), (118, (59, false)), (19, (57, true)), (122, (42, false)), (140, (15, false)), (5, (17, true)), (22, (2, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (70, (20, false)), (6, (18, true)), (76, (38, false)), (80, (36, false)), (12, (37, true)), (42, (7, false)), (83, (45, false)), (15, (47, true)), (46, (8, false)), (2, (6, true)), (47, (51, false)), (93, (25, false)), (8, (26, true)), (97, (53, false)), (17, (52, true)), (100, (29, false)), (9, (28, true))], 102),
  ([(16, false), (39, true), (30, true), (33, true), (48, false)], [(21, (1, false)), (56, (9, false)), (69, (19, false)), (72, (22, false)), (75, (37, false)), (89, (21, false)), (7, (23, true)), (61, (14, false)), (73, (17, false)), (88, (35, false)), (11, (34, true)), (36, (4, false)), (91, (50, false)), (114, (40, false)), (13, (41, true)), (55, (11, false)), (3, (10, true)), (51, (31, false)), (10, (32, true)), (31, (2, false)), (0, (0, true)), (20, (15, false)), (23, (24, false)), (26, (27, false)), (57, (49, false)), (79, (20, false)), (6, (18, true)), (80, (36, false)), (12, (38, true)), (43, (8, false)), (83, (45, false)), (94, (26, false)), (8, (25, true)), (96, (52, false)), (106, (47, false)), (15, (46, true)), (45, (7, false)), (2, (6, true)), (47, (51, false)), (17, (53, true)), (99, (28, false)), (9, (29, true))], 103)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(39, true), (30, true), (33, true), (42, true)], [(139, (48, true)), (56, (9, false)), (89, (21, false)), (141, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (10, (32, true)), (31, (2, false)), (54, (40, false)), (13, (41, true)), (57, (49, false)), (64, (14, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (115, (35, false)), (11, (34, true)), (87, (22, false)), (7, (23, true)), (73, (17, false)), (91, (50, false)), (117, (58, false)), (19, (57, true)), (142, (16, false)), (5, (15, true)), (20, (0, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (68, (18, false)), (6, (19, true)), (74, (36, false)), (81, (37, false)), (12, (38, true)), (43, (8, false)), (84, (46, false)), (15, (45, true)), (44, (6, false)), (2, (7, true)), (48, (52, false)), (94, (26, false)), (8, (24, true)), (95, (51, false)), (17, (53, true)), (98, (27, false)), (9, (29, true))], 103),
  ([(19, false), (2, true), (8, true), (26, true), (47, true), (17, true)], [(69, (16, false)), (5, (15, true)), (20, (0, false)), (0, (1, true)), (24, (25, false)), (8, (24, true)), (27, (28, false)), (30, (31, false)), (68, (18, false)), (71, (21, false)), (74, (36, false)), (81, (37, false)), (12, (38, true)), (82, (20, false)), (84, (46, false)), (15, (45, true)), (44, (6, false)), (2, (7, true)), (48, (52, false)), (95, (51, false)), (17, (53, true)), (98, (27, false)), (9, (29, true))], 103),
  ([(32, false), (26, true), (8, true), (17, true)], [(31, (2, false)), (52, (11, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (144, (19, false)), (6, (18, true)), (68, (15, false)), (5, (16, true)), (21, (1, false)), (0, (0, true)), (23, (24, false)), (8, (25, true)), (26, (27, false)), (29, (30, false)), (72, (22, false)), (75, (37, false)), (80, (36, false)), (12, (38, true)), (83, (45, false)), (15, (46, true)), (45, (7, false)), (2, (6, true)), (47, (51, false)), (96, (52, false)), (17, (53, true)), (99, (28, false)), (9, (29, true))], 103),
  ([(38, false), (21, true), (12, true), (42, true), (54, true), (30, true)], [(43, (8, false)), (76, (17, false)), (82, (20, false)), (94, (26, false)), (145, (32, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (78, (19, false)), (6, (18, true)), (68, (15, false)), (5, (16, true)), (72, (22, false)), (7, (23, true)), (61, (14, false)), (4, (13, true)), (63, (40, false)), (66, (43, false)), (14, (44, true)), (40, (5, false)), (75, (37, false)), (80, (36, false)), (83, (45, false)), (88, (35, false)), (91, (50, false)), (105, (46, false)), (15, (47, true)), (100, (29, false)), (108, (55, false)), (18, (56, true)), (111, (58, false)), (121, (41, false)), (13, (39, true)), (53, (9, false)), (3, (11, true)), (113, (33, false)), (11, (34, true)), (36, (4, false)), (1, (3, true))], 127)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(16, false), (21, true), (30, true), (42, true), (54, true), (12, true)], [(21, (1, false)), (69, (19, false)), (72, (22, false)), (7, (23, true)), (61, (14, false)), (4, (13, true)), (63, (40, false)), (66, (43, false)), (14, (44, true)), (40, (5, false)), (73, (17, false)), (75, (37, false)), (88, (35, false)), (91, (50, false)), (127, (56, false)), (18, (55, true)), (108, (31, false)), (10, (32, true)), (31, (2, false)), (0, (0, true)), (20, (15, false)), (23, (24, false)), (26, (27, false)), (52, (11, false)), (79, (20, false)), (6, (18, true)), (80, (36, false)), (12, (38, true)), (43, (8, false)), (83, (45, false)), (94, (26, false)), (8, (25, true)), (96, (52, false)), (106, (47, false)), (15, (46, true)), (45, (7, false)), (2, (6, true)), (47, (51, false)), (17, (53, true)), (99, (28, false)), (9, (29, true))], 103),
  ([(20, false), (1, true), (16, true), (46, true)], [(70, (17, false)), (5, (15, true)), (20, (0, false)), (0, (2, true)), (25, (26, false)), (28, (29, false)), (31, (32, false)), (68, (18, false)), (71, (21, false)), (74, (36, false)), (82, (38, false)), (12, (37, true)), (42, (7, false)), (81, (19, false)), (85, (47, false)), (15, (45, true)), (44, (6, false)), (2, (8, true)), (49, (53, false)), (93, (25, false)), (8, (24, true)), (95, (51, false)), (17, (52, true)), (98, (27, false)), (9, (28, true))], 102),
  ([(31, false), (38, true), (16, true)], [(30, (1, false)), (51, (10, false)), (78, (19, false)), (105, (46, false)), (108, (55, false)), (111, (58, false)), (148, (20, false)), (6, (18, true)), (68, (15, false)), (5, (17, true)), (22, (2, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (29, (30, false)), (73, (23, false)), (80, (36, false)), (12, (37, true)), (42, (7, false)), (83, (45, false)), (15, (47, true)), (46, (8, false)), (2, (6, true)), (47, (51, false)), (93, (25, false)), (8, (26, true)), (97, (53, false)), (17, (52, true)), (100, (29, false)), (9, (28, true))], 102),
  ([(21, true), (12, true), (42, true), (54, true), (30, true)], [(146, (38, false)), (147, (16, false)), (149, (31, false)), (10, (32, true)), (31, (2, false)), (52, (11, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (18, (55, true)), (112, (59, false)), (120, (40, false)), (126, (43, false)), (14, (44, true)), (40, (5, false)), (67, (14, false)), (4, (13, true)), (60, (22, false)), (7, (23, true)), (73, (17, false)), (5, (15, true)), (20, (0, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (68, (18, false)), (6, (19, true)), (74, (36, false)), (12, (37, true)), (42, (7, false))], 81)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(32, false), (42, true), (48, true), (54, true), (9, true)], [(31, (2, false)), (52, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (54, (40, false)), (57, (49, false)), (16, (50, true)), (79, (20, false)), (91, (23, false)), (106, (47, false)), (109, (56, false)), (18, (55, true)), (112, (59, false)), (124, (44, false)), (14, (43, true)), (66, (13, false))], 126),
  ([(57, false)], [(110, (30, false)), (116, (33, false)), (128, (42, false)), (143, (39, true)), (53, (9, false)), (62, (12, false)), (119, (54, false)), (150, (21, true)), (71, (15, false)), (89, (48, false)), (151, (32, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (3, (11, true)), (34, (5, false)), (55, (41, false)), (58, (50, false)), (16, (49, true)), (78, (19, false)), (90, (22, false)), (105, (46, false)), (108, (55, false)), (18, (56, true)), (111, (58, false)), (123, (43, false)), (14, (44, true)), (67, (14, false)), (4, (13, true)), (63, (40, false))], 127),
  ([(16, true), (31, false)], [(30, (1, false)), (51, (10, false)), (78, (19, false)), (105, (46, false)), (108, (55, false)), (111, (58, false)), (148, (20, false)), (6, (18, true)), (68, (15, false)), (5, (17, true)), (22, (2, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (29, (30, false)), (73, (23, false)), (76, (38, false)), (80, (36, false)), (12, (37, true)), (42, (7, false)), (83, (45, false)), (15, (47, true)), (46, (8, false)), (2, (6, true)), (47, (51, false)), (93, (25, false)), (8, (26, true)), (97, (53, false)), (17, (52, true)), (100, (29, false)), (9, (28, true))], 102),
  ([(21, false), (30, true), (49, true), (10, true), (42, true)], [(59, (12, false)), (71, (15, false)), (86, (33, false)), (89, (48, false)), (16, (50, true)), (58, (11, false)), (3, (9, true)), (32, (3, false)), (53, (39, false)), (91, (23, false)), (124, (44, false)), (14, (43, true)), (39, (4, false)), (1, (5, true)), (37, (35, false)), (11, (34, true)), (66, (13, false)), (4, (14, true)), (64, (41, false)), (13, (40, true)), (87, (22, false))], 114)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(18, false), (10, true), (4, true), (49, true), (42, true), (22, true), (54, true), (37, true)], [(68, (15, false)), (77, (30, false)), (80, (36, false)), (12, (38, true)), (43, (8, false)), (76, (17, false)), (5, (16, true)), (21, (1, false)), (69, (19, false)), (82, (20, false)), (83, (45, false)), (94, (26, false)), (145, (32, false)), (10, (31, true)), (105, (46, false)), (15, (47, true)), (100, (29, false)), (108, (55, false)), (18, (56, true)), (111, (58, false)), (121, (41, false)), (127, (44, false)), (14, (43, true)), (66, (13, false)), (152, (57, false)), (19, (59, true)), (118, (35, false)), (154, (21, false)), (7, (23, true)), (61, (14, false)), (4, (12, true)), (62, (39, false)), (13, (40, true)), (91, (50, false)), (16, (48, true)), (56, (9, false)), (3, (11, true)), (34, (5, false)), (1, (3, true)), (35, (33, false)), (11, (34, true))], 114),
  ([(31, false), (54, true), (49, true), (42, true), (4, true)], [(30, (1, false)), (51, (10, false)), (78, (19, false)), (105, (46, false)), (108, (55, false)), (18, (56, true)), (109, (32, false)), (111, (58, false)), (121, (41, false)), (127, (44, false)), (14, (43, true)), (66, (13, false)), (152, (57, false)), (19, (59, true)), (118, (35, false)), (153, (16, true)), (72, (22, false)), (75, (37, false)), (155, (18, false)), (6, (20, true)), (70, (17, false)), (82, (38, false)), (12, (36, true)), (41, (6, false)), (74, (15, false)), (85, (47, false)), (15, (45, true)), (92, (24, false)), (98, (27, false)), (104, (30, false)), (154, (21, false)), (7, (23, true)), (61, (14, false)), (4, (12, true)), (62, (39, false)), (13, (40, true)), (91, (50, false)), (16, (48, true)), (56, (9, false)), (3, (11, true)), (34, (5, false)), (1, (3, true)), (35, (33, false)), (11, (34, true))], 114),
  ([(33, false), (9, true), (41, true), (4, true)], [(35, (3, false)), (1, (5, true)), (34, (11, false)), (3, (10, true)), (37, (35, false)), (40, (44, false)), (51, (31, false)), (54, (40, false)), (13, (39, true)), (57, (49, false)), (62, (12, false)), (86, (21, false))], 113),
  ([(16, false), (45, true), (18, true), (0, true)], [(21, (1, false)), (0, (2, true)), (22, (17, false)), (25, (26, false)), (28, (29, false)), (31, (32, false)), (69, (19, false)), (6, (20, true)), (72, (22, false)), (75, (37, false)), (82, (38, false)), (12, (36, true)), (41, (6, false)), (74, (15, false)), (85, (47, false)), (15, (46, true)), (45, (7, false)), (2, (8, true)), (49, (53, false)), (92, (24, false)), (8, (25, true)), (96, (52, false)), (17, (51, true)), (99, (28, false)), (9, (27, true))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(54, true), (13, true), (35, true), (4, true), (32, true), (49, true), (42, true), (55, true)], [(18, (56, true)), (121, (41, false)), (127, (44, false)), (14, (43, true)), (129, (58, false)), (152, (57, false)), (19, (59, true)), (156, (31, false)), (10, (30, true)), (29, (0, false)), (50, (9, false)), (77, (18, false)), (104, (45, false)), (157, (33, false)), (11, (34, true)), (87, (22, false)), (114, (40, false)), (13, (39, true)), (62, (12, false)), (4, (14, true)), (61, (23, false)), (7, (21, true)), (71, (15, false)), (89, (48, false)), (16, (50, true)), (58, (11, false)), (3, (10, true)), (158, (16, false)), (5, (17, true)), (22, (2, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (70, (20, false)), (6, (19, true)), (76, (38, false)), (81, (37, false)), (12, (36, true)), (41, (6, false)), (84, (46, false)), (15, (47, true)), (46, (8, false)), (2, (7, true)), (48, (52, false)), (92, (24, false)), (8, (26, true)), (97, (53, false)), (17, (51, true)), (100, (29, false)), (9, (27, true))], 101),
  ([(43, false), (42, true), (32, true)], [(39, (4, false)), (66, (13, false)), (123, (49, false)), (126, (55, false)), (129, (58, false)), (152, (57, false)), (19, (59, true)), (118, (35, false)), (130, (44, false)), (159, (54, true)), (107, (30, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (78, (19, false)), (105, (46, false)), (119, (39, false)), (143, (33, true)), (35, (3, false)), (1, (5, true)), (34, (11, false)), (3, (9, true)), (56, (48, false)), (16, (50, true)), (86, (21, false)), (91, (23, false)), (7, (22, true)), (72, (16, false)), (87, (34, false)), (148, (20, false)), (6, (18, true)), (68, (15, false)), (5, (17, true)), (22, (2, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (76, (38, false)), (80, (36, false)), (12, (37, true)), (42, (7, false)), (83, (45, false)), (15, (47, true)), (46, (8, false)), (2, (6, true)), (47, (51, false)), (93, (25, false)), (8, (26, true)), (97, (53, false)), (17, (52, true)), (100, (29, false)), (9, (28, true))], 102),
  ([(33, false), (9, true), (40, true), (5, true)], [(35, (3, false)), (1, (4, true)), (33, (10, false)), (3, (11, true)), (36, (34, false)), (39, (43, false)), (52, (32, false)), (55, (41, false)), (13, (39, true)), (58, (50, false)), (62, (12, false)), (86, (21, false))], 113),
  ([(44, false), (32, true)], [(40, (5, false)), (67, (14, false)), (124, (50, false)), (127, (56, false)), (130, (59, false)), (152, (57, false)), (19, (58, true)), (111, (31, false)), (10, (30, true)), (29, (0, false)), (50, (9, false)), (77, (18, false)), (104, (45, false)), (107, (54, false)), (18, (55, true)), (117, (34, false)), (120, (40, false)), (126, (43, false)), (158, (16, false)), (161, (33, false)), (11, (35, true)), (88, (23, false)), (115, (41, false)), (13, (39, true)), (62, (12, false)), (4, (13, true)), (60, (22, false)), (7, (21, true)), (71, (15, false)), (5, (17, true)), (22, (2, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (70, (20, false)), (6, (19, true)), (76, (38, false)), (81, (37, false)), (12, (36, true)), (41, (6, false)), (84, (46, false)), (15, (47, true)), (46, (8, false)), (2, (7, true)), (48, (52, false)), (89, (48, false)), (16, (49, true)), (57, (10, false)), (3, (11, true)), (92, (24, false)), (8, (26, true)), (97, (53, false)), (17, (51, true)), (100, (29, false)), (9, (27, true))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(17, false), (45, true), (18, true), (0, true)], [(22, (2, false)), (0, (1, true)), (21, (16, false)), (24, (25, false)), (27, (28, false)), (30, (31, false)), (70, (20, false)), (6, (19, true)), (73, (23, false)), (76, (38, false)), (81, (37, false)), (12, (36, true)), (41, (6, false)), (74, (15, false)), (84, (46, false)), (15, (47, true)), (46, (8, false)), (2, (7, true)), (48, (52, false)), (92, (24, false)), (8, (26, true)), (97, (53, false)), (17, (51, true)), (100, (29, false)), (9, (27, true))], 101),
  ([(22, false), (5, true), (9, true), (44, true), (33, true)], [(60, (13, false)), (72, (16, false)), (87, (34, false)), (11, (35, true)), (88, (23, false)), (90, (49, false)), (115, (41, false)), (118, (59, false)), (152, (57, false)), (19, (58, true)), (111, (31, false)), (129, (43, false)), (14, (42, true)), (38, (3, false)), (1, (4, true)), (33, (10, false)), (3, (11, true)), (52, (32, false)), (10, (30, true)), (29, (0, false)), (58, (50, false)), (16, (48, true)), (65, (12, false)), (4, (14, true)), (77, (18, false)), (89, (21, false)), (104, (45, false)), (107, (54, false))], 122),
  ([(5, true), (12, true), (33, true), (44, true), (21, true), (9, true)], [(152, (57, false)), (164, (22, false)), (7, (23, true)), (61, (14, false)), (4, (13, true)), (63, (40, false)), (66, (43, false)), (14, (42, true)), (38, (3, false)), (1, (4, true)), (33, (10, false)), (3, (11, true)), (36, (34, false)), (11, (35, true)), (52, (32, false)), (55, (41, false)), (13, (39, true)), (58, (50, false)), (73, (17, false))], 88),
  ([(12, true), (21, true), (44, true), (33, true), (9, true)], [(152, (57, false)), (165, (5, true)), (34, (11, false)), (3, (10, true)), (33, (4, false)), (37, (35, false)), (11, (34, true)), (51, (31, false)), (54, (40, false)), (57, (49, false)), (87, (22, false)), (7, (23, true)), (61, (14, false)), (4, (13, true)), (66, (43, false)), (14, (42, true)), (38, (3, false)), (73, (17, false)), (91, (50, false)), (16, (48, true)), (117, (58, false)), (19, (59, true)), (112, (32, false)), (10, (30, true)), (29, (0, false)), (77, (18, false)), (104, (45, false)), (107, (54, false))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(42, true), (32, true)], [(152, (57, false)), (160, (43, false)), (14, (44, true)), (40, (5, false)), (67, (14, false)), (124, (50, false)), (127, (56, false)), (130, (59, false)), (19, (58, true)), (111, (31, false)), (10, (30, true)), (29, (0, false)), (50, (9, false)), (77, (18, false)), (104, (45, false)), (107, (54, false)), (18, (55, true)), (117, (34, false)), (120, (40, false)), (158, (16, false)), (161, (33, false)), (11, (35, true)), (88, (23, false)), (115, (41, false)), (13, (39, true)), (62, (12, false)), (4, (13, true)), (60, (22, false)), (7, (21, true)), (71, (15, false)), (5, (17, true)), (22, (2, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (70, (20, false)), (6, (19, true)), (76, (38, false)), (81, (37, false)), (12, (36, true)), (41, (6, false)), (84, (46, false)), (15, (47, true)), (46, (8, false)), (2, (7, true)), (48, (52, false)), (89, (48, false)), (16, (49, true)), (57, (10, false)), (3, (11, true)), (92, (24, false)), (8, (26, true)), (97, (53, false)), (17, (51, true)), (100, (29, false)), (9, (27, true))], 101),
  ([(30, false), (15, true)], [(29, (0, false)), (50, (9, false)), (77, (18, false)), (104, (45, false)), (107, (54, false)), (110, (57, false)), (158, (16, false)), (5, (17, true)), (22, (2, false)), (0, (1, true)), (24, (25, false)), (27, (28, false)), (30, (31, false)), (70, (20, false)), (6, (19, true)), (73, (23, false)), (76, (38, false)), (81, (37, false)), (12, (36, true)), (41, (6, false)), (84, (46, false)), (15, (47, true)), (46, (8, false)), (2, (7, true)), (48, (52, false)), (92, (24, false)), (8, (26, true)), (97, (53, false)), (17, (51, true)), (100, (29, false)), (9, (27, true))], 101),
  ([(9, true), (33, true), (32, true)], [(152, (57, false)), (162, (44, false)), (167, (42, true)), (38, (3, false)), (65, (12, false)), (122, (48, false)), (125, (54, false)), (166, (21, true)), (71, (15, false)), (168, (30, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (3, (11, true)), (34, (5, false)), (1, (4, true)), (36, (34, false)), (11, (35, true)), (39, (43, false)), (55, (41, false)), (58, (50, false)), (16, (49, true)), (78, (19, false)), (88, (23, false)), (90, (22, false)), (105, (46, false)), (108, (55, false)), (18, (56, true)), (111, (58, false)), (19, (59, true))], 118),
  ([(33, true), (32, true)], [(152, (57, false)), (162, (44, false)), (167, (42, true)), (38, (3, false)), (65, (12, false)), (122, (48, false)), (125, (54, false)), (169, (9, true)), (50, (30, false)), (10, (31, true)), (30, (1, false)), (51, (10, false)), (53, (39, false)), (78, (19, false)), (105, (46, false)), (108, (55, false)), (18, (56, true)), (111, (58, false)), (19, (59, true)), (118, (35, false)), (11, (34, true)), (36, (4, false)), (1, (5, true)), (34, (11, false)), (87, (22, false)), (114, (40, false)), (13, (41, true)), (64, (14, false)), (4, (13, true)), (66, (43, false))], 121)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(31, false), (12, true), (39, true), (21, true), (54, true)], [(30, (1, false)), (51, (10, false)), (78, (19, false)), (105, (46, false)), (108, (55, false)), (18, (56, true)), (109, (32, false)), (111, (58, false)), (121, (41, false)), (13, (40, true)), (63, (13, false)), (4, (14, true)), (61, (23, false)), (7, (22, true)), (67, (44, false)), (72, (16, false)), (87, (34, false)), (90, (49, false)), (148, (20, false)), (6, (18, true)), (68, (15, false)), (5, (17, true)), (22, (2, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (29, (30, false)), (76, (38, false)), (80, (36, false)), (12, (37, true)), (42, (7, false)), (83, (45, false)), (15, (47, true)), (46, (8, false)), (2, (6, true)), (47, (51, false)), (93, (25, false)), (8, (26, true)), (97, (53, false)), (17, (52, true)), (100, (29, false)), (9, (28, true))], 102),
  ([(23, false), (9, true), (39, true), (48, true), (12, true)], [(61, (14, false)), (4, (13, true)), (60, (22, false)), (63, (40, false)), (13, (41, true)), (55, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (57, (49, false)), (16, (50, true)), (66, (43, false)), (73, (17, false)), (88, (35, false))], 91),
  ([(32, true)], [(152, (57, false)), (162, (44, false)), (167, (42, true)), (38, (3, false)), (65, (12, false)), (122, (48, false)), (125, (54, false)), (170, (33, true)), (86, (21, false)), (113, (39, false)), (171, (31, false)), (10, (30, true)), (29, (0, false)), (50, (9, false)), (77, (18, false)), (104, (45, false)), (158, (16, false)), (163, (17, false)), (5, (15, true)), (74, (36, false)), (172, (23, false)), (7, (22, true)), (60, (13, false)), (4, (14, true)), (64, (41, false)), (13, (40, true)), (54, (10, false)), (3, (11, true)), (34, (5, false)), (1, (4, true)), (36, (34, false)), (39, (43, false)), (58, (50, false)), (16, (49, true))], 90),
  ([(39, true), (12, true), (9, true)], [(152, (57, false)), (173, (32, true)), (31, (2, false)), (52, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (54, (40, false)), (13, (41, true)), (57, (49, false)), (64, (14, false)), (4, (13, true)), (60, (22, false)), (66, (43, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (115, (35, false)), (117, (34, false)), (11, (33, true)), (35, (3, false)), (1, (5, true)), (40, (44, false)), (14, (42, true)), (86, (21, false)), (7, (23, true)), (73, (17, false)), (91, (50, false)), (16, (48, true))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(12, true), (9, true)], [(152, (57, false)), (173, (32, true)), (31, (2, false)), (52, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (54, (40, false)), (57, (49, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (117, (34, false)), (129, (43, false)), (174, (39, true)), (113, (33, false)), (11, (35, true)), (37, (5, false)), (1, (3, true)), (38, (42, false)), (14, (44, true)), (67, (14, false)), (4, (13, true)), (60, (22, false)), (88, (23, false)), (7, (21, true)), (71, (15, false)), (89, (48, false)), (16, (50, true)), (115, (41, false)), (119, (54, false)), (18, (55, true))], 124),
  ([(9, true)], [(152, (57, false)), (173, (32, true)), (31, (2, false)), (52, (11, false)), (3, (10, true)), (33, (4, false)), (51, (31, false)), (54, (40, false)), (57, (49, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (117, (34, false)), (129, (43, false)), (175, (12, true)), (59, (21, false)), (62, (39, false)), (13, (41, true)), (64, (14, false)), (65, (42, false)), (14, (44, true)), (40, (5, false)), (1, (3, true)), (35, (33, false)), (11, (35, true)), (88, (23, false)), (7, (22, true)), (60, (13, false)), (72, (16, false))], 115),
  ([(38, false)], [(43, (8, false)), (76, (17, false)), (82, (20, false)), (94, (26, false)), (145, (32, false)), (152, (57, false)), (162, (44, false)), (167, (42, true)), (38, (3, false)), (65, (12, false)), (122, (48, false)), (125, (54, false)), (170, (33, true)), (86, (21, false)), (113, (39, false)), (171, (31, false)), (10, (30, true)), (29, (0, false)), (50, (9, false)), (77, (18, false)), (6, (19, true)), (69, (16, false)), (5, (15, true)), (74, (36, false)), (81, (37, false)), (84, (46, false)), (104, (45, false)), (15, (47, true)), (100, (29, false)), (172, (23, false)), (7, (22, true)), (60, (13, false)), (4, (14, true)), (64, (41, false)), (13, (40, true)), (54, (10, false)), (3, (11, true)), (34, (5, false)), (1, (4, true)), (36, (34, false)), (39, (43, false)), (58, (50, false)), (16, (49, true))], 90),
  ([(15, false)], [(20, (0, false)), (68, (18, false)), (71, (21, false)), (74, (36, false)), (152, (57, false)), (173, (32, true)), (31, (2, false)), (0, (1, true)), (21, (16, false)), (24, (25, false)), (27, (28, false)), (30, (31, false)), (52, (11, false)), (79, (20, false)), (6, (19, true)), (81, (37, false)), (12, (38, true)), (43, (8, false)), (76, (17, false)), (84, (46, false)), (94, (26, false)), (8, (24, true)), (95, (51, false)), (106, (47, false)), (15, (45, true)), (44, (6, false)), (2, (7, true)), (48, (52, false)), (17, (53, true)), (98, (27, false)), (9, (29, true))], 103)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(16, false)], [(21, (1, false)), (69, (19, false)), (72, (22, false)), (75, (37, false)), (152, (57, false)), (173, (32, true)), (31, (2, false)), (0, (0, true)), (20, (15, false)), (23, (24, false)), (26, (27, false)), (29, (30, false)), (52, (11, false)), (79, (20, false)), (6, (18, true)), (80, (36, false)), (12, (38, true)), (43, (8, false)), (76, (17, false)), (83, (45, false)), (94, (26, false)), (8, (25, true)), (96, (52, false)), (106, (47, false)), (15, (46, true)), (45, (7, false)), (2, (6, true)), (47, (51, false)), (17, (53, true)), (99, (28, false)), (9, (29, true))], 103),
  ([(12, false)], [(59, (21, false)), (62, (39, false)), (65, (42, false)), (152, (57, false)), (167, (32, true)), (31, (2, false)), (52, (11, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (111, (31, false)), (117, (34, false)), (129, (43, false)), (14, (44, true)), (40, (5, false)), (67, (14, false)), (124, (50, false)), (176, (9, true)), (32, (3, false)), (1, (4, true)), (33, (10, false)), (50, (30, false)), (56, (48, false)), (16, (49, true)), (90, (22, false)), (7, (23, true)), (73, (17, false)), (88, (35, false)), (11, (33, true)), (177, (38, false)), (178, (15, false)), (5, (16, true)), (21, (1, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (69, (19, false)), (6, (18, true)), (75, (37, false)), (12, (36, true)), (41, (6, false))], 80),
  ([(42, true)], [(152, (57, false)), (167, (32, true)), (31, (2, false)), (52, (11, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (111, (31, false)), (117, (34, false)), (129, (43, false)), (14, (44, true)), (40, (5, false)), (67, (14, false)), (124, (50, false)), (176, (9, true)), (32, (3, false)), (1, (4, true)), (33, (10, false)), (50, (30, false)), (53, (39, false)), (56, (48, false)), (16, (49, true)), (90, (22, false)), (139, (33, true)), (86, (21, false)), (7, (23, true)), (73, (17, false)), (88, (35, false)), (177, (38, false)), (178, (15, false)), (5, (16, true)), (21, (1, false)), (0, (0, true)), (23, (24, false)), (26, (27, false)), (69, (19, false)), (6, (18, true)), (75, (37, false)), (12, (36, true)), (41, (6, false))], 80),
  ([], [(152, (57, false)), (173, (32, true)), (31, (2, false)), (52, (11, false)), (79, (20, false)), (106, (47, false)), (109, (56, false)), (112, (59, false)), (19, (58, true)), (111, (31, false)), (117, (34, false)), (129, (43, false)), (176, (9, true)), (32, (3, false)), (50, (30, false)), (53, (39, false)), (56, (48, false)), (177, (38, false)), (178, (15, false)), (179, (16, false)), (5, (17, true)), (73, (23, false)), (180, (12, false)), (181, (42, true)), (125, (54, false)), (18, (55, true)), (120, (40, false)), (13, (41, true)), (64, (14, false)), (4, (13, true)), (60, (22, false)), (7, (21, true)), (86, (33, false)), (11, (35, true)), (37, (5, false)), (1, (4, true)), (33, (10, false))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : check db12 steps12 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27186

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27186 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 8), (0, 9), (0, 10), (1, 3), (1, 11), (1, 14), (2, 12), (2, 15), (2, 17), (3, 10), (3, 13), (3, 16), (4, 7), (4, 13), (4, 14), (5, 6), (5, 7), (5, 12), (6, 10), (6, 12), (6, 15), (7, 11), (7, 16), (8, 12), (8, 17), (9, 15), (9, 17), (10, 15), (10, 18), (10, 19), (11, 13), (11, 19), (13, 18), (14, 16), (14, 18), (14, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27186.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] _ PEqualNP.Outside.L_lib_27186.db0 (PEqualNP.Outside.L_lib_27186.steps0 ++ (PEqualNP.Outside.L_lib_27186.steps1 ++ (PEqualNP.Outside.L_lib_27186.steps2 ++ (PEqualNP.Outside.L_lib_27186.steps3 ++ (PEqualNP.Outside.L_lib_27186.steps4 ++ (PEqualNP.Outside.L_lib_27186.steps5 ++ (PEqualNP.Outside.L_lib_27186.steps6 ++ (PEqualNP.Outside.L_lib_27186.steps7 ++ (PEqualNP.Outside.L_lib_27186.steps8 ++ (PEqualNP.Outside.L_lib_27186.steps9 ++ (PEqualNP.Outside.L_lib_27186.steps10 ++ (PEqualNP.Outside.L_lib_27186.steps11 ++ PEqualNP.Outside.L_lib_27186.steps12)))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass0 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass1 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass2 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass3 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass4 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass5 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass6 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass7 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass8 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass9 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass10 ?_
  refine PEqualNP.Outside.L_lib_27186.append_checked _ _ _ PEqualNP.Outside.L_lib_27186.pass11 ?_
  exact PEqualNP.Outside.L_lib_27186.pass12
