import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27120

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
  [(0, false), (9, false)],
  [(1, false), (10, false)],
  [(2, false), (11, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(0, false), (42, false)],
  [(1, false), (43, false)],
  [(2, false), (44, false)],
  [(3, false), (12, false)],
  [(4, false), (13, false)],
  [(5, false), (14, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(3, false), (36, false)],
  [(4, false), (37, false)],
  [(5, false), (38, false)],
  [(6, false), (15, false)],
  [(7, false), (16, false)],
  [(8, false), (17, false)],
  [(6, false), (18, false)],
  [(7, false), (19, false)],
  [(8, false), (20, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(12, false), (15, false)],
  [(13, false), (16, false)],
  [(14, false), (17, false)],
  [(12, false), (18, false)],
  [(13, false), (19, false)],
  [(14, false), (20, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (39, false)],
  [(16, false), (40, false)],
  [(17, false), (41, false)],
  [(18, false), (21, false)],
  [(19, false), (22, false)],
  [(20, false), (23, false)],
  [(18, false), (24, false)],
  [(19, false), (25, false)],
  [(20, false), (26, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(21, false), (33, false)],
  [(22, false), (34, false)],
  [(23, false), (35, false)],
  [(21, false), (39, false)],
  [(22, false), (40, false)],
  [(23, false), (41, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(24, false), (30, false)],
  [(25, false), (31, false)],
  [(26, false), (32, false)],
  [(27, false), (30, false)],
  [(28, false), (31, false)],
  [(29, false), (32, false)],
  [(30, false), (36, false)],
  [(31, false), (37, false)],
  [(32, false), (38, false)],
  [(33, false), (42, false)],
  [(34, false), (43, false)],
  [(35, false), (44, false)]
]

private def steps0 : List Step := [
  ([(34, false), (30, true), (3, true), (18, true), (21, true), (15, true)], [(49, (10, false)), (61, (16, false)), (5, (17, true)), (38, (8, false)), (47, (11, false)), (3, (9, true)), (15, (0, false)), (48, (33, false)), (53, (14, false)), (62, (35, false)), (65, (41, false)), (76, (22, false)), (7, (23, true)), (68, (20, false)), (6, (19, true)), (28, (4, false)), (1, (5, true)), (32, (29, false)), (35, (38, false)), (40, (7, false)), (2, (6, true)), (42, (24, false)), (55, (13, false)), (4, (12, true)), (57, (27, false)), (9, (28, true)), (70, (25, false)), (8, (26, true)), (73, (37, false)), (12, (36, true)), (83, (44, false)), (86, (32, false)), (10, (31, true))], 88),
  ([(36, false), (15, true), (21, true), (33, true)], [(33, (3, false)), (72, (18, false)), (90, (30, false)), (96, (34, false)), (11, (35, true)), (50, (11, false)), (62, (17, false)), (5, (16, true)), (37, (7, false)), (46, (10, false)), (3, (9, true)), (15, (0, false)), (52, (13, false)), (64, (40, false)), (77, (23, false)), (7, (22, true)), (67, (19, false)), (6, (20, true)), (29, (5, false)), (1, (4, true)), (31, (28, false)), (34, (37, false)), (41, (8, false)), (2, (6, true)), (42, (24, false)), (56, (14, false)), (4, (12, true)), (57, (27, false)), (9, (29, true)), (71, (26, false)), (8, (25, true)), (74, (38, false)), (82, (43, false)), (85, (31, false)), (10, (32, true))], 89),
  ([(35, false), (14, true), (18, true), (36, true), (21, true), (15, true)], [(50, (11, false)), (62, (17, false)), (5, (16, true)), (37, (7, false)), (46, (10, false)), (3, (9, true)), (15, (0, false)), (48, (33, false)), (52, (13, false)), (4, (12, true)), (24, (3, false)), (57, (27, false)), (61, (34, false)), (64, (40, false)), (77, (23, false)), (7, (22, true)), (67, (19, false)), (6, (20, true)), (29, (5, false)), (1, (4, true)), (31, (28, false)), (9, (29, true)), (34, (37, false)), (12, (38, true)), (41, (8, false)), (2, (6, true)), (42, (24, false)), (71, (26, false)), (8, (25, true))], 74),
  ([(14, true), (18, true), (21, true), (33, true), (15, true)], [(97, (36, false)), (98, (35, false)), (11, (34, true)), (49, (10, false)), (61, (16, false)), (5, (17, true)), (38, (8, false)), (47, (11, false)), (3, (9, true)), (15, (0, false)), (65, (41, false)), (76, (22, false)), (7, (23, true)), (68, (20, false)), (6, (19, true)), (28, (4, false)), (40, (7, false)), (2, (6, true)), (42, (24, false)), (55, (13, false)), (4, (12, true)), (24, (3, false)), (1, (5, true)), (32, (29, false)), (35, (38, false)), (12, (37, true)), (57, (27, false)), (9, (28, true)), (70, (25, false)), (8, (26, true))], 73)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(18, true), (15, true), (33, true), (21, true)], [(97, (36, false)), (99, (14, true)), (26, (5, false)), (53, (17, false)), (5, (16, true)), (37, (7, false)), (46, (10, false)), (52, (13, false)), (56, (20, false)), (6, (19, true)), (28, (4, false)), (1, (3, true)), (24, (12, false)), (30, (27, false)), (59, (29, false)), (9, (28, true)), (61, (34, false)), (11, (35, true)), (50, (11, false)), (3, (9, true)), (15, (0, false)), (64, (40, false)), (67, (22, false)), (7, (23, true)), (70, (25, false)), (73, (37, false)), (12, (38, true))], 77),
  ([(17, false), (36, true), (3, true), (24, true), (12, true), (6, true)], [(38, (8, false)), (2, (7, true)), (37, (16, false)), (40, (19, false)), (43, (25, false)), (8, (26, true)), (47, (11, false)), (53, (14, false)), (4, (13, true)), (25, (4, false)), (1, (5, true)), (29, (20, false)), (6, (18, true)), (32, (29, false)), (35, (38, false)), (12, (37, true)), (58, (28, false)), (9, (27, true)), (62, (35, false)), (65, (41, false)), (66, (21, false)), (86, (32, false)), (87, (30, false)), (10, (31, true))], 91),
  ([(15, true), (33, true), (21, true)], [(97, (36, false)), (100, (18, true)), (27, (3, false)), (39, (6, false)), (54, (12, false)), (69, (24, false)), (101, (17, false)), (5, (16, true)), (37, (7, false)), (2, (8, true)), (41, (20, false)), (44, (26, false)), (8, (25, true)), (46, (10, false)), (52, (13, false)), (4, (14, true)), (26, (5, false)), (1, (4, true)), (28, (19, false)), (31, (28, false)), (34, (37, false)), (12, (38, true)), (59, (29, false)), (9, (27, true)), (61, (34, false)), (11, (35, true)), (50, (11, false)), (3, (9, true)), (15, (0, false)), (64, (40, false)), (77, (23, false)), (7, (22, true)), (82, (43, false)), (85, (31, false)), (87, (30, false)), (10, (32, true))], 92),
  ([(22, false), (0, true), (9, true), (39, true), (33, true)], [(67, (19, false)), (76, (34, false)), (11, (35, true)), (50, (11, false)), (3, (10, true)), (16, (1, false)), (0, (2, true)), (20, (41, false)), (13, (40, true)), (23, (44, false)), (46, (16, false)), (62, (17, false)), (5, (15, true)), (36, (6, false)), (51, (12, false)), (77, (23, false))], 79)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(42, false)], [(21, (0, false)), (81, (21, false)), (93, (33, false)), (102, (15, true)), (36, (6, false)), (45, (9, false)), (51, (12, false)), (63, (39, false)), (103, (22, false)), (7, (23, true)), (68, (20, false)), (77, (35, false)), (11, (34, true)), (49, (10, false)), (3, (11, true)), (17, (2, false)), (0, (1, true)), (19, (40, false)), (13, (41, true)), (22, (43, false)), (47, (17, false)), (61, (16, false))], 80),
  ([(23, false), (33, true)], [(68, (20, false)), (77, (35, false)), (11, (34, true)), (49, (10, false)), (61, (16, false)), (76, (22, false)), (80, (41, false)), (83, (44, false)), (94, (43, false)), (14, (42, true)), (21, (0, false)), (81, (21, false)), (102, (15, true)), (36, (6, false)), (45, (9, false)), (3, (11, true)), (17, (2, false)), (0, (1, true)), (19, (40, false)), (13, (39, true)), (47, (17, false)), (51, (12, false))], 63),
  ([(14, false), (6, true), (18, true)], [(26, (5, false)), (53, (17, false)), (56, (20, false)), (6, (19, true)), (28, (4, false)), (1, (3, true)), (24, (12, false)), (30, (27, false)), (33, (36, false)), (40, (7, false)), (2, (8, true)), (44, (26, false)), (55, (13, false)), (59, (29, false)), (9, (28, true)), (67, (22, false)), (70, (25, false)), (8, (24, true)), (73, (37, false)), (12, (38, true)), (84, (30, false)), (88, (31, false)), (10, (32, true))], 92),
  ([(15, false), (18, true)], [(36, (6, false)), (45, (9, false)), (51, (12, false)), (60, (33, false)), (63, (39, false)), (104, (42, false)), (105, (23, false)), (106, (14, false)), (4, (13, true)), (25, (4, false)), (52, (16, false)), (55, (19, false)), (6, (20, true)), (29, (5, false)), (1, (3, true)), (30, (27, false)), (33, (36, false)), (41, (8, false)), (2, (7, true)), (43, (25, false)), (58, (28, false)), (9, (29, true)), (71, (26, false)), (8, (24, true)), (74, (38, false)), (12, (37, true)), (84, (30, false)), (89, (32, false)), (10, (31, true))], 91)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(34, false), (23, true)], [(49, (10, false)), (61, (16, false)), (76, (22, false)), (7, (21, true)), (66, (18, false)), (75, (33, false)), (78, (39, false)), (81, (42, false)), (94, (43, false)), (14, (44, true)), (23, (2, false)), (95, (35, false)), (107, (15, false)), (5, (17, true)), (38, (8, false)), (47, (11, false)), (3, (9, true)), (15, (0, false)), (0, (1, true)), (19, (40, false)), (13, (41, true)), (53, (14, false))], 65),
  ([(33, true)], [(104, (42, false)), (105, (23, false)), (108, (34, false)), (11, (35, true)), (50, (11, false)), (62, (17, false)), (95, (44, false)), (14, (43, true)), (22, (1, false)), (82, (22, false)), (7, (21, true)), (66, (18, false)), (78, (39, false)), (107, (15, false)), (5, (16, true)), (37, (7, false)), (46, (10, false)), (3, (9, true)), (15, (0, false)), (0, (2, true)), (20, (41, false)), (13, (40, true)), (52, (13, false))], 64),
  ([(16, false), (38, true), (5, true), (26, true), (14, true), (8, true)], [(37, (7, false)), (2, (6, true)), (36, (15, false)), (39, (18, false)), (42, (24, false)), (8, (25, true)), (46, (10, false)), (52, (13, false)), (4, (12, true)), (24, (3, false)), (1, (4, true)), (28, (19, false)), (6, (20, true)), (31, (28, false)), (34, (37, false)), (12, (36, true)), (57, (27, false)), (9, (29, true)), (61, (34, false)), (64, (40, false)), (68, (23, false)), (85, (31, false)), (89, (32, false)), (10, (30, true))], 90),
  ([(22, false), (18, true)], [(67, (19, false)), (6, (20, true)), (29, (5, false)), (41, (8, false)), (56, (14, false)), (68, (23, false)), (71, (26, false)), (74, (38, false)), (76, (34, false)), (79, (40, false)), (82, (43, false)), (104, (42, false)), (14, (44, true)), (23, (2, false)), (95, (35, false)), (11, (33, true)), (48, (9, false)), (60, (15, false)), (75, (21, false)), (110, (16, false)), (5, (17, true)), (47, (11, false)), (3, (10, true)), (16, (1, false)), (0, (0, true)), (18, (39, false)), (13, (41, true))], 65)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(17, false), (37, true), (4, true), (25, true), (13, true), (7, true)], [(38, (8, false)), (2, (6, true)), (36, (15, false)), (39, (18, false)), (42, (24, false)), (8, (26, true)), (47, (11, false)), (53, (14, false)), (4, (12, true)), (24, (3, false)), (1, (5, true)), (29, (20, false)), (6, (19, true)), (32, (29, false)), (35, (38, false)), (12, (36, true)), (57, (27, false)), (9, (28, true)), (62, (35, false)), (65, (41, false)), (67, (22, false)), (86, (32, false)), (88, (31, false)), (10, (30, true))], 90),
  ([(18, true)], [(104, (42, false)), (107, (15, false)), (109, (33, true)), (48, (9, false)), (75, (21, false)), (111, (22, false)), (7, (23, true)), (68, (20, false)), (6, (19, true)), (28, (4, false)), (40, (7, false)), (55, (13, false)), (70, (25, false)), (73, (37, false)), (77, (35, false)), (80, (41, false)), (83, (44, false)), (14, (43, true)), (22, (1, false)), (94, (34, false)), (112, (17, false)), (5, (16, true)), (46, (10, false)), (3, (11, true)), (17, (2, false)), (0, (0, true)), (18, (39, false)), (13, (40, true))], 64),
  ([], [(104, (42, false)), (109, (33, true)), (48, (9, false)), (60, (15, false)), (75, (21, false)), (113, (18, true)), (27, (3, false)), (39, (6, false)), (54, (12, false)), (69, (24, false)), (72, (36, false)), (101, (17, false)), (5, (16, true)), (37, (7, false)), (2, (8, true)), (41, (20, false)), (44, (26, false)), (8, (25, true)), (46, (10, false)), (3, (11, true)), (17, (2, false)), (50, (35, false)), (52, (13, false)), (4, (14, true)), (26, (5, false)), (1, (4, true)), (28, (19, false)), (31, (28, false)), (34, (37, false)), (12, (38, true)), (59, (29, false)), (9, (27, true)), (61, (34, false)), (64, (40, false)), (85, (31, false)), (87, (30, false)), (10, (32, true))], 92)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : check db4 steps4 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27120

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27120 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 13), (0, 14), (1, 4), (1, 6), (1, 9), (1, 12), (2, 5), (2, 6), (2, 8), (3, 5), (3, 11), (4, 5), (4, 6), (4, 9), (5, 11), (5, 13), (6, 7), (6, 8), (6, 12), (7, 11), (7, 13), (7, 14), (8, 10), (9, 10), (10, 12), (11, 14)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27120.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] _ PEqualNP.Outside.L_lib_27120.db0 (PEqualNP.Outside.L_lib_27120.steps0 ++ (PEqualNP.Outside.L_lib_27120.steps1 ++ (PEqualNP.Outside.L_lib_27120.steps2 ++ (PEqualNP.Outside.L_lib_27120.steps3 ++ PEqualNP.Outside.L_lib_27120.steps4)))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27120.append_checked _ _ _ PEqualNP.Outside.L_lib_27120.pass0 ?_
  refine PEqualNP.Outside.L_lib_27120.append_checked _ _ _ PEqualNP.Outside.L_lib_27120.pass1 ?_
  refine PEqualNP.Outside.L_lib_27120.append_checked _ _ _ PEqualNP.Outside.L_lib_27120.pass2 ?_
  refine PEqualNP.Outside.L_lib_27120.append_checked _ _ _ PEqualNP.Outside.L_lib_27120.pass3 ?_
  exact PEqualNP.Outside.L_lib_27120.pass4
