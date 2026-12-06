import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27221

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
  [(60, true), (61, true), (62, true)],
  [(63, true), (64, true), (65, true)],
  [(0, false), (48, false)],
  [(1, false), (49, false)],
  [(2, false), (50, false)],
  [(0, false), (60, false)],
  [(1, false), (61, false)],
  [(2, false), (62, false)],
  [(0, false), (63, false)],
  [(1, false), (64, false)],
  [(2, false), (65, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (42, false)],
  [(4, false), (43, false)],
  [(5, false), (44, false)],
  [(6, false), (39, false)],
  [(7, false), (40, false)],
  [(8, false), (41, false)],
  [(6, false), (42, false)],
  [(7, false), (43, false)],
  [(8, false), (44, false)],
  [(6, false), (48, false)],
  [(7, false), (49, false)],
  [(8, false), (50, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(9, false), (45, false)],
  [(10, false), (46, false)],
  [(11, false), (47, false)],
  [(9, false), (54, false)],
  [(10, false), (55, false)],
  [(11, false), (56, false)],
  [(9, false), (60, false)],
  [(10, false), (61, false)],
  [(11, false), (62, false)],
  [(12, false), (15, false)],
  [(13, false), (16, false)],
  [(14, false), (17, false)],
  [(12, false), (24, false)],
  [(13, false), (25, false)],
  [(14, false), (26, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(12, false), (33, false)],
  [(13, false), (34, false)],
  [(14, false), (35, false)],
  [(15, false), (48, false)],
  [(16, false), (49, false)],
  [(17, false), (50, false)],
  [(15, false), (63, false)],
  [(16, false), (64, false)],
  [(17, false), (65, false)],
  [(18, false), (42, false)],
  [(19, false), (43, false)],
  [(20, false), (44, false)],
  [(18, false), (45, false)],
  [(19, false), (46, false)],
  [(20, false), (47, false)],
  [(21, false), (51, false)],
  [(22, false), (52, false)],
  [(23, false), (53, false)],
  [(21, false), (57, false)],
  [(22, false), (58, false)],
  [(23, false), (59, false)],
  [(21, false), (63, false)],
  [(22, false), (64, false)],
  [(23, false), (65, false)],
  [(24, false), (36, false)],
  [(25, false), (37, false)],
  [(26, false), (38, false)],
  [(24, false), (48, false)],
  [(25, false), (49, false)],
  [(26, false), (50, false)],
  [(24, false), (54, false)],
  [(25, false), (55, false)],
  [(26, false), (56, false)],
  [(27, false), (57, false)],
  [(28, false), (58, false)],
  [(29, false), (59, false)],
  [(27, false), (63, false)],
  [(28, false), (64, false)],
  [(29, false), (65, false)],
  [(30, false), (51, false)],
  [(31, false), (52, false)],
  [(32, false), (53, false)],
  [(30, false), (60, false)],
  [(31, false), (61, false)],
  [(32, false), (62, false)],
  [(30, false), (63, false)],
  [(31, false), (64, false)],
  [(32, false), (65, false)],
  [(33, false), (36, false)],
  [(34, false), (37, false)],
  [(35, false), (38, false)],
  [(33, false), (57, false)],
  [(34, false), (58, false)],
  [(35, false), (59, false)],
  [(36, false), (51, false)],
  [(37, false), (52, false)],
  [(38, false), (53, false)],
  [(36, false), (60, false)],
  [(37, false), (61, false)],
  [(38, false), (62, false)],
  [(39, false), (42, false)],
  [(40, false), (43, false)],
  [(41, false), (44, false)],
  [(39, false), (45, false)],
  [(40, false), (46, false)],
  [(41, false), (47, false)],
  [(51, false), (54, false)],
  [(52, false), (55, false)],
  [(53, false), (56, false)],
  [(54, false), (57, false)],
  [(55, false), (58, false)],
  [(56, false), (59, false)]
]

private def steps0 : List Step := [
  ([(42, false), (8, true), (5, true)], [(40, (3, false)), (1, (4, true)), (32, (7, false)), (2, (6, true)), (35, (10, false)), (38, (19, false)), (41, (43, false)), (43, (39, false))], 46),
  ([(4, false), (47, true), (42, true), (8, true)], [(32, (7, false)), (2, (6, true)), (31, (3, false)), (35, (10, false)), (38, (19, false)), (41, (43, false)), (14, (44, true)), (42, (5, false)), (43, (39, false)), (49, (48, false)), (84, (20, false)), (6, (18, true)), (85, (45, false)), (15, (46, true)), (135, (41, false)), (13, (40, true))], 137),
  ([(55, false), (33, true), (36, true), (15, true), (9, true)], [(59, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (11, (34, true)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (74, (13, false)), (104, (25, false)), (122, (37, false)), (12, (38, true)), (99, (26, false)), (8, (24, true)), (67, (12, false)), (4, (14, true)), (66, (17, false)), (5, (16, true)), (72, (29, false)), (77, (49, false)), (80, (64, false)), (100, (48, false)), (16, (50, true)), (24, (2, false)), (51, (8, false)), (103, (54, false)), (125, (58, false)), (129, (53, false)), (140, (52, false)), (17, (51, true)), (88, (21, false)), (112, (30, false)), (145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(8, false), (42, true), (46, true), (4, true)], [(33, (5, false)), (1, (3, true)), (31, (6, false)), (34, (9, false)), (37, (18, false)), (45, (41, false)), (48, (44, false)), (14, (43, true)), (47, (7, false)), (51, (50, false)), (83, (19, false)), (6, (20, true)), (87, (47, false)), (15, (45, true)), (134, (40, false)), (13, (39, true))], 136)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(42, true), (46, true), (4, true), (7, true)], [(148, (8, false)), (2, (6, true)), (31, (3, false)), (1, (5, true)), (36, (11, false)), (39, (20, false)), (42, (44, false)), (14, (43, true)), (43, (39, false)), (49, (48, false)), (83, (19, false)), (6, (18, true)), (85, (45, false)), (15, (47, true)), (134, (40, false)), (13, (41, true))], 138),
  ([(57, false), (36, true), (15, true), (9, true)], [(91, (21, false)), (106, (27, false)), (124, (33, false)), (142, (54, false)), (147, (55, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (35, true)), (56, (46, false)), (62, (61, false)), (75, (14, false)), (105, (26, false)), (123, (38, false)), (12, (37, true)), (98, (25, false)), (8, (24, true)), (67, (12, false)), (4, (13, true)), (65, (16, false)), (5, (17, true)), (71, (28, false)), (9, (29, true)), (78, (50, false)), (81, (65, false)), (100, (48, false)), (16, (49, true)), (23, (1, false)), (50, (7, false)), (108, (59, false)), (128, (52, false)), (141, (53, false)), (17, (51, true)), (112, (30, false)), (149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(35, false), (24, true), (21, true), (55, true), (57, true), (36, true)], [(54, (11, false)), (75, (14, false)), (123, (38, false)), (12, (37, true)), (98, (25, false)), (8, (26, true)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (58, (9, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (56, (46, false)), (62, (61, false)), (126, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (90, (53, false)), (96, (65, false)), (107, (28, false)), (128, (52, false)), (17, (51, true)), (112, (30, false))], 139),
  ([(17, false), (55, true), (57, true), (21, true), (36, true), (27, true), (34, true), (49, true)], [(66, (14, false)), (78, (50, false)), (16, (48, true)), (22, (0, false)), (49, (6, false)), (76, (15, false)), (81, (65, false)), (100, (24, false)), (151, (35, false)), (11, (33, true)), (52, (9, false)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (68, (25, false)), (8, (26, true)), (71, (28, false)), (9, (29, true)), (99, (38, false)), (12, (37, true)), (105, (56, false)), (18, (54, true)), (108, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (90, (53, false)), (128, (52, false)), (17, (51, true)), (112, (30, false)), (131, (61, false))], 139)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(14, false), (25, true), (55, true), (27, true), (57, true)], [(66, (17, false)), (69, (26, false)), (8, (24, true)), (67, (12, false)), (72, (29, false)), (9, (28, true)), (71, (13, false)), (75, (35, false)), (97, (36, false)), (100, (48, false)), (103, (54, false)), (18, (56, true)), (60, (11, false)), (107, (58, false)), (19, (59, true)), (93, (23, false)), (110, (64, false)), (141, (53, false))], 144),
  ([(12, false), (34, true), (21, true), (55, true), (57, true), (36, true)], [(64, (15, false)), (67, (24, false)), (70, (27, false)), (73, (33, false)), (11, (35, true)), (54, (11, false)), (75, (14, false)), (123, (38, false)), (12, (37, true)), (98, (25, false)), (8, (26, true)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (58, (9, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (62, (61, false)), (126, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (90, (53, false)), (96, (65, false)), (107, (28, false)), (9, (29, true)), (128, (52, false)), (17, (51, true)), (112, (30, false))], 139),
  ([(5, false), (6, true), (36, true), (27, true), (15, true), (9, true), (21, true)], [(33, (8, false)), (2, (7, true)), (32, (4, false)), (36, (11, false)), (3, (10, true)), (39, (20, false)), (42, (44, false)), (44, (40, false)), (47, (43, false)), (14, (42, true)), (40, (3, false)), (50, (49, false)), (53, (34, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (82, (18, false)), (6, (19, true)), (133, (39, false)), (13, (41, true)), (138, (47, false)), (15, (45, true)), (150, (57, false)), (152, (17, false)), (5, (16, true)), (65, (13, false)), (80, (64, false)), (154, (12, false)), (4, (14, true)), (69, (26, false)), (72, (29, false)), (9, (28, true)), (75, (35, false)), (11, (33, true)), (107, (58, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (89, (52, false)), (144, (56, false)), (18, (54, true)), (103, (24, false)), (8, (25, true)), (98, (37, false)), (12, (38, true)), (129, (53, false)), (17, (51, true)), (112, (30, false)), (132, (62, false)), (20, (60, true)), (25, (0, false))], 139),
  ([(25, false), (56, true), (57, true), (36, true), (27, true), (21, true)], [(68, (13, false)), (98, (37, false)), (12, (38, true)), (99, (26, false)), (101, (49, false)), (104, (55, false)), (18, (54, true)), (58, (9, false)), (103, (24, false)), (123, (35, false)), (129, (53, false)), (132, (62, false)), (139, (51, false)), (17, (52, true)), (89, (22, false)), (7, (23, true)), (93, (59, false)), (19, (58, true)), (96, (65, false)), (107, (28, false)), (9, (29, true)), (72, (14, false)), (4, (12, true)), (64, (15, false)), (73, (33, false)), (11, (34, true)), (53, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (113, (31, false))], 125)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(55, true), (56, true), (27, true), (21, true), (36, true), (57, true)], [(18, (54, true)), (58, (9, false)), (103, (24, false)), (139, (51, false)), (151, (35, false)), (156, (25, false)), (8, (26, true)), (69, (14, false)), (99, (38, false)), (12, (37, true)), (102, (50, false)), (122, (34, false)), (11, (33, true)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (71, (28, false)), (9, (29, true)), (108, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (90, (53, false)), (17, (52, true)), (96, (65, false)), (113, (31, false))], 128),
  ([(42, false), (36, true), (27, true), (15, true), (9, true), (21, true)], [(40, (3, false)), (46, (6, false)), (82, (18, false)), (133, (39, false)), (150, (57, false)), (155, (5, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (35, (10, false)), (3, (11, true)), (38, (19, false)), (6, (20, true)), (41, (43, false)), (45, (41, false)), (13, (40, true)), (48, (44, false)), (51, (50, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (137, (46, false)), (15, (45, true)), (156, (25, false)), (157, (55, true)), (140, (52, false)), (143, (58, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (95, (64, false)), (108, (29, false)), (9, (28, true)), (71, (13, false)), (147, (33, true)), (73, (12, false)), (4, (14, true)), (66, (17, false)), (5, (16, true)), (69, (26, false)), (8, (24, true)), (77, (49, false)), (16, (48, true)), (22, (0, false))], 100),
  ([(14, false), (9, true), (27, true), (21, true), (36, true), (15, true)], [(66, (17, false)), (5, (16, true)), (65, (13, false)), (69, (26, false)), (72, (29, false)), (9, (28, true)), (75, (35, false)), (77, (49, false)), (80, (64, false)), (107, (58, false)), (150, (57, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (89, (52, false)), (144, (56, false)), (156, (25, false)), (8, (24, true)), (67, (12, false)), (100, (48, false)), (16, (50, true)), (24, (2, false)), (51, (8, false)), (103, (54, false)), (18, (55, true)), (59, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (63, (62, false)), (145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(55, false), (14, true), (27, true), (36, true), (15, true), (9, true)], [(59, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (104, (25, false)), (140, (52, false)), (143, (58, false)), (147, (33, true)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (5, (17, true)), (71, (28, false)), (9, (29, true)), (74, (34, false)), (78, (50, false)), (81, (65, false)), (108, (59, false)), (19, (57, true)), (91, (21, false))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(60, false), (15, true), (21, true), (27, true)], [(25, (0, false)), (61, (9, false)), (115, (30, false)), (130, (36, false)), (150, (57, false)), (158, (42, false)), (159, (14, false)), (160, (55, false)), (157, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (56, (46, false)), (62, (61, false)), (105, (26, false)), (141, (53, false)), (144, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (96, (65, false)), (107, (28, false)), (9, (29, true)), (148, (8, false)), (149, (7, true)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (42, (5, false)), (1, (3, true)), (31, (6, false)), (37, (18, false)), (50, (49, false)), (84, (20, false)), (6, (19, true)), (135, (41, false)), (13, (39, true)), (136, (45, false)), (15, (47, true)), (152, (17, false)), (5, (16, true)), (65, (13, false)), (4, (12, true)), (67, (24, false)), (8, (25, true)), (73, (33, false)), (11, (35, true)), (80, (64, false)), (21, (63, true)), (98, (37, false)), (12, (38, true))], 123),
  ([(36, true), (57, true), (0, true), (21, true), (27, true), (55, true), (15, true), (14, true)], [(157, (56, true)), (60, (11, false)), (105, (26, false)), (141, (53, false)), (144, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (96, (65, false)), (107, (28, false)), (9, (29, true)), (125, (34, false)), (154, (12, false)), (4, (13, true)), (65, (16, false)), (5, (17, true)), (68, (25, false)), (8, (24, true)), (78, (50, false)), (100, (48, false)), (16, (49, true)), (23, (1, false)), (0, (2, true)), (27, (62, false)), (50, (7, false)), (103, (54, false)), (161, (60, false)), (20, (61, true)), (62, (10, false)), (3, (9, true)), (34, (3, false)), (52, (33, false)), (11, (35, true)), (55, (45, false)), (116, (31, false)), (123, (38, false)), (12, (37, true)), (128, (52, false)), (17, (51, true)), (112, (30, false)), (10, (32, true))], 131),
  ([(13, false), (51, true), (30, true), (60, true), (21, true), (57, true), (55, true), (33, true), (27, true), (24, true)], [(65, (16, false)), (68, (25, false)), (8, (26, true)), (69, (14, false)), (71, (28, false)), (9, (29, true)), (74, (34, false)), (11, (35, true)), (54, (11, false)), (99, (38, false)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (58, (9, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (62, (61, false)), (20, (62, true)), (27, (2, false)), (108, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (90, (53, false)), (17, (52, true)), (96, (65, false)), (113, (31, false)), (10, (32, true))], 117),
  ([(58, false), (9, true), (30, true), (60, true), (51, true), (33, true), (21, true)], [(92, (22, false)), (7, (23, true)), (90, (53, false)), (17, (52, true)), (93, (59, false)), (96, (65, false)), (107, (28, false)), (113, (31, false)), (10, (32, true)), (117, (62, false)), (20, (61, true)), (26, (1, false)), (62, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (11, (34, true)), (57, (47, false)), (60, (56, false)), (74, (13, false)), (122, (37, false))], 125)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(9, true), (51, true), (30, true), (60, true), (33, true), (21, true), (57, true)], [(164, (58, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (89, (52, false)), (17, (53, true)), (95, (64, false)), (108, (29, false)), (114, (32, false)), (10, (31, true)), (116, (61, false)), (20, (62, true)), (27, (2, false)), (63, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (35, true)), (56, (46, false)), (59, (55, false)), (75, (14, false)), (123, (38, false))], 126),
  ([(5, false), (45, true), (6, true)], [(33, (8, false)), (2, (7, true)), (32, (4, false)), (36, (11, false)), (39, (20, false)), (42, (44, false)), (44, (40, false)), (47, (43, false)), (14, (42, true)), (40, (3, false)), (50, (49, false)), (82, (18, false)), (6, (19, true)), (86, (46, false)), (15, (47, true)), (133, (39, false)), (13, (41, true))], 138),
  ([(57, true), (55, true), (30, true), (0, true), (21, true), (27, true), (15, true), (14, true)], [(161, (60, false)), (162, (36, true)), (97, (24, false)), (121, (33, false)), (127, (51, false)), (163, (13, false)), (4, (12, true)), (165, (9, true)), (34, (3, false)), (55, (45, false)), (58, (54, false)), (18, (56, true)), (60, (11, false)), (105, (26, false)), (8, (25, true)), (98, (37, false)), (101, (49, false)), (141, (53, false)), (17, (52, true)), (89, (22, false)), (7, (23, true)), (93, (59, false)), (19, (58, true)), (96, (65, false)), (107, (28, false)), (9, (29, true)), (113, (31, false)), (10, (32, true)), (117, (62, false)), (20, (61, true)), (26, (1, false)), (0, (2, true)), (24, (50, false)), (16, (48, true)), (49, (6, false)), (62, (10, false)), (125, (34, false)), (11, (35, true)), (123, (38, false)), (166, (5, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (38, (19, false)), (41, (43, false)), (45, (41, false)), (48, (44, false)), (14, (42, true)), (82, (18, false)), (6, (20, true)), (87, (47, false)), (15, (46, true)), (133, (39, false)), (13, (40, true))], 137),
  ([(8, false), (19, true), (45, true), (43, true)], [(33, (5, false)), (45, (41, false)), (48, (44, false)), (14, (42, true)), (40, (3, false)), (1, (4, true)), (32, (7, false)), (35, (10, false)), (46, (6, false)), (51, (50, false)), (82, (18, false)), (6, (20, true)), (87, (47, false)), (15, (46, true)), (133, (39, false)), (13, (40, true))], 137)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(61, false), (48, true), (14, true), (26, true), (33, true), (0, true)], [(26, (1, false)), (0, (2, true)), (24, (50, false)), (16, (49, true)), (27, (62, false)), (30, (65, false)), (50, (7, false)), (62, (10, false)), (77, (16, false)), (101, (25, false)), (8, (24, true)), (67, (12, false)), (4, (13, true)), (71, (28, false)), (74, (34, false)), (11, (35, true)), (54, (11, false)), (3, (9, true)), (34, (3, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (97, (36, false)), (116, (31, false)), (123, (38, false)), (12, (37, true)), (126, (59, false)), (128, (52, false))], 131),
  ([(48, true), (26, true), (14, true), (15, true), (53, true), (30, true), (0, true), (60, true), (33, true)], [(169, (61, false)), (20, (62, true)), (27, (2, false)), (0, (1, true)), (23, (49, false)), (16, (50, true)), (29, (64, false)), (51, (8, false)), (63, (11, false)), (78, (17, false)), (5, (16, true)), (65, (13, false)), (4, (12, true)), (67, (24, false)), (8, (25, true)), (70, (27, false)), (98, (37, false)), (104, (55, false)), (117, (32, false)), (10, (31, true)), (113, (52, false)), (17, (51, true)), (88, (21, false)), (127, (36, false)), (12, (38, true)), (123, (35, false)), (11, (34, true)), (53, (10, false)), (3, (9, true)), (34, (3, false)), (55, (45, false)), (58, (54, false)), (18, (56, true)), (125, (58, false))], 132),
  ([(62, false), (53, true), (37, true), (30, true)], [(27, (2, false)), (63, (11, false)), (117, (32, false)), (10, (31, true)), (113, (52, false)), (17, (51, true)), (88, (21, false)), (116, (61, false)), (119, (64, false)), (127, (36, false)), (12, (38, true)), (99, (26, false)), (123, (35, false))], 132),
  ([(55, true), (14, true), (30, true), (15, true), (0, true), (21, true), (27, true)], [(161, (60, false)), (167, (57, true)), (124, (33, false)), (142, (54, false)), (18, (56, true)), (60, (11, false)), (105, (26, false)), (141, (53, false)), (144, (59, false)), (170, (48, true)), (49, (6, false)), (100, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (98, (37, false)), (101, (49, false)), (171, (62, false)), (20, (61, true)), (26, (1, false)), (0, (2, true)), (24, (50, false)), (30, (65, false)), (62, (10, false)), (3, (9, true)), (34, (3, false)), (55, (45, false)), (116, (31, false)), (10, (32, true)), (166, (5, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (38, (19, false)), (41, (43, false)), (45, (41, false)), (48, (44, false)), (14, (42, true)), (82, (18, false)), (6, (20, true)), (87, (47, false)), (15, (46, true)), (133, (39, false)), (13, (40, true))], 137)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(61, false), (14, true), (15, true), (30, true), (0, true), (60, true), (27, true), (55, false)], [(26, (1, false)), (0, (2, true)), (24, (50, false)), (27, (62, false)), (30, (65, false)), (59, (10, false)), (104, (25, false)), (116, (31, false)), (10, (32, true)), (114, (53, false)), (131, (37, false)), (140, (52, false)), (17, (51, true)), (88, (21, false)), (127, (36, false)), (12, (38, true)), (99, (26, false)), (8, (24, true)), (67, (12, false)), (4, (13, true)), (65, (16, false)), (5, (17, true)), (71, (28, false)), (9, (29, true)), (74, (34, false)), (100, (48, false)), (16, (49, true)), (50, (7, false)), (103, (54, false)), (108, (59, false)), (123, (35, false)), (11, (33, true)), (52, (9, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (124, (57, false)), (19, (58, true)), (92, (22, false)), (7, (23, true))], 143),
  ([(48, true), (53, true), (14, true), (15, true), (49, true), (30, true), (0, true), (60, true), (33, true)], [(16, (50, true)), (24, (2, false)), (0, (1, true)), (26, (61, false)), (20, (62, true)), (29, (64, false)), (51, (8, false)), (63, (11, false)), (78, (17, false)), (5, (16, true)), (65, (13, false)), (4, (12, true)), (67, (24, false)), (70, (27, false)), (102, (26, false)), (8, (25, true)), (98, (37, false)), (104, (55, false)), (117, (32, false)), (10, (31, true)), (113, (52, false)), (17, (51, true)), (88, (21, false)), (127, (36, false)), (12, (38, true)), (123, (35, false)), (11, (34, true)), (53, (10, false)), (3, (9, true)), (34, (3, false)), (55, (45, false)), (58, (54, false)), (18, (56, true)), (125, (58, false))], 132),
  ([(6, true), (45, true), (3, true)], [(166, (5, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (35, (10, false)), (38, (19, false)), (41, (43, false)), (45, (41, false)), (48, (44, false)), (14, (42, true)), (51, (50, false)), (82, (18, false)), (6, (20, true)), (87, (47, false)), (15, (46, true)), (133, (39, false)), (13, (40, true))], 137),
  ([(14, true), (15, true), (0, true), (30, true), (27, true), (21, true)], [(161, (60, false)), (172, (55, true)), (59, (10, false)), (104, (25, false)), (140, (52, false)), (143, (58, false)), (173, (61, false)), (20, (62, true)), (27, (2, false)), (0, (1, true)), (23, (49, false)), (29, (64, false)), (63, (11, false)), (3, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (117, (32, false)), (10, (31, true)), (132, (38, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (16, (50, true)), (51, (8, false)), (78, (17, false)), (5, (16, true)), (65, (13, false)), (4, (12, true)), (67, (24, false)), (8, (26, true))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(36, true), (38, true), (21, true), (14, false), (15, true), (27, true)], [(12, (37, true)), (66, (17, false)), (5, (16, true)), (65, (13, false)), (69, (26, false)), (72, (29, false)), (9, (28, true)), (75, (35, false)), (77, (49, false)), (80, (64, false)), (98, (25, false)), (8, (24, true)), (67, (12, false)), (100, (48, false)), (16, (50, true)), (24, (2, false)), (51, (8, false)), (103, (54, false)), (107, (58, false)), (122, (34, false)), (11, (33, true)), (52, (9, false)), (124, (57, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (89, (52, false)), (131, (61, false)), (144, (56, false)), (18, (55, true)), (59, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (63, (62, false)), (20, (60, true)), (25, (0, false)), (0, (1, true)), (115, (30, false)), (145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(62, false), (21, true), (14, false), (15, true), (27, true), (30, true)], [(27, (2, false)), (63, (11, false)), (66, (17, false)), (5, (16, true)), (65, (13, false)), (69, (26, false)), (72, (29, false)), (9, (28, true)), (75, (35, false)), (77, (49, false)), (80, (64, false)), (107, (58, false)), (117, (32, false)), (10, (31, true)), (113, (52, false)), (116, (61, false)), (132, (38, false)), (161, (60, false)), (177, (36, true)), (97, (24, false)), (8, (25, true)), (98, (37, false)), (104, (55, false)), (121, (33, false)), (11, (34, true)), (53, (10, false)), (3, (9, true)), (34, (3, false)), (55, (45, false)), (58, (54, false)), (18, (56, true)), (127, (51, false)), (17, (53, true)), (90, (23, false)), (7, (22, true))], 141),
  ([(9, false), (6, true)], [(34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (166, (5, false)), (1, (4, true)), (32, (7, false)), (2, (8, true)), (35, (10, false)), (38, (19, false)), (41, (43, false)), (45, (41, false)), (48, (44, false)), (14, (42, true)), (51, (50, false)), (82, (18, false)), (6, (20, true)), (87, (47, false)), (15, (46, true)), (133, (39, false)), (13, (40, true))], 137),
  ([(63, false)], [(28, (0, false)), (79, (15, false)), (94, (21, false)), (109, (27, false)), (118, (30, false)), (161, (60, false)), (176, (14, true)), (66, (17, false)), (5, (16, true)), (65, (13, false)), (69, (26, false)), (72, (29, false)), (9, (28, true)), (75, (35, false)), (77, (49, false)), (80, (64, false)), (107, (58, false)), (178, (62, false)), (20, (61, true)), (26, (1, false)), (0, (2, true)), (24, (50, false)), (16, (48, true)), (30, (65, false)), (49, (6, false)), (62, (10, false)), (100, (24, false)), (8, (25, true)), (98, (37, false)), (104, (55, false)), (116, (31, false)), (10, (32, true)), (114, (53, false)), (179, (9, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (18, (54, true)), (139, (51, false)), (17, (52, true)), (89, (22, false)), (7, (23, true)), (93, (59, false)), (19, (57, true)), (124, (33, false)), (11, (34, true))], 142)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(31, false), (27, true), (15, true), (37, true), (62, true)], [(113, (52, false)), (116, (61, false)), (20, (60, true)), (25, (0, false)), (61, (9, false)), (115, (30, false)), (119, (64, false)), (130, (36, false)), (12, (38, true)), (99, (26, false)), (123, (35, false)), (129, (53, false)), (17, (51, true)), (88, (21, false)), (139, (54, false)), (150, (57, false)), (158, (42, false)), (159, (14, false)), (160, (55, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (33, true)), (56, (46, false)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (5, (17, true)), (68, (25, false)), (8, (24, true)), (71, (28, false)), (9, (29, true)), (78, (50, false)), (81, (65, false)), (21, (63, true)), (100, (48, false)), (16, (49, true)), (23, (1, false)), (0, (2, true)), (50, (7, false)), (108, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (148, (8, false)), (2, (6, true)), (31, (3, false)), (1, (5, true)), (39, (20, false)), (42, (44, false)), (14, (43, true)), (43, (39, false)), (83, (19, false)), (6, (18, true)), (85, (45, false)), (15, (47, true)), (134, (40, false)), (13, (41, true))], 138),
  ([(8, true), (47, true), (5, true)], [(145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (34, (9, false)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (50, (49, false)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(34, false), (32, true), (26, true), (2, true), (49, true), (9, true)], [(53, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (74, (13, false)), (122, (37, false)), (125, (58, false)), (180, (63, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (16, (48, true)), (22, (0, false)), (0, (1, true)), (26, (61, false)), (20, (60, true)), (29, (64, false)), (21, (65, true)), (49, (6, false)), (76, (15, false)), (81, (17, false)), (5, (16, true)), (96, (23, false)), (100, (24, false)), (8, (25, true)), (104, (55, false)), (18, (54, true)), (111, (29, false)), (115, (30, false)), (10, (31, true)), (113, (52, false)), (130, (36, false)), (12, (38, true)), (129, (53, false)), (17, (51, true)), (88, (21, false)), (7, (22, true))], 139),
  ([(48, false), (57, true), (23, true), (32, true), (36, true), (26, true), (2, true)], [(22, (0, false)), (0, (1, true)), (23, (49, false)), (26, (61, false)), (29, (64, false)), (49, (6, false)), (76, (15, false)), (100, (24, false)), (8, (25, true)), (68, (13, false)), (98, (37, false)), (12, (38, true)), (104, (55, false)), (123, (35, false)), (129, (53, false)), (132, (62, false)), (20, (60, true)), (61, (9, false)), (115, (30, false)), (10, (31, true)), (113, (52, false)), (17, (51, true)), (88, (21, false)), (7, (22, true)), (92, (58, false)), (19, (59, true)), (108, (29, false)), (139, (54, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (33, true)), (56, (46, false)), (73, (12, false)), (4, (14, true)), (66, (17, false)), (5, (16, true))], 144)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(11, false), (8, true)], [(36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (34, (9, false)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (50, (49, false)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(51, false), (57, true), (55, true), (23, true)], [(88, (21, false)), (7, (22, true)), (89, (52, false)), (92, (58, false)), (19, (59, true)), (95, (64, false)), (108, (29, false)), (112, (30, false)), (126, (35, false)), (127, (36, false)), (139, (54, false)), (18, (56, true)), (60, (11, false)), (105, (26, false)), (141, (53, false))], 144),
  ([(53, false), (55, true), (26, true), (36, true)], [(90, (23, false)), (114, (32, false)), (129, (38, false)), (12, (37, true)), (98, (25, false)), (8, (24, true)), (67, (12, false)), (100, (48, false)), (103, (54, false)), (18, (56, true)), (60, (11, false)), (122, (34, false)), (128, (52, false)), (131, (61, false))], 141),
  ([(16, false), (26, true), (9, true), (35, true)], [(65, (13, false)), (77, (49, false)), (80, (64, false)), (180, (63, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (96, (23, false)), (111, (29, false)), (120, (32, false)), (183, (34, false)), (11, (33, true)), (73, (12, false)), (4, (14, true)), (121, (36, false)), (124, (57, false)), (184, (48, false)), (16, (50, true)), (51, (8, false)), (185, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (186, (51, false)), (187, (53, false)), (17, (52, true)), (89, (22, false)), (7, (21, true)), (113, (31, false)), (10, (30, true)), (115, (60, false)), (20, (62, true)), (128, (37, false)), (12, (38, true))], 132)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(10, false), (51, true), (48, true), (26, true), (35, true)], [(35, (4, false)), (53, (34, false)), (11, (33, true)), (52, (9, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (73, (12, false)), (121, (36, false)), (124, (57, false)), (180, (63, false)), (187, (53, false)), (17, (52, true)), (89, (22, false)), (113, (31, false)), (128, (37, false)), (12, (38, true)), (132, (62, false)), (20, (60, true)), (25, (0, false)), (115, (30, false)), (10, (32, true)), (120, (65, false)), (21, (64, true)), (29, (1, false)), (0, (2, true)), (24, (50, false)), (16, (49, true)), (50, (7, false)), (77, (16, false)), (101, (25, false)), (8, (24, true)), (103, (54, false)), (18, (56, true)), (60, (11, false)), (110, (28, false)), (144, (59, false)), (19, (58, true)), (149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(51, true), (26, true), (48, true), (9, true), (35, true)], [(180, (63, false)), (188, (16, false)), (189, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (16, (49, true)), (23, (1, false)), (50, (7, false)), (101, (25, false)), (8, (24, true)), (67, (12, false)), (97, (36, false)), (103, (54, false)), (18, (55, true)), (140, (52, false)), (17, (53, true)), (90, (23, false)), (114, (32, false)), (129, (38, false)), (12, (37, true)), (122, (34, false)), (11, (33, true)), (124, (57, false)), (131, (61, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (30, (65, false)), (21, (64, true)), (95, (22, false)), (7, (21, true)), (110, (28, false)), (115, (30, false)), (10, (31, true))], 119),
  ([(37, false), (58, true), (1, true), (21, true), (62, true), (35, true)], [(98, (25, false)), (122, (34, false)), (11, (33, true)), (52, (9, false)), (73, (12, false)), (121, (36, false)), (124, (57, false)), (19, (59, true)), (93, (23, false)), (7, (22, true)), (89, (52, false)), (95, (64, false)), (108, (29, false)), (131, (61, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (24, (50, false)), (30, (65, false)), (21, (63, true)), (79, (15, false)), (109, (27, false)), (9, (28, true)), (71, (13, false)), (4, (14, true)), (66, (17, false)), (5, (16, true)), (69, (26, false)), (8, (24, true)), (77, (49, false)), (16, (48, true)), (49, (6, false))], 100),
  ([(64, false), (58, true), (29, true), (21, true)], [(29, (1, false)), (80, (16, false)), (95, (22, false)), (7, (23, true)), (90, (53, false)), (93, (59, false)), (19, (57, true)), (96, (65, false)), (106, (27, false)), (9, (28, true)), (71, (13, false))], 110)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(55, false), (1, true), (30, true), (29, true), (21, true), (9, true)], [(59, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (104, (25, false)), (140, (52, false)), (143, (58, false)), (180, (63, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (191, (37, false)), (192, (64, false)), (21, (65, true)), (30, (2, false)), (0, (0, true)), (22, (48, false)), (16, (49, true)), (25, (60, false)), (20, (61, true)), (50, (7, false)), (77, (16, false)), (81, (17, false)), (5, (15, true)), (64, (12, false)), (96, (23, false)), (7, (22, true)), (116, (31, false)), (10, (32, true)), (114, (53, false)), (17, (51, true))], 120),
  ([(8, false), (54, true), (9, true), (30, true), (29, true), (21, true), (48, true)], [(33, (5, false)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (16, (49, true)), (23, (1, false)), (50, (7, false)), (77, (16, false)), (101, (25, false)), (180, (63, false)), (193, (55, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (1, (3, true)), (31, (6, false)), (37, (18, false)), (40, (42, false)), (14, (43, true)), (53, (34, false)), (56, (46, false)), (62, (61, false)), (83, (19, false)), (6, (20, true)), (87, (47, false)), (15, (45, true)), (105, (26, false)), (8, (24, true)), (67, (12, false)), (97, (36, false)), (134, (40, false)), (13, (39, true))], 136),
  ([(14, false), (9, true)], [(66, (17, false)), (69, (26, false)), (72, (29, false)), (75, (35, false)), (180, (63, false)), (188, (16, false)), (5, (15, true)), (64, (12, false)), (76, (48, false)), (190, (51, true)), (88, (21, false)), (112, (30, false)), (127, (36, false)), (139, (54, false)), (194, (8, false)), (185, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (33, true)), (56, (46, false)), (59, (55, false)), (18, (56, true)), (62, (61, false)), (124, (57, false)), (141, (53, false)), (144, (59, false)), (19, (58, true)), (92, (22, false)), (7, (23, true)), (96, (65, false)), (21, (64, true)), (29, (1, false)), (107, (28, false)), (9, (27, true)), (119, (31, false)), (10, (32, true)), (117, (62, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (24, (50, false)), (16, (49, true)), (50, (7, false)), (2, (6, true)), (31, (3, false)), (1, (5, true)), (39, (20, false)), (42, (44, false)), (43, (39, false)), (46, (42, false)), (14, (43, true)), (83, (19, false)), (6, (18, true)), (85, (45, false)), (15, (47, true)), (101, (25, false)), (8, (24, true)), (134, (40, false)), (13, (41, true))], 138),
  ([(26, false), (36, true), (55, true), (53, true)], [(69, (14, false)), (99, (38, false)), (12, (37, true)), (98, (25, false)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (58, (9, false)), (103, (24, false)), (122, (34, false)), (128, (52, false)), (17, (51, true)), (88, (21, false)), (112, (30, false)), (131, (61, false))], 139)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(54, false), (34, true), (21, true), (14, true), (36, true), (55, true), (26, true)], [(58, (9, false)), (103, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (64, (15, false)), (70, (27, false)), (73, (33, false)), (11, (35, true)), (54, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (62, (61, false)), (98, (37, false)), (12, (38, true)), (101, (49, false))], 123),
  ([(7, true), (4, true), (46, true)], [(149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (36, (11, false)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(10, false), (30, true), (14, true), (21, true), (62, true), (53, true), (1, true)], [(35, (4, false)), (53, (34, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (24, (50, false)), (30, (65, false)), (61, (9, false)), (130, (36, false)), (180, (63, false)), (21, (64, true)), (80, (16, false)), (95, (22, false)), (7, (23, true)), (93, (59, false)), (110, (28, false)), (119, (31, false)), (10, (32, true)), (196, (26, false)), (197, (54, false)), (18, (56, true)), (60, (11, false)), (198, (7, true)), (44, (40, false)), (47, (43, false)), (50, (49, false)), (16, (48, true)), (49, (6, false)), (76, (15, false)), (5, (17, true)), (100, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (70, (27, false)), (9, (29, true)), (73, (33, false)), (11, (35, true)), (98, (37, false)), (12, (38, true))], 123),
  ([(11, false), (21, true), (14, true), (55, true), (53, true), (59, true)], [(36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (18, (54, true)), (58, (9, false)), (63, (62, false)), (103, (24, false)), (139, (51, false)), (17, (52, true)), (89, (22, false)), (7, (23, true)), (96, (65, false)), (113, (31, false)), (128, (37, false)), (142, (57, false)), (19, (58, true)), (107, (28, false)), (125, (34, false)), (11, (33, true)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (68, (25, false)), (8, (26, true)), (99, (38, false)), (12, (36, true)), (102, (50, false))], 121)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(62, false), (36, true), (53, true), (31, true)], [(27, (2, false)), (63, (11, false)), (117, (32, false)), (10, (30, true)), (112, (51, false)), (17, (52, true)), (89, (22, false)), (115, (60, false)), (118, (63, false)), (128, (37, false)), (12, (38, true)), (99, (26, false)), (123, (35, false))], 132),
  ([(62, true), (21, true), (14, true), (10, false), (53, true), (1, true)], [(35, (4, false)), (53, (34, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (24, (50, false)), (30, (65, false)), (61, (9, false)), (115, (30, false)), (130, (36, false)), (180, (63, false)), (21, (64, true)), (80, (16, false)), (95, (22, false)), (7, (23, true)), (93, (59, false)), (110, (28, false)), (119, (31, false)), (10, (32, true)), (196, (26, false)), (197, (54, false)), (18, (56, true)), (60, (11, false)), (198, (7, true)), (44, (40, false)), (47, (43, false)), (50, (49, false)), (16, (48, true)), (49, (6, false)), (76, (15, false)), (5, (17, true)), (100, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (70, (27, false)), (9, (29, true)), (73, (33, false)), (11, (35, true)), (98, (37, false)), (12, (38, true))], 123),
  ([(21, true), (55, true), (1, true), (31, true), (9, true), (16, true), (22, true)], [(7, (23, true)), (90, (53, false)), (93, (59, false)), (96, (65, false)), (180, (63, false)), (21, (64, true)), (110, (28, false)), (195, (14, false)), (200, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (56, (46, false)), (62, (61, false)), (198, (7, true)), (44, (40, false)), (47, (43, false)), (50, (49, false)), (202, (62, true)), (27, (2, false)), (0, (0, true)), (22, (48, false)), (16, (50, true)), (25, (60, false)), (51, (8, false)), (78, (17, false)), (5, (15, true)), (64, (12, false)), (4, (13, true)), (68, (25, false)), (102, (26, false)), (8, (24, true)), (97, (36, false)), (103, (54, false)), (18, (56, true)), (117, (32, false)), (10, (30, true)), (112, (51, false)), (17, (52, true)), (128, (37, false)), (12, (38, true)), (123, (35, false)), (11, (33, true)), (124, (57, false)), (19, (58, true))], 132),
  ([(50, false), (24, true), (14, true), (16, true)], [(24, (2, false)), (51, (8, false)), (78, (17, false)), (5, (15, true)), (64, (12, false)), (4, (13, true)), (68, (25, false)), (8, (26, true)), (71, (28, false)), (74, (34, false)), (76, (48, false)), (79, (63, false)), (99, (38, false))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(25, false), (33, true), (9, true), (60, true), (57, true), (1, true), (28, true), (50, true)], [(68, (13, false)), (98, (37, false)), (101, (49, false)), (16, (48, true)), (22, (0, false)), (0, (2, true)), (27, (62, false)), (20, (61, true)), (30, (65, false)), (49, (6, false)), (62, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (11, (34, true)), (57, (47, false)), (60, (56, false)), (76, (15, false)), (100, (24, false)), (104, (55, false)), (18, (54, true)), (116, (31, false)), (125, (58, false)), (19, (59, true)), (93, (23, false)), (108, (29, false)), (9, (27, true)), (70, (12, false)), (4, (14, true)), (66, (17, false)), (5, (16, true)), (69, (26, false)), (80, (64, false)), (21, (63, true)), (94, (21, false)), (7, (22, true)), (89, (52, false))], 109),
  ([(34, false), (57, true), (28, true), (14, true)], [(53, (10, false)), (74, (13, false)), (4, (12, true)), (64, (15, false)), (67, (24, false)), (70, (27, false)), (9, (29, true)), (73, (33, false)), (108, (59, false)), (19, (58, true)), (92, (22, false)), (111, (65, false)), (122, (37, false))], 125),
  ([(12, false), (51, true), (31, true), (1, true), (9, true), (34, true), (16, true)], [(64, (15, false)), (5, (17, true)), (66, (14, false)), (67, (24, false)), (70, (27, false)), (73, (33, false)), (11, (35, true)), (54, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (78, (50, false)), (81, (65, false)), (123, (38, false)), (126, (59, false)), (180, (63, false)), (21, (64, true)), (95, (22, false)), (110, (28, false)), (9, (29, true)), (198, (7, true)), (44, (40, false)), (47, (43, false)), (50, (49, false)), (16, (48, true)), (22, (0, false)), (0, (2, true)), (27, (62, false)), (20, (60, true)), (49, (6, false)), (115, (30, false)), (10, (32, true)), (114, (53, false)), (17, (52, true)), (128, (37, false)), (12, (36, true))], 130),
  ([(60, false), (26, false), (55, true), (31, true)], [(25, (0, false)), (61, (9, false)), (69, (14, false)), (99, (38, false)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (103, (24, false)), (115, (30, false)), (10, (32, true)), (114, (53, false)), (117, (62, false)), (120, (65, false)), (130, (36, false)), (12, (37, true)), (98, (25, false)), (122, (34, false)), (128, (52, false)), (17, (51, true)), (88, (21, false)), (131, (61, false))], 139)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(26, false), (62, true), (9, true), (34, true), (55, true), (31, true)], [(69, (14, false)), (99, (38, false)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (103, (24, false)), (139, (51, false)), (142, (57, false)), (180, (63, false)), (208, (60, false)), (20, (61, true)), (26, (1, false)), (62, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (11, (33, true)), (57, (47, false)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (68, (25, false)), (71, (28, false)), (121, (36, false)), (12, (37, true)), (128, (52, false)), (17, (53, true)), (90, (23, false)), (114, (32, false)), (10, (30, true))], 131),
  ([(26, true), (51, true), (9, true), (55, true), (25, true)], [(8, (24, true)), (67, (12, false)), (97, (36, false)), (100, (48, false)), (103, (54, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (56, (46, false)), (62, (61, false)), (141, (53, false)), (17, (52, true)), (89, (22, false)), (113, (31, false)), (128, (37, false)), (12, (38, true)), (123, (35, false)), (11, (33, true)), (124, (57, false)), (132, (62, false)), (20, (60, true)), (25, (0, false)), (115, (30, false)), (10, (32, true)), (120, (65, false)), (144, (59, false)), (19, (58, true)), (107, (28, false)), (180, (63, false)), (21, (64, true)), (29, (1, false)), (0, (2, true)), (24, (50, false)), (16, (49, true)), (50, (7, false)), (77, (16, false)), (149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(55, true), (1, true), (9, true), (31, true), (16, true), (28, true), (22, true)], [(180, (63, false)), (195, (14, false)), (203, (21, true)), (88, (51, false)), (91, (57, false)), (206, (34, false)), (207, (12, false)), (4, (13, true)), (68, (25, false)), (210, (26, true)), (99, (38, false)), (102, (50, false)), (105, (56, false)), (18, (54, true)), (103, (24, false)), (208, (60, false)), (209, (62, true)), (27, (2, false)), (0, (0, true)), (22, (48, false)), (16, (49, true)), (50, (7, false)), (63, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (62, (61, false)), (117, (32, false)), (10, (30, true)), (149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(7, false), (44, true), (5, true)], [(32, (4, false)), (1, (3, true)), (31, (6, false)), (34, (9, false)), (37, (18, false)), (40, (42, false)), (14, (43, true)), (44, (40, false))], 47)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(37, false), (31, true), (35, true), (62, true), (1, true), (58, true)], [(98, (25, false)), (122, (34, false)), (11, (33, true)), (52, (9, false)), (73, (12, false)), (121, (36, false)), (124, (57, false)), (19, (59, true)), (93, (23, false)), (108, (29, false)), (128, (52, false)), (131, (61, false)), (20, (60, true)), (25, (0, false)), (0, (2, true)), (24, (50, false)), (30, (65, false)), (115, (30, false)), (10, (32, true)), (114, (53, false)), (17, (51, true)), (88, (21, false)), (7, (22, true)), (95, (64, false)), (21, (63, true)), (79, (15, false)), (109, (27, false)), (9, (28, true)), (71, (13, false)), (4, (14, true)), (66, (17, false)), (5, (16, true)), (69, (26, false)), (8, (24, true)), (77, (49, false)), (16, (48, true)), (49, (6, false))], 100),
  ([(60, false), (35, true), (58, true), (14, true), (22, true), (25, true), (52, true), (37, true), (31, true)], [(25, (0, false)), (61, (9, false)), (115, (30, false)), (10, (32, true)), (114, (53, false)), (17, (51, true)), (88, (21, false)), (7, (23, true)), (93, (59, false)), (19, (57, true)), (96, (65, false)), (106, (27, false)), (117, (62, false)), (124, (33, false)), (11, (34, true)), (53, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (74, (13, false)), (4, (12, true)), (64, (15, false)), (67, (24, false)), (8, (26, true)), (99, (38, false)), (12, (36, true)), (102, (50, false))], 127),
  ([(51, false), (35, true), (14, true), (25, true), (58, true), (37, true), (22, true)], [(88, (21, false)), (7, (23, true)), (90, (53, false)), (93, (59, false)), (19, (57, true)), (96, (65, false)), (106, (27, false)), (112, (30, false)), (124, (33, false)), (11, (34, true)), (53, (10, false)), (74, (13, false)), (4, (12, true)), (64, (15, false)), (67, (24, false)), (8, (26, true)), (99, (38, false)), (12, (36, true)), (102, (50, false)), (105, (56, false))], 127),
  ([(64, false), (9, true)], [(29, (1, false)), (80, (16, false)), (95, (22, false)), (110, (28, false)), (119, (31, false)), (180, (63, false)), (195, (14, false)), (211, (55, true)), (59, (10, false)), (3, (11, true)), (36, (5, false)), (54, (35, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (104, (25, false)), (140, (52, false)), (143, (58, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (212, (7, false)), (213, (37, false)), (214, (60, false)), (20, (61, true)), (215, (51, false)), (17, (53, true)), (90, (23, false)), (7, (21, true)), (91, (57, false)), (19, (59, true)), (108, (29, false)), (9, (27, true)), (70, (12, false)), (4, (13, true)), (74, (34, false)), (11, (33, true)), (114, (32, false)), (10, (30, true)), (121, (36, false)), (12, (38, true)), (99, (26, false)), (8, (24, true)), (100, (48, false)), (16, (49, true)), (103, (54, false))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(36, false), (35, true), (9, true)], [(97, (24, false)), (121, (33, false)), (11, (34, true)), (53, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (74, (13, false)), (122, (37, false)), (125, (58, false)), (127, (51, false)), (130, (60, false)), (20, (61, true)), (26, (1, false)), (116, (31, false)), (180, (63, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (195, (14, false)), (4, (12, true)), (64, (15, false)), (70, (27, false)), (212, (7, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (0, (0, true)), (22, (48, false)), (16, (49, true)), (77, (16, false)), (5, (17, true))], 81),
  ([(34, false), (35, true), (9, true)], [(53, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (60, (56, false)), (63, (62, false)), (74, (13, false)), (122, (37, false)), (125, (58, false)), (180, (63, false)), (182, (8, true)), (45, (41, false)), (48, (44, false)), (51, (50, false)), (195, (14, false)), (4, (12, true)), (64, (15, false)), (67, (24, false)), (70, (27, false)), (73, (33, false)), (181, (31, false)), (212, (7, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (5, (16, true)), (77, (49, false)), (16, (48, true)), (22, (0, false)), (0, (1, true)), (26, (61, false)), (20, (60, true)), (49, (6, false)), (96, (23, false)), (111, (29, false)), (9, (28, true)), (115, (30, false)), (10, (32, true)), (114, (53, false))], 120),
  ([(35, true), (51, true), (9, true)], [(180, (63, false)), (195, (14, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (96, (23, false)), (111, (29, false)), (120, (32, false)), (217, (36, false)), (218, (34, false)), (11, (33, true)), (73, (12, false)), (4, (13, true)), (65, (16, false)), (5, (15, true)), (68, (25, false)), (71, (28, false)), (9, (27, true)), (76, (48, false)), (106, (57, false)), (190, (26, true)), (99, (38, false)), (12, (37, true)), (102, (50, false)), (16, (49, true)), (23, (1, false)), (0, (0, true)), (25, (60, false)), (50, (7, false)), (105, (56, false)), (128, (52, false)), (17, (53, true)), (131, (61, false)), (20, (62, true)), (63, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (59, (55, false)), (18, (54, true)), (103, (24, false)), (149, (42, true)), (40, (3, false)), (1, (5, true)), (33, (8, false)), (2, (6, true)), (39, (20, false)), (42, (44, false)), (43, (39, false))], 46),
  ([(26, false), (49, true), (29, true), (59, true), (17, true), (55, true)], [(69, (14, false)), (99, (38, false)), (102, (50, false)), (16, (48, true)), (22, (0, false)), (49, (6, false)), (76, (15, false)), (5, (16, true)), (65, (13, false)), (4, (12, true)), (67, (24, false)), (70, (27, false)), (9, (28, true)), (73, (33, false)), (80, (64, false)), (105, (56, false)), (18, (54, true)), (58, (9, false)), (107, (58, false)), (19, (57, true)), (91, (21, false)), (139, (51, false))], 142)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(51, true), (9, true)], [(180, (63, false)), (195, (14, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (96, (23, false)), (111, (29, false)), (120, (32, false)), (219, (35, true)), (54, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (56, (46, false)), (59, (55, false)), (62, (61, false)), (123, (38, false)), (126, (59, false)), (198, (7, true)), (44, (40, false)), (47, (43, false)), (50, (49, false)), (220, (26, false)), (210, (25, true)), (68, (13, false)), (4, (12, true)), (64, (15, false)), (5, (16, true)), (67, (24, false)), (70, (27, false)), (9, (28, true)), (73, (33, false)), (98, (37, false)), (12, (36, true)), (107, (58, false)), (19, (57, true)), (91, (21, false)), (7, (22, true)), (89, (52, false)), (17, (53, true)), (130, (60, false)), (20, (62, true)), (141, (56, false)), (18, (54, true))], 142),
  ([(12, false), (9, true)], [(64, (15, false)), (67, (24, false)), (70, (27, false)), (73, (33, false)), (180, (63, false)), (195, (14, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (5, (16, true)), (65, (13, false)), (77, (49, false)), (96, (23, false)), (111, (29, false)), (9, (28, true)), (107, (58, false)), (120, (32, false)), (221, (51, true)), (88, (21, false)), (7, (22, true)), (89, (52, false)), (112, (30, false)), (10, (31, true)), (116, (61, false)), (127, (36, false)), (139, (54, false)), (147, (55, false)), (18, (56, true)), (60, (11, false)), (3, (10, true)), (35, (4, false)), (53, (34, false)), (11, (35, true)), (56, (46, false)), (105, (26, false)), (8, (25, true)), (98, (37, false)), (12, (38, true))], 123),
  ([(9, true)], [(180, (63, false)), (195, (14, false)), (216, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (96, (23, false)), (111, (29, false)), (120, (32, false)), (221, (51, true)), (88, (21, false)), (7, (22, true)), (89, (52, false)), (92, (58, false)), (112, (30, false)), (10, (31, true)), (116, (61, false)), (127, (36, false)), (139, (54, false)), (222, (12, false)), (4, (13, true)), (65, (16, false)), (5, (15, true)), (68, (25, false)), (71, (28, false)), (9, (27, true)), (74, (34, false)), (76, (48, false)), (106, (57, false)), (19, (59, true)), (126, (35, false)), (11, (33, true)), (144, (56, false)), (18, (55, true)), (59, (10, false)), (3, (11, true)), (36, (5, false)), (57, (47, false)), (63, (62, false)), (20, (60, true)), (25, (0, false)), (0, (1, true)), (23, (49, false)), (16, (50, true)), (51, (8, false)), (102, (26, false)), (8, (24, true)), (145, (42, false)), (146, (4, false)), (1, (3, true)), (31, (6, false)), (2, (7, true)), (37, (18, false)), (44, (40, false)), (47, (43, false)), (14, (44, true)), (84, (20, false)), (6, (19, true)), (86, (46, false)), (15, (45, true)), (135, (41, false)), (13, (39, true))], 136),
  ([(51, false), (59, true), (28, true), (38, true)], [(88, (21, false)), (112, (30, false)), (127, (36, false)), (12, (37, true)), (98, (25, false)), (122, (34, false)), (128, (52, false)), (131, (61, false)), (139, (54, false)), (180, (63, false)), (223, (9, true)), (34, (3, false)), (52, (33, false)), (11, (35, true)), (54, (11, false)), (55, (45, false)), (61, (60, false)), (20, (62, true)), (27, (2, false)), (75, (14, false)), (117, (32, false)), (10, (31, true)), (119, (64, false)), (21, (65, true)), (81, (17, false)), (96, (23, false)), (7, (22, true)), (92, (58, false)), (19, (57, true)), (106, (27, false)), (9, (29, true))], 111)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(56, false), (38, true), (51, true), (25, true)], [(60, (11, false)), (105, (26, false)), (8, (24, true)), (67, (12, false)), (97, (36, false)), (12, (37, true)), (100, (48, false)), (103, (54, false)), (122, (34, false)), (128, (52, false)), (17, (53, true)), (90, (23, false)), (114, (32, false)), (131, (61, false))], 141),
  ([(13, false)], [(65, (16, false)), (68, (25, false)), (71, (28, false)), (74, (34, false)), (180, (63, false)), (223, (9, true)), (34, (3, false)), (52, (33, false)), (11, (35, true)), (54, (11, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (75, (14, false)), (123, (38, false)), (126, (59, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (224, (51, false)), (225, (56, false)), (18, (55, true)), (59, (10, false)), (140, (52, false)), (17, (53, true)), (90, (23, false)), (114, (32, false)), (143, (58, false)), (19, (57, true)), (91, (21, false)), (7, (22, true)), (95, (64, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (5, (15, true)), (64, (12, false)), (106, (27, false)), (9, (29, true))], 111),
  ([(12, false), (25, true), (17, true)], [(64, (15, false)), (5, (16, true)), (65, (13, false)), (67, (24, false)), (8, (26, true)), (69, (14, false)), (70, (27, false)), (73, (33, false)), (77, (49, false)), (80, (64, false)), (99, (38, false)), (102, (50, false)), (16, (48, true)), (22, (0, false)), (49, (6, false)), (105, (56, false)), (179, (9, false)), (180, (63, false)), (21, (65, true)), (30, (2, false)), (0, (1, true)), (26, (61, false)), (96, (23, false)), (111, (29, false)), (9, (28, true)), (107, (58, false)), (120, (32, false)), (221, (51, true)), (88, (21, false)), (7, (22, true)), (89, (52, false)), (112, (30, false)), (10, (31, true)), (127, (36, false)), (12, (37, true)), (122, (34, false)), (11, (35, true)), (54, (11, false)), (3, (10, true)), (35, (4, false)), (56, (46, false)), (59, (55, false)), (18, (54, true)), (126, (59, false)), (19, (57, true))], 139),
  ([(22, false), (51, true)], [(89, (52, false)), (17, (53, true)), (90, (23, false)), (92, (58, false)), (95, (64, false)), (114, (32, false)), (129, (38, false)), (141, (56, false)), (180, (63, false)), (21, (65, true)), (30, (2, false)), (81, (17, false)), (111, (29, false)), (221, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (18, (55, true)), (59, (10, false)), (61, (60, false)), (104, (25, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (226, (13, false)), (227, (12, false)), (4, (14, true)), (69, (26, false)), (8, (24, true)), (75, (35, false)), (11, (34, true)), (97, (36, false)), (12, (37, true))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(14, false), (25, true), (51, true)], [(66, (17, false)), (69, (26, false)), (8, (24, true)), (67, (12, false)), (72, (29, false)), (75, (35, false)), (97, (36, false)), (100, (48, false)), (103, (54, false)), (180, (63, false)), (189, (10, false)), (190, (9, true)), (34, (3, false)), (52, (33, false)), (11, (34, true)), (55, (45, false)), (61, (60, false)), (74, (13, false)), (122, (37, false)), (12, (38, true)), (125, (58, false)), (129, (53, false)), (17, (52, true)), (89, (22, false)), (113, (31, false)), (132, (62, false)), (20, (61, true)), (26, (1, false)), (140, (55, false)), (18, (56, true)), (60, (11, false)), (144, (59, false)), (19, (57, true)), (91, (21, false)), (7, (23, true)), (96, (65, false)), (21, (64, true)), (80, (16, false)), (5, (15, true)), (106, (27, false)), (9, (28, true))], 110),
  ([(25, true), (51, true)], [(180, (63, false)), (221, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (226, (13, false)), (228, (22, false)), (229, (14, false)), (4, (12, true)), (64, (15, false)), (67, (24, false)), (8, (26, true)), (70, (27, false)), (99, (38, false)), (102, (50, false)), (16, (49, true)), (23, (1, false)), (50, (7, false)), (77, (16, false)), (5, (17, true)), (81, (65, false)), (21, (64, true)), (105, (56, false)), (18, (55, true)), (59, (10, false)), (110, (28, false)), (9, (29, true)), (108, (59, false)), (119, (31, false)), (140, (52, false)), (17, (53, true)), (90, (23, false)), (7, (21, true)), (91, (57, false)), (19, (58, true)), (114, (32, false)), (10, (30, true)), (125, (34, false)), (11, (35, true)), (54, (11, false))], 143),
  ([(64, false), (59, true), (17, true)], [(29, (1, false)), (80, (16, false)), (5, (15, true)), (64, (12, false)), (76, (48, false)), (79, (63, false)), (95, (22, false)), (110, (28, false)), (119, (31, false)), (216, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (226, (13, false)), (4, (14, true)), (69, (26, false)), (72, (29, false)), (9, (27, true)), (75, (35, false)), (11, (34, true)), (53, (10, false)), (106, (57, false)), (19, (58, true)), (122, (37, false))], 125),
  ([(51, true)], [(180, (63, false)), (221, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (226, (13, false)), (228, (22, false)), (230, (25, true)), (98, (37, false)), (101, (49, false)), (16, (50, true)), (24, (2, false)), (51, (8, false)), (78, (17, false)), (102, (26, false)), (104, (55, false)), (18, (56, true)), (60, (11, false)), (141, (53, false)), (17, (52, true)), (113, (31, false)), (144, (59, false)), (231, (64, false)), (21, (65, true)), (96, (23, false)), (7, (21, true)), (91, (57, false)), (19, (58, true)), (107, (28, false)), (111, (29, false)), (9, (27, true)), (70, (12, false)), (4, (14, true)), (75, (35, false)), (11, (34, true)), (53, (10, false)), (120, (32, false)), (10, (30, true))], 125)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(65, false)], [(30, (2, false)), (81, (17, false)), (96, (23, false)), (111, (29, false)), (120, (32, false)), (180, (63, false)), (223, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (226, (13, false)), (232, (51, true)), (88, (21, false)), (7, (22, true)), (89, (52, false)), (92, (58, false)), (95, (64, false)), (112, (30, false)), (10, (31, true)), (116, (61, false)), (20, (62, true)), (63, (11, false)), (127, (36, false)), (132, (38, false)), (12, (37, true)), (98, (25, false)), (122, (34, false)), (11, (35, true)), (75, (14, false)), (4, (12, true)), (64, (15, false)), (5, (16, true)), (67, (24, false)), (8, (26, true)), (70, (27, false)), (9, (28, true)), (77, (49, false)), (16, (50, true)), (51, (8, false))], 102),
  ([], [(180, (63, false)), (223, (9, true)), (34, (3, false)), (52, (33, false)), (55, (45, false)), (58, (54, false)), (61, (60, false)), (175, (6, true)), (43, (39, false)), (46, (42, false)), (49, (48, false)), (226, (13, false)), (232, (51, true)), (88, (21, false)), (112, (30, false)), (127, (36, false)), (233, (65, false)), (21, (64, true)), (29, (1, false)), (80, (16, false)), (95, (22, false)), (7, (23, true)), (90, (53, false)), (93, (59, false)), (110, (28, false)), (119, (31, false)), (10, (32, true)), (117, (62, false)), (20, (61, true)), (62, (10, false)), (131, (37, false)), (12, (38, true)), (99, (26, false)), (123, (35, false)), (11, (34, true)), (125, (58, false)), (19, (57, true)), (106, (27, false)), (9, (29, true)), (72, (14, false)), (4, (12, true)), (64, (15, false)), (5, (17, true)), (67, (24, false)), (8, (25, true)), (78, (50, false)), (16, (49, true)), (50, (7, false))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : check db22 steps22 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27221

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27221 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 16), (0, 20), (0, 21), (1, 2), (1, 3), (1, 6), (1, 14), (2, 13), (2, 14), (2, 16), (3, 11), (3, 15), (3, 18), (3, 20), (4, 5), (4, 8), (4, 9), (4, 11), (5, 16), (5, 21), (6, 14), (6, 15), (7, 17), (7, 19), (7, 21), (8, 12), (8, 16), (8, 18), (9, 19), (9, 21), (10, 17), (10, 20), (10, 21), (11, 12), (11, 19), (12, 17), (12, 20), (13, 14), (13, 15), (17, 18), (18, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27221.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] _ PEqualNP.Outside.L_lib_27221.db0 (PEqualNP.Outside.L_lib_27221.steps0 ++ (PEqualNP.Outside.L_lib_27221.steps1 ++ (PEqualNP.Outside.L_lib_27221.steps2 ++ (PEqualNP.Outside.L_lib_27221.steps3 ++ (PEqualNP.Outside.L_lib_27221.steps4 ++ (PEqualNP.Outside.L_lib_27221.steps5 ++ (PEqualNP.Outside.L_lib_27221.steps6 ++ (PEqualNP.Outside.L_lib_27221.steps7 ++ (PEqualNP.Outside.L_lib_27221.steps8 ++ (PEqualNP.Outside.L_lib_27221.steps9 ++ (PEqualNP.Outside.L_lib_27221.steps10 ++ (PEqualNP.Outside.L_lib_27221.steps11 ++ (PEqualNP.Outside.L_lib_27221.steps12 ++ (PEqualNP.Outside.L_lib_27221.steps13 ++ (PEqualNP.Outside.L_lib_27221.steps14 ++ (PEqualNP.Outside.L_lib_27221.steps15 ++ (PEqualNP.Outside.L_lib_27221.steps16 ++ (PEqualNP.Outside.L_lib_27221.steps17 ++ (PEqualNP.Outside.L_lib_27221.steps18 ++ (PEqualNP.Outside.L_lib_27221.steps19 ++ (PEqualNP.Outside.L_lib_27221.steps20 ++ (PEqualNP.Outside.L_lib_27221.steps21 ++ PEqualNP.Outside.L_lib_27221.steps22)))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass0 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass1 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass2 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass3 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass4 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass5 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass6 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass7 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass8 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass9 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass10 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass11 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass12 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass13 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass14 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass15 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass16 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass17 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass18 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass19 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass20 ?_
  refine PEqualNP.Outside.L_lib_27221.append_checked _ _ _ PEqualNP.Outside.L_lib_27221.pass21 ?_
  exact PEqualNP.Outside.L_lib_27221.pass22
