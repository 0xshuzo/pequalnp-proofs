import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27769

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

private def anchor (e : ℕ × ℕ) : List Clause :=
  [[(3 * e.1, true)], [(3 * e.2 + 1, true)]]

private theorem normalized (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ edges)
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∃ c : ℕ → Fin 3, (∀ e ∈ edges, c e.1 ≠ c e.2) ∧ c e.1 = 0 ∧ c e.2 = 1 := by
  let p := Equiv.swap (col e.1) (0 : Fin 3)
  have hp : p (col e.1) = 0 := Equiv.swap_apply_left _ _
  have hn : p (col e.2) ≠ 0 := fun h => proper e he (p.injective (hp.trans h.symm))
  let q := Equiv.swap (p (col e.2)) (1 : Fin 3)
  refine ⟨fun v => q (p (col v)), ?_, ?_, ?_⟩
  · exact fun x hx h => proper x hx (p.injective (q.injective h))
  · change q (p (col e.1)) = 0
    rw [hp]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hn) (by decide)
  · exact Equiv.swap_apply_left _ _

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (e : ℕ × ℕ) (he : e ∈ edges)
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges ++ anchor e)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  obtain ⟨c, hc, h0, h1⟩ := normalized edges e he col proper
  refine check_sound (A := assign c) steps db ?_ hcheck
  intro cl hm
  rw [hdb] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact encode_sat vertices edges c hc _ hm
  · simp only [anchor, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨(3 * e.1, true), by simp, ?_⟩
      change assign c (3 * e.1 + (0 : Fin 3).val) = true
      rw [assign_var, h0]
      rfl
    · refine ⟨(3 * e.2 + 1, true), by simp, ?_⟩
      change assign c (3 * e.2 + (1 : Fin 3).val) = true
      rw [assign_var, h1]
      rfl

private def db0 : List Clause := [
  [(12, true), (13, true), (14, true)],
  [(45, true), (46, true), (47, true)],
  [(87, true), (88, true), (89, true)],
  [(15, true), (16, true), (17, true)],
  [(69, true), (70, true), (71, true)],
  [(30, true), (31, true), (32, true)],
  [(42, true), (43, true), (44, true)],
  [(96, true), (97, true), (98, true)],
  [(36, true), (37, true), (38, true)],
  [(81, true), (82, true), (83, true)],
  [(63, true), (64, true), (65, true)],
  [(99, true), (100, true), (101, true)],
  [(0, true), (1, true), (2, true)],
  [(66, true), (67, true), (68, true)],
  [(24, true), (25, true), (26, true)],
  [(84, true), (85, true), (86, true)],
  [(21, true), (22, true), (23, true)],
  [(102, true), (103, true), (104, true)],
  [(57, true), (58, true), (59, true)],
  [(39, true), (40, true), (41, true)],
  [(90, true), (91, true), (92, true)],
  [(72, true), (73, true), (74, true)],
  [(18, true), (19, true), (20, true)],
  [(48, true), (49, true), (50, true)],
  [(3, true), (4, true), (5, true)],
  [(54, true), (55, true), (56, true)],
  [(33, true), (34, true), (35, true)],
  [(93, true), (94, true), (95, true)],
  [(51, true), (52, true), (53, true)],
  [(78, true), (79, true), (80, true)],
  [(6, true), (7, true), (8, true)],
  [(9, true), (10, true), (11, true)],
  [(75, true), (76, true), (77, true)],
  [(27, true), (28, true), (29, true)],
  [(60, true), (61, true), (62, true)],
  [(0, false), (9, false)],
  [(1, false), (10, false)],
  [(2, false), (11, false)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(0, false), (33, false)],
  [(1, false), (34, false)],
  [(2, false), (35, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(0, false), (48, false)],
  [(1, false), (49, false)],
  [(2, false), (50, false)],
  [(0, false), (57, false)],
  [(1, false), (58, false)],
  [(2, false), (59, false)],
  [(0, false), (75, false)],
  [(1, false), (76, false)],
  [(2, false), (77, false)],
  [(0, false), (93, false)],
  [(1, false), (94, false)],
  [(2, false), (95, false)],
  [(0, false), (102, false)],
  [(1, false), (103, false)],
  [(2, false), (104, false)],
  [(3, false), (15, false)],
  [(4, false), (16, false)],
  [(5, false), (17, false)],
  [(3, false), (30, false)],
  [(4, false), (31, false)],
  [(5, false), (32, false)],
  [(3, false), (33, false)],
  [(4, false), (34, false)],
  [(5, false), (35, false)],
  [(3, false), (66, false)],
  [(4, false), (67, false)],
  [(5, false), (68, false)],
  [(6, false), (9, false)],
  [(7, false), (10, false)],
  [(8, false), (11, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(6, false), (45, false)],
  [(7, false), (46, false)],
  [(8, false), (47, false)],
  [(6, false), (84, false)],
  [(7, false), (85, false)],
  [(8, false), (86, false)],
  [(9, false), (36, false)],
  [(10, false), (37, false)],
  [(11, false), (38, false)],
  [(12, false), (18, false)],
  [(13, false), (19, false)],
  [(14, false), (20, false)],
  [(12, false), (48, false)],
  [(13, false), (49, false)],
  [(14, false), (50, false)],
  [(12, false), (54, false)],
  [(13, false), (55, false)],
  [(14, false), (56, false)],
  [(12, false), (99, false)],
  [(13, false), (100, false)],
  [(14, false), (101, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (81, false)],
  [(16, false), (82, false)],
  [(17, false), (83, false)],
  [(15, false), (99, false)],
  [(16, false), (100, false)],
  [(17, false), (101, false)],
  [(18, false), (72, false)],
  [(19, false), (73, false)],
  [(20, false), (74, false)],
  [(21, false), (54, false)],
  [(22, false), (55, false)],
  [(23, false), (56, false)],
  [(21, false), (69, false)],
  [(22, false), (70, false)],
  [(23, false), (71, false)],
  [(21, false), (81, false)],
  [(22, false), (82, false)],
  [(23, false), (83, false)],
  [(21, false), (99, false)],
  [(22, false), (100, false)],
  [(23, false), (101, false)],
  [(24, false), (69, false)],
  [(25, false), (70, false)],
  [(26, false), (71, false)],
  [(27, false), (51, false)],
  [(28, false), (52, false)],
  [(29, false), (53, false)],
  [(27, false), (66, false)],
  [(28, false), (67, false)],
  [(29, false), (68, false)],
  [(27, false), (72, false)],
  [(28, false), (73, false)],
  [(29, false), (74, false)],
  [(30, false), (81, false)],
  [(31, false), (82, false)],
  [(32, false), (83, false)],
  [(33, false), (96, false)],
  [(34, false), (97, false)],
  [(35, false), (98, false)],
  [(36, false), (42, false)],
  [(37, false), (43, false)],
  [(38, false), (44, false)],
  [(36, false), (45, false)],
  [(37, false), (46, false)],
  [(38, false), (47, false)],
  [(36, false), (102, false)],
  [(37, false), (103, false)],
  [(38, false), (104, false)],
  [(39, false), (51, false)],
  [(40, false), (52, false)],
  [(41, false), (53, false)],
  [(39, false), (72, false)],
  [(40, false), (73, false)],
  [(41, false), (74, false)],
  [(42, false), (51, false)],
  [(43, false), (52, false)],
  [(44, false), (53, false)],
  [(42, false), (63, false)],
  [(43, false), (64, false)],
  [(44, false), (65, false)],
  [(42, false), (66, false)],
  [(43, false), (67, false)],
  [(44, false), (68, false)],
  [(45, false), (63, false)],
  [(46, false), (64, false)],
  [(47, false), (65, false)],
  [(45, false), (90, false)],
  [(46, false), (91, false)],
  [(47, false), (92, false)],
  [(48, false), (78, false)],
  [(49, false), (79, false)],
  [(50, false), (80, false)],
  [(51, false), (102, false)],
  [(52, false), (103, false)],
  [(53, false), (104, false)],
  [(54, false), (78, false)],
  [(55, false), (79, false)],
  [(56, false), (80, false)],
  [(54, false), (84, false)],
  [(55, false), (85, false)],
  [(56, false), (86, false)],
  [(57, false), (60, false)],
  [(58, false), (61, false)],
  [(59, false), (62, false)],
  [(57, false), (96, false)],
  [(58, false), (97, false)],
  [(59, false), (98, false)],
  [(60, false), (63, false)],
  [(61, false), (64, false)],
  [(62, false), (65, false)],
  [(60, false), (75, false)],
  [(61, false), (76, false)],
  [(62, false), (77, false)],
  [(60, false), (90, false)],
  [(61, false), (91, false)],
  [(62, false), (92, false)],
  [(63, false), (96, false)],
  [(64, false), (97, false)],
  [(65, false), (98, false)],
  [(66, false), (87, false)],
  [(67, false), (88, false)],
  [(68, false), (89, false)],
  [(66, false), (96, false)],
  [(67, false), (97, false)],
  [(68, false), (98, false)],
  [(69, false), (84, false)],
  [(70, false), (85, false)],
  [(71, false), (86, false)],
  [(69, false), (93, false)],
  [(70, false), (94, false)],
  [(71, false), (95, false)],
  [(72, false), (99, false)],
  [(73, false), (100, false)],
  [(74, false), (101, false)],
  [(75, false), (78, false)],
  [(76, false), (79, false)],
  [(77, false), (80, false)],
  [(75, false), (87, false)],
  [(76, false), (88, false)],
  [(77, false), (89, false)],
  [(78, false), (90, false)],
  [(79, false), (91, false)],
  [(80, false), (92, false)],
  [(81, false), (93, false)],
  [(82, false), (94, false)],
  [(83, false), (95, false)],
  [(84, false), (90, false)],
  [(85, false), (91, false)],
  [(86, false), (92, false)],
  [(87, false), (93, false)],
  [(88, false), (94, false)],
  [(89, false), (95, false)],
  [(0, true)],
  [(94, true)]
]

private def steps0 : List Step := [
  ([(52, false), (54, true), (84, true), (90, true), (45, true), (63, true), (37, true), (72, true)], [(159, (40, false)), (165, (43, false)), (183, (103, false)), (242, (0, true)), (38, (18, false)), (44, (30, false)), (47, (33, false)), (50, (39, false)), (19, (41, true)), (62, (93, false)), (65, (102, false)), (17, (104, true)), (157, (38, false)), (8, (36, true)), (149, (42, false)), (6, (44, true)), (163, (74, false)), (21, (73, true)), (117, (19, false)), (22, (20, true)), (97, (14, false)), (169, (65, false)), (10, (64, true)), (172, (68, false)), (174, (46, false)), (1, (47, true)), (178, (92, false)), (20, (91, true)), (207, (97, false)), (222, (100, false)), (237, (85, false)), (15, (86, true)), (190, (56, false)), (25, (55, true)), (102, (13, false)), (0, (12, true)), (104, (99, false)), (11, (101, true)), (115, (17, false)), (120, (22, false)), (130, (23, false)), (16, (21, true)), (122, (69, false)), (125, (81, false)), (217, (71, false)), (4, (70, true)), (219, (94, false)), (27, (95, true)), (235, (83, false)), (9, (82, true)), (111, (16, false)), (3, (15, true)), (68, (3, false)), (144, (31, false)), (5, (32, true)), (73, (5, false)), (24, (4, true)), (75, (34, false)), (26, (35, true)), (78, (67, false)), (13, (66, true)), (148, (98, false)), (7, (96, true))], 212),
  ([(47, false), (44, true), (63, true), (37, true)], [(154, (38, false)), (8, (36, true)), (149, (42, false)), (6, (43, true)), (168, (64, false)), (10, (65, true))], 175),
  ([(54, true), (84, true), (15, true), (90, true), (45, true), (63, true), (37, true), (72, true), (51, true)], [(242, (0, true)), (38, (18, false)), (50, (39, false)), (243, (94, true)), (234, (82, false)), (244, (52, false)), (28, (53, true)), (160, (41, false)), (19, (40, true)), (162, (73, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (166, (44, false)), (223, (101, false)), (245, (47, false)), (1, (46, true)), (177, (91, false)), (20, (92, true)), (238, (86, false)), (15, (85, true)), (189, (55, false)), (25, (56, true)), (103, (14, false)), (0, (12, true)), (104, (99, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (112, (83, false)), (9, (81, true)), (121, (23, false)), (125, (21, false)), (16, (22, true))], 129),
  ([(6, false), (37, true), (51, true), (63, true), (72, true), (90, true), (79, true), (15, true)], [(86, (45, false)), (89, (84, false)), (242, (0, true)), (38, (18, false)), (50, (39, false)), (53, (48, false)), (246, (54, true)), (101, (12, false)), (185, (78, false)), (29, (80, true)), (181, (50, false)), (23, (49, true)), (99, (13, false)), (0, (14, true)), (97, (20, false)), (22, (19, true)), (117, (73, false)), (21, (74, true)), (163, (41, false)), (19, (40, true)), (159, (52, false)), (28, (53, true)), (166, (44, false)), (232, (92, false)), (20, (91, true)), (177, (46, false)), (1, (47, true)), (154, (38, false)), (8, (36, true)), (149, (42, false)), (6, (43, true)), (168, (64, false)), (10, (65, true))], 175)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(44, false), (47, true), (63, true), (37, true)], [(151, (38, false)), (8, (36, true)), (152, (45, false)), (1, (46, true)), (169, (65, false)), (10, (64, true))], 174),
  ([(21, false), (101, true), (15, true)], [(125, (81, false)), (128, (99, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (112, (83, false)), (9, (82, true)), (234, (94, false))], 243),
  ([(74, false), (54, true), (23, true), (15, true)], [(118, (20, false)), (223, (101, false)), (242, (0, true)), (38, (18, false)), (22, (19, true)), (96, (13, false)), (249, (21, false)), (16, (22, true)), (120, (55, false)), (25, (56, true)), (103, (14, false)), (0, (12, true)), (104, (99, false)), (11, (100, true))], 129),
  ([(52, false), (37, true), (44, true)], [(165, (43, false)), (6, (42, true)), (149, (36, false)), (8, (38, true)), (157, (104, false)), (183, (103, false)), (17, (102, true)), (65, (0, false))], 242)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(45, true), (37, true), (90, true), (63, true), (15, true), (72, true), (51, true), (79, true), (47, true)], [(1, (46, true)), (174, (64, false)), (10, (65, true)), (169, (44, false)), (177, (91, false)), (20, (92, true)), (232, (80, false)), (29, (78, true)), (185, (54, false)), (242, (0, true)), (50, (39, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (246, (84, true)), (215, (69, false)), (4, (71, true)), (124, (23, false)), (250, (74, false)), (21, (73, true)), (162, (40, false)), (19, (41, true)), (160, (53, false)), (28, (52, true)), (165, (43, false)), (6, (42, true)), (149, (36, false)), (8, (38, true)), (157, (104, false)), (17, (103, true))], 183),
  ([(23, false), (86, true), (90, true), (79, true)], [(121, (56, false)), (124, (71, false)), (243, (94, true)), (219, (70, false)), (4, (69, true)), (215, (84, false)), (15, (85, true)), (189, (55, false)), (25, (54, true)), (185, (78, false)), (29, (80, true)), (232, (92, false)), (20, (91, true))], 237),
  ([(10, false), (79, true), (90, true), (15, true), (72, true), (51, true), (63, true)], [(81, (7, false)), (93, (37, false)), (242, (0, true)), (38, (18, false)), (50, (39, false)), (247, (6, false)), (30, (8, true)), (88, (47, false)), (91, (86, false)), (248, (44, false)), (251, (52, false)), (28, (53, true)), (160, (41, false)), (19, (40, true)), (162, (73, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (223, (101, false)), (249, (21, false)), (253, (23, false)), (16, (22, true)), (120, (55, false)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (14, true)), (103, (56, false)), (25, (54, true)), (185, (78, false)), (29, (80, true)), (188, (84, false)), (15, (85, true)), (232, (92, false)), (20, (91, true))], 237),
  ([(54, false), (38, true), (63, true), (51, true), (72, true), (90, true), (79, true)], [(101, (12, false)), (185, (78, false)), (29, (80, true)), (181, (50, false)), (232, (92, false)), (20, (91, true)), (177, (46, false)), (242, (0, true)), (38, (18, false)), (50, (39, false)), (53, (48, false)), (23, (49, true)), (65, (102, false)), (99, (13, false)), (0, (14, true)), (97, (20, false)), (22, (19, true)), (117, (73, false)), (21, (74, true)), (163, (41, false)), (19, (40, true)), (159, (52, false)), (28, (53, true)), (166, (44, false)), (184, (104, false)), (17, (103, true)), (156, (37, false)), (8, (36, true)), (149, (42, false)), (6, (43, true)), (152, (45, false)), (1, (47, true)), (168, (64, false)), (10, (65, true))], 175)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(37, true), (47, true), (63, true), (15, true), (72, true), (51, true), (79, true), (90, true)], [(242, (0, true)), (35, (9, false)), (38, (18, false)), (50, (39, false)), (247, (6, false)), (248, (44, false)), (251, (52, false)), (28, (53, true)), (160, (41, false)), (19, (40, true)), (162, (73, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (223, (101, false)), (249, (21, false)), (252, (45, true)), (152, (36, false)), (8, (38, true)), (94, (11, false)), (31, (10, true)), (81, (7, false)), (30, (8, true)), (91, (86, false)), (253, (23, false)), (16, (22, true)), (120, (55, false)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (14, true)), (103, (56, false)), (25, (54, true)), (185, (78, false)), (29, (80, true)), (188, (84, false)), (15, (85, true)), (232, (92, false)), (20, (91, true))], 237),
  ([(47, true), (79, true), (51, true), (63, true), (15, true), (72, true), (90, true)], [(242, (0, true)), (35, (9, false)), (38, (18, false)), (41, (24, false)), (50, (39, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (254, (10, false)), (31, (11, true)), (82, (8, false)), (94, (38, false)), (255, (54, false)), (256, (37, true)), (153, (46, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (84, (25, false)), (14, (26, true)), (90, (85, false)), (133, (71, false)), (4, (69, true)), (122, (21, false)), (156, (103, false)), (17, (104, true)), (184, (53, false)), (28, (52, true)), (159, (40, false)), (19, (41, true)), (163, (74, false)), (21, (73, true)), (117, (19, false)), (22, (20, true)), (97, (14, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (25, (55, true)), (102, (13, false)), (0, (12, true)), (104, (99, false)), (120, (22, false)), (16, (23, true)), (130, (101, false)), (11, (100, true))], 222),
  ([(69, false), (100, true), (14, true), (54, true), (85, true)], [(122, (21, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (25, (55, true)), (102, (13, false)), (0, (12, true)), (104, (99, false)), (11, (101, true)), (120, (22, false)), (16, (23, true))], 130),
  ([(71, false), (8, true), (85, true)], [(133, (26, false)), (217, (86, false)), (15, (84, true)), (89, (6, false)), (30, (7, true)), (84, (25, false)), (14, (24, true)), (41, (0, false))], 242)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(73, false), (69, false), (54, true), (85, true)], [(117, (19, false)), (122, (21, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (25, (55, true)), (102, (13, false)), (120, (22, false)), (16, (23, true)), (130, (101, false)), (222, (100, false)), (11, (99, true)), (104, (12, false)), (0, (14, true)), (97, (20, false)), (22, (18, true)), (38, (0, false))], 242),
  ([(79, true), (51, true), (63, true), (72, true), (90, true), (15, true)], [(242, (0, true)), (35, (9, false)), (50, (39, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (254, (10, false)), (31, (11, true)), (82, (8, false)), (94, (38, false)), (255, (54, false)), (257, (47, true)), (175, (65, false)), (10, (64, true)), (168, (43, false)), (178, (92, false)), (20, (91, true)), (237, (85, false)), (259, (71, false)), (4, (69, true)), (260, (73, false)), (21, (74, true)), (163, (41, false)), (19, (40, true)), (159, (52, false)), (28, (53, true)), (166, (44, false)), (6, (42, true)), (149, (36, false)), (8, (37, true)), (156, (103, false)), (17, (104, true))], 184),
  ([(37, true), (52, false), (47, true), (63, true)], [(165, (43, false)), (183, (103, false)), (242, (0, true)), (65, (102, false)), (17, (104, true)), (157, (38, false)), (8, (36, true)), (149, (42, false)), (6, (44, true)), (152, (45, false)), (1, (46, true)), (169, (65, false)), (10, (64, true))], 174),
  ([(54, true), (47, true), (63, true), (51, true), (72, true), (15, true), (55, true)], [(25, (56, true)), (121, (23, false)), (190, (86, false)), (242, (0, true)), (35, (9, false)), (41, (24, false)), (50, (39, false)), (243, (94, true)), (219, (70, false)), (250, (74, false)), (21, (73, true)), (162, (40, false)), (19, (41, true)), (160, (53, false)), (28, (52, true)), (262, (37, true)), (93, (10, false)), (31, (11, true)), (82, (8, false)), (153, (46, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (84, (25, false)), (14, (26, true)), (90, (85, false)), (15, (84, true)), (133, (71, false)), (4, (69, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(27, false), (63, true), (90, true)], [(107, (15, false)), (134, (51, false)), (140, (72, false)), (242, (0, true)), (35, (9, false)), (38, (18, false)), (50, (39, false)), (53, (48, false)), (261, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (186, (55, false)), (231, (91, false)), (20, (92, true)), (178, (47, false)), (238, (86, false)), (263, (54, true)), (101, (12, false)), (0, (13, true)), (96, (19, false)), (22, (20, true)), (118, (74, false)), (21, (73, true)), (162, (40, false)), (19, (41, true)), (160, (53, false)), (28, (52, true)), (188, (84, false)), (15, (85, true)), (90, (7, false)), (262, (37, true)), (93, (10, false)), (31, (11, true)), (82, (8, false)), (30, (6, true)), (86, (45, false)), (1, (46, true))], 153),
  ([(29, false), (101, true), (21, true), (73, true)], [(109, (17, false)), (142, (74, false)), (21, (72, true)), (221, (99, false)), (11, (100, true)), (114, (16, false)), (3, (15, true)), (110, (81, false)), (129, (22, false)), (16, (23, true)), (127, (83, false)), (9, (82, true)), (234, (94, false))], 243),
  ([(14, false), (21, true), (63, true), (43, true), (53, true), (27, true)], [(97, (20, false)), (106, (101, false)), (242, (0, true)), (38, (18, false)), (22, (19, true)), (47, (33, false)), (117, (73, false)), (243, (94, true)), (234, (82, false)), (265, (29, false)), (33, (28, true)), (108, (16, false)), (135, (52, false)), (28, (51, true)), (138, (67, false)), (164, (42, false)), (6, (44, true)), (169, (65, false)), (10, (64, true)), (172, (68, false)), (13, (66, true)), (77, (3, false)), (207, (97, false)), (212, (96, false)), (7, (98, true)), (148, (35, false)), (26, (34, true)), (75, (4, false)), (24, (5, true)), (70, (17, false)), (3, (15, true)), (110, (81, false)), (9, (83, true)), (113, (99, false)), (11, (100, true)), (127, (23, false)), (16, (22, true))], 129),
  ([(54, false), (79, true), (14, true)], [(101, (12, false)), (0, (13, true)), (99, (49, false)), (185, (78, false)), (29, (80, true)), (181, (50, false)), (23, (48, true)), (53, (0, false))], 242)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(85, true), (43, true), (63, true), (53, true), (90, true), (8, true)], [(242, (0, true)), (47, (33, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (259, (71, false)), (4, (69, true)), (122, (21, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (238, (92, false)), (20, (91, true)), (231, (79, false)), (264, (27, false)), (266, (14, false)), (267, (54, false)), (25, (55, true)), (102, (13, false)), (0, (12, true)), (104, (99, false)), (120, (22, false)), (16, (23, true)), (127, (83, false)), (9, (81, true)), (110, (15, false)), (130, (101, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (70, (5, false)), (109, (29, false)), (33, (28, true)), (135, (52, false)), (28, (51, true)), (138, (67, false)), (164, (42, false)), (6, (44, true)), (169, (65, false)), (10, (64, true)), (172, (68, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (75, (34, false)), (26, (35, true)), (148, (98, false)), (207, (97, false)), (7, (96, true))], 212),
  ([(37, false), (90, true), (63, true)], [(93, (10, false)), (150, (43, false)), (153, (46, false)), (156, (103, false)), (242, (0, true)), (35, (9, false)), (31, (11, true)), (65, (102, false)), (17, (104, true)), (82, (8, false)), (184, (53, false)), (268, (85, true)), (90, (7, false)), (30, (6, true)), (86, (45, false)), (1, (47, true)), (178, (92, false)), (20, (91, true))], 237),
  ([(5, false), (98, true), (67, true)], [(76, (35, false)), (79, (68, false)), (13, (66, true)), (212, (96, false)), (7, (97, true)), (147, (34, false)), (26, (33, true)), (47, (0, false))], 242),
  ([(83, false), (5, true), (16, true)], [(112, (17, false)), (3, (15, true)), (68, (3, false)), (24, (4, true)), (72, (31, false)), (145, (32, false)), (5, (30, true)), (44, (0, false))], 242)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(85, false), (16, true), (54, true), (73, true), (67, true), (63, true), (42, true), (90, true)], [(189, (55, false)), (25, (56, true)), (103, (14, false)), (121, (23, false)), (237, (91, false)), (20, (92, true)), (178, (47, false)), (242, (0, true)), (38, (18, false)), (243, (94, true)), (234, (82, false)), (269, (37, false)), (248, (44, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (208, (98, false)), (270, (5, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (16, (22, true)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (13, true)), (96, (19, false)), (22, (20, true)), (118, (74, false)), (21, (72, true))], 221),
  ([(86, false), (47, true), (37, true), (90, true)], [(91, (8, false)), (238, (92, false)), (20, (91, true)), (177, (46, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (81, (10, false)), (152, (36, false)), (8, (38, true)), (94, (11, false)), (31, (9, true)), (35, (0, false))], 242),
  ([(86, false), (85, true), (53, true), (90, true), (63, true)], [(91, (8, false)), (238, (92, false)), (20, (91, true)), (177, (46, false)), (242, (0, true)), (35, (9, false)), (268, (43, true)), (150, (37, false)), (168, (64, false)), (10, (65, true)), (175, (47, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (81, (10, false)), (31, (11, true)), (94, (38, false)), (8, (36, true))], 152),
  ([(28, false), (53, true), (54, true), (63, true), (90, true)], [(108, (16, false)), (135, (52, false)), (28, (51, true)), (138, (67, false)), (141, (73, false)), (164, (42, false)), (242, (0, true)), (38, (18, false)), (41, (24, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (269, (37, false)), (272, (85, false)), (274, (86, false)), (15, (84, true)), (89, (6, false)), (215, (69, false)), (4, (71, true)), (124, (23, false)), (133, (26, false)), (14, (25, true)), (84, (7, false)), (30, (8, true)), (88, (47, false)), (248, (44, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (208, (98, false)), (270, (5, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (16, (22, true)), (120, (55, false)), (25, (56, true)), (103, (14, false)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (13, true)), (96, (19, false)), (22, (20, true)), (118, (74, false)), (21, (72, true))], 221)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(43, false), (17, true), (68, true), (63, true)], [(168, (64, false)), (10, (65, true)), (171, (67, false)), (13, (66, true)), (77, (3, false)), (208, (98, false)), (212, (96, false)), (7, (97, true)), (147, (34, false)), (242, (0, true)), (44, (30, false)), (47, (33, false)), (26, (35, true)), (76, (5, false)), (24, (4, true)), (69, (16, false)), (3, (15, true)), (72, (31, false)), (5, (32, true)), (110, (81, false)), (145, (83, false)), (9, (82, true)), (234, (94, false))], 243),
  ([(47, true), (53, true), (43, true), (37, true), (63, true)], [(242, (0, true)), (65, (102, false)), (248, (44, false)), (6, (42, true)), (149, (36, false)), (8, (38, true)), (157, (104, false)), (17, (103, true)), (164, (51, false)), (28, (52, true))], 183),
  ([(53, true), (54, true), (63, true), (90, true)], [(242, (0, true)), (38, (18, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (264, (27, false)), (269, (37, false)), (275, (28, false)), (33, (29, true)), (109, (17, false)), (139, (68, false)), (142, (74, false)), (276, (43, false)), (277, (47, true)), (88, (8, false)), (178, (92, false)), (20, (91, true)), (237, (85, false)), (259, (71, false)), (4, (69, true)), (122, (21, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (25, (55, true)), (102, (13, false)), (120, (22, false)), (16, (23, true)), (127, (83, false)), (9, (81, true)), (110, (15, false)), (3, (16, true)), (114, (100, false)), (130, (101, false)), (11, (99, true)), (104, (12, false)), (0, (14, true)), (97, (20, false)), (22, (19, true)), (117, (73, false)), (21, (72, true))], 221),
  ([(23, false), (54, true), (90, true), (86, true)], [(121, (56, false)), (25, (55, true)), (124, (71, false)), (189, (85, false)), (15, (84, true)), (215, (69, false)), (4, (70, true)), (219, (94, false))], 243)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(81, false), (23, true), (73, true), (54, true), (16, true)], [(110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (16, (22, true)), (120, (55, false)), (25, (56, true)), (103, (14, false)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (13, true)), (96, (19, false)), (221, (72, false)), (21, (74, true)), (118, (20, false)), (22, (18, true)), (38, (0, false))], 242),
  ([(54, true), (73, true), (63, true), (90, true)], [(242, (0, true)), (44, (30, false)), (47, (33, false)), (243, (94, true)), (234, (82, false)), (264, (27, false)), (269, (37, false)), (278, (53, true)), (136, (29, false)), (33, (28, true)), (108, (16, false)), (138, (67, false)), (166, (44, false)), (245, (47, false)), (273, (86, false)), (279, (23, false)), (280, (81, false)), (9, (83, true)), (112, (17, false)), (3, (15, true)), (68, (3, false)), (145, (32, false)), (5, (31, true)), (72, (4, false)), (24, (5, true)), (76, (35, false)), (26, (34, true)), (79, (68, false)), (13, (66, true)), (147, (97, false)), (170, (42, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (208, (98, false)), (7, (96, true))], 212),
  ([(68, true), (47, true), (27, true), (37, true), (63, true), (17, true), (66, true)], [(13, (67, true)), (138, (28, false)), (33, (29, true)), (136, (53, false)), (171, (43, false)), (242, (0, true)), (65, (102, false)), (248, (44, false)), (6, (42, true)), (149, (36, false)), (8, (38, true)), (157, (104, false)), (17, (103, true)), (164, (51, false)), (28, (52, true))], 183),
  ([(47, true), (73, true), (63, true), (90, true)], [(242, (0, true)), (38, (18, false)), (44, (30, false)), (53, (48, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (240, (88, false)), (264, (27, false)), (269, (37, false)), (273, (86, false)), (281, (54, true)), (101, (12, false)), (185, (78, false)), (188, (84, false)), (15, (85, true)), (237, (91, false)), (20, (92, true)), (232, (80, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (0, (13, true)), (96, (19, false)), (22, (20, true)), (105, (100, false)), (118, (74, false)), (21, (72, true)), (221, (99, false)), (11, (101, true)), (115, (17, false)), (225, (76, false)), (32, (77, true)), (229, (89, false)), (2, (87, true)), (209, (66, false)), (282, (68, true)), (79, (5, false)), (139, (29, false)), (33, (28, true)), (108, (16, false)), (3, (15, true)), (68, (3, false)), (24, (4, true)), (72, (31, false)), (5, (32, true)), (110, (81, false)), (9, (83, true))], 145)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(47, false), (63, true), (90, true)], [(88, (8, false)), (154, (38, false)), (175, (65, false)), (10, (64, true)), (168, (43, false)), (178, (92, false)), (20, (91, true)), (237, (85, false)), (242, (0, true)), (65, (102, false)), (268, (53, true)), (166, (44, false)), (6, (42, true)), (149, (36, false)), (8, (37, true)), (156, (103, false)), (17, (104, true))], 184),
  ([(60, false)], [(197, (63, false)), (203, (90, false)), (242, (0, true)), (44, (30, false)), (47, (33, false)), (243, (94, true)), (234, (82, false)), (264, (27, false)), (269, (37, false)), (284, (47, false)), (248, (44, false)), (251, (52, false)), (283, (73, true)), (141, (28, false)), (33, (29, true)), (109, (17, false)), (136, (53, false)), (28, (51, true)), (139, (68, false)), (164, (42, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (171, (67, false)), (13, (66, true)), (77, (3, false)), (208, (98, false)), (212, (96, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (24, (4, true)), (69, (16, false)), (3, (15, true)), (72, (31, false)), (5, (32, true)), (110, (81, false)), (9, (83, true))], 145),
  ([(29, false), (37, true), (47, true), (63, true)], [(109, (17, false)), (136, (53, false)), (139, (68, false)), (242, (0, true)), (44, (30, false)), (47, (33, false)), (243, (94, true)), (234, (82, false)), (248, (44, false)), (251, (52, false)), (28, (51, true)), (164, (42, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (171, (67, false)), (13, (66, true)), (77, (3, false)), (208, (98, false)), (212, (96, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (24, (4, true)), (69, (16, false)), (3, (15, true)), (72, (31, false)), (5, (32, true)), (110, (81, false)), (9, (83, true))], 145),
  ([(16, true), (17, true), (5, true)], [(3, (15, true)), (68, (3, false)), (24, (4, true)), (72, (31, false)), (110, (81, false)), (242, (0, true)), (44, (30, false)), (5, (32, true)), (145, (83, false)), (9, (82, true)), (234, (94, false))], 243)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(16, false), (80, true), (47, true), (63, true), (52, true), (29, true), (5, true)], [(108, (28, false)), (33, (27, true)), (114, (100, false)), (134, (51, false)), (28, (53, true)), (140, (72, false)), (160, (41, false)), (184, (104, false)), (242, (0, true)), (35, (9, false)), (38, (18, false)), (50, (39, false)), (19, (40, true)), (53, (48, false)), (65, (102, false)), (17, (103, true)), (156, (37, false)), (162, (73, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (223, (101, false)), (11, (99, true)), (104, (12, false)), (0, (14, true)), (100, (50, false)), (23, (49, true)), (103, (56, false)), (128, (21, false)), (180, (79, false)), (29, (78, true)), (185, (54, false)), (25, (55, true)), (120, (22, false)), (16, (23, true)), (124, (71, false)), (189, (85, false)), (230, (90, false)), (243, (94, true)), (219, (70, false)), (4, (69, true)), (215, (84, false)), (15, (86, true)), (91, (8, false)), (238, (92, false)), (20, (91, true)), (177, (46, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (81, (10, false)), (31, (11, true)), (94, (38, false)), (8, (36, true))], 152),
  ([(13, false), (73, true), (101, true)], [(96, (19, false)), (105, (100, false)), (11, (99, true)), (221, (72, false)), (21, (74, true)), (118, (20, false)), (22, (18, true)), (38, (0, false))], 242),
  ([(73, false), (52, true), (29, true)], [(141, (28, false)), (33, (27, true)), (134, (51, false)), (28, (53, true)), (160, (41, false)), (162, (40, false)), (19, (39, true)), (50, (0, false))], 242),
  ([(5, true), (52, true), (63, true), (47, true), (29, true)], [(242, (0, true)), (53, (48, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (285, (60, false)), (290, (73, false)), (283, (90, true)), (176, (45, false)), (1, (46, true)), (174, (64, false)), (10, (65, true)), (199, (62, false)), (34, (61, true)), (201, (76, false)), (32, (77, true)), (226, (80, false)), (230, (78, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (186, (55, false)), (288, (16, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (289, (13, false)), (0, (12, true)), (101, (54, false)), (25, (56, true)), (104, (99, false)), (11, (100, true)), (121, (23, false)), (16, (22, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(37, true), (63, true), (47, true)], [(242, (0, true)), (38, (18, false)), (53, (48, false)), (59, (75, false)), (243, (94, true)), (240, (88, false)), (248, (44, false)), (251, (52, false)), (285, (60, false)), (286, (29, false)), (290, (73, false)), (283, (90, true)), (176, (45, false)), (1, (46, true)), (174, (64, false)), (10, (65, true)), (199, (62, false)), (34, (61, true)), (201, (76, false)), (32, (77, true)), (226, (80, false)), (229, (89, false)), (2, (87, true)), (209, (66, false)), (230, (78, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (291, (5, true)), (70, (17, false)), (79, (68, false)), (13, (67, true)), (138, (28, false)), (33, (27, true)), (107, (15, false)), (3, (16, true)), (114, (100, false)), (140, (72, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (0, (12, true)), (104, (99, false)), (11, (101, true))], 223),
  ([(63, true), (47, true)], [(242, (0, true)), (35, (9, false)), (41, (24, false)), (47, (33, false)), (56, (57, false)), (59, (75, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (285, (60, false)), (292, (37, true)), (93, (10, false)), (31, (11, true)), (82, (8, false)), (150, (43, false)), (153, (46, false)), (1, (45, true)), (86, (6, false)), (30, (7, true)), (84, (25, false)), (14, (26, true)), (90, (85, false)), (133, (71, false)), (4, (69, true)), (122, (21, false)), (156, (103, false)), (17, (104, true)), (176, (90, false)), (184, (53, false)), (215, (84, false)), (15, (86, true)), (190, (56, false)), (238, (92, false)), (20, (91, true)), (204, (61, false)), (34, (62, true)), (193, (59, false)), (18, (58, true)), (195, (97, false)), (202, (77, false)), (32, (76, true)), (225, (79, false)), (264, (27, false)), (266, (14, false)), (267, (54, false)), (25, (55, true)), (102, (13, false)), (0, (12, true)), (104, (99, false)), (120, (22, false)), (16, (23, true)), (127, (83, false)), (9, (81, true)), (110, (15, false)), (130, (101, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (70, (5, false)), (109, (29, false)), (33, (28, true)), (135, (52, false)), (28, (51, true)), (138, (67, false)), (164, (42, false)), (6, (44, true)), (172, (68, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (75, (34, false)), (26, (35, true)), (148, (98, false)), (7, (96, true))], 212),
  ([(27, false), (68, true), (42, true), (52, true)], [(134, (51, false)), (28, (53, true)), (137, (66, false)), (13, (67, true)), (166, (44, false)), (6, (43, true))], 171),
  ([(55, false), (27, true), (17, true), (73, true), (84, true)], [(120, (22, false)), (189, (85, false)), (15, (86, true)), (217, (71, false)), (243, (94, true)), (219, (70, false)), (4, (69, true)), (122, (21, false)), (16, (23, true)), (127, (83, false)), (130, (101, false)), (234, (82, false)), (9, (81, true)), (110, (15, false)), (3, (16, true)), (108, (28, false)), (33, (29, true)), (114, (100, false)), (11, (99, true)), (142, (74, false)), (21, (72, true))], 221)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(5, false), (52, true), (73, true), (84, true), (42, true), (96, true), (78, true)], [(70, (17, false)), (73, (32, false)), (76, (35, false)), (79, (68, false)), (242, (0, true)), (44, (30, false)), (5, (31, true)), (47, (33, false)), (26, (34, true)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (144, (82, false)), (147, (97, false)), (7, (98, true)), (196, (59, false)), (18, (58, true)), (192, (61, false)), (285, (60, false)), (34, (62, true)), (202, (77, false)), (32, (76, true)), (225, (79, false)), (29, (80, true)), (181, (50, false)), (23, (49, true)), (99, (13, false)), (187, (56, false)), (294, (27, false)), (295, (55, false)), (25, (54, true)), (101, (12, false)), (0, (14, true)), (106, (101, false)), (119, (21, false)), (265, (29, false)), (33, (28, true)), (108, (16, false)), (3, (15, true)), (110, (81, false)), (9, (83, true)), (113, (99, false)), (11, (100, true)), (127, (23, false)), (16, (22, true))], 129),
  ([(98, false), (67, true), (5, true)], [(148, (35, false)), (214, (68, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (75, (34, false)), (26, (33, true)), (47, (0, false))], 242),
  ([(28, false), (5, true), (78, true), (96, true)], [(108, (16, false)), (138, (67, false)), (141, (73, false)), (242, (0, true)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (285, (60, false)), (289, (13, false)), (297, (98, false)), (7, (97, true)), (195, (58, false)), (18, (59, true)), (193, (62, false)), (34, (61, true)), (201, (76, false)), (32, (77, true)), (226, (80, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (0, (12, true)), (101, (54, false)), (104, (99, false)), (11, (100, true)), (129, (22, false)), (16, (23, true)), (121, (56, false)), (25, (55, true))], 186),
  ([(17, false), (52, true), (78, true), (96, true), (42, true), (73, true), (28, true)], [(109, (29, false)), (33, (27, true)), (112, (83, false)), (115, (101, false)), (134, (51, false)), (28, (53, true)), (137, (66, false)), (140, (72, false)), (21, (74, true)), (118, (20, false)), (166, (44, false)), (6, (43, true)), (171, (67, false)), (13, (68, true)), (214, (98, false)), (7, (97, true)), (195, (58, false)), (242, (0, true)), (38, (18, false)), (22, (19, true)), (53, (48, false)), (56, (57, false)), (18, (59, true)), (59, (75, false)), (96, (13, false)), (193, (62, false)), (243, (94, true)), (234, (82, false)), (9, (81, true)), (125, (21, false)), (285, (60, false)), (34, (61, true)), (201, (76, false)), (32, (77, true)), (226, (80, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (0, (12, true)), (101, (54, false)), (104, (99, false)), (11, (100, true)), (129, (22, false)), (16, (23, true)), (121, (56, false)), (25, (55, true))], 186)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(101, true), (14, true), (100, true), (73, true)], [(11, (99, true)), (104, (12, false)), (0, (13, true)), (96, (19, false)), (221, (72, false)), (21, (74, true)), (118, (20, false)), (22, (18, true)), (38, (0, false))], 242),
  ([(14, true), (66, true), (96, true), (78, true), (17, true), (73, true), (84, true), (28, true), (100, true)], [(242, (0, true)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (219, (70, false)), (285, (60, false)), (300, (101, true)), (130, (23, false)), (223, (74, false)), (21, (72, true)), (140, (27, false)), (33, (29, true)), (139, (68, false)), (13, (67, true)), (213, (97, false)), (7, (98, true)), (196, (59, false)), (18, (58, true)), (192, (61, false)), (34, (62, true)), (202, (77, false)), (32, (76, true)), (225, (79, false)), (29, (80, true)), (181, (50, false)), (23, (49, true)), (99, (13, false)), (0, (12, true)), (101, (54, false)), (187, (56, false)), (25, (55, true)), (120, (22, false)), (16, (21, true)), (122, (69, false)), (4, (71, true)), (189, (85, false)), (15, (86, true))], 217),
  ([(52, true), (78, true), (42, true), (96, true), (73, true), (84, true)], [(242, (0, true)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (285, (60, false)), (296, (5, false)), (298, (28, false)), (299, (17, false)), (287, (16, true)), (69, (4, false)), (24, (3, true)), (77, (66, false)), (114, (100, false)), (301, (14, true)), (100, (50, false)), (23, (49, true)), (106, (101, false)), (11, (99, true)), (180, (79, false)), (29, (80, true)), (221, (72, false)), (21, (74, true)), (142, (29, false)), (33, (27, true)), (134, (51, false)), (28, (53, true)), (166, (44, false)), (6, (43, true)), (171, (67, false)), (13, (68, true)), (214, (98, false)), (7, (97, true)), (195, (58, false)), (18, (59, true)), (193, (62, false)), (34, (61, true)), (201, (76, false)), (32, (77, true))], 226),
  ([(101, true), (78, true), (96, true), (55, true), (29, false), (73, true), (99, true)], [(11, (100, true)), (109, (17, false)), (114, (16, false)), (3, (15, true)), (68, (3, false)), (110, (81, false)), (129, (22, false)), (136, (53, false)), (242, (0, true)), (35, (9, false)), (41, (24, false)), (44, (30, false)), (47, (33, false)), (56, (57, false)), (59, (75, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (9, (83, true)), (127, (23, false)), (16, (21, true)), (119, (54, false)), (25, (56, true)), (122, (69, false)), (4, (71, true)), (133, (26, false)), (14, (25, true)), (84, (7, false)), (145, (32, false)), (5, (31, true)), (72, (4, false)), (24, (5, true)), (76, (35, false)), (26, (34, true)), (147, (97, false)), (7, (98, true)), (187, (80, false)), (29, (79, true)), (196, (59, false)), (18, (58, true)), (192, (61, false)), (208, (65, false)), (225, (76, false)), (32, (77, true)), (202, (62, false)), (34, (60, true)), (197, (63, false)), (10, (64, true)), (168, (43, false)), (174, (46, false)), (203, (90, false)), (231, (91, false)), (20, (92, true)), (178, (47, false)), (1, (45, true)), (86, (6, false)), (30, (8, true)), (82, (11, false)), (31, (10, true)), (93, (37, false)), (152, (36, false)), (8, (38, true)), (151, (44, false)), (6, (42, true)), (157, (104, false)), (17, (103, true)), (164, (51, false)), (28, (52, true))], 183)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(79, true), (55, true), (14, true), (78, true)], [(29, (80, true)), (181, (50, false)), (187, (56, false)), (25, (54, true)), (101, (12, false)), (0, (13, true)), (99, (49, false)), (23, (48, true)), (53, (0, false))], 242),
  ([(90, false), (73, true), (96, true), (37, true), (42, true)], [(203, (60, false)), (230, (78, false)), (236, (84, false)), (242, (0, true)), (44, (30, false)), (47, (33, false)), (50, (39, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (302, (52, true)), (135, (28, false)), (159, (40, false)), (19, (41, true)), (163, (74, false)), (21, (72, true)), (140, (27, false)), (33, (29, true)), (109, (17, false)), (139, (68, false)), (221, (99, false)), (295, (55, false)), (303, (101, true)), (106, (14, false)), (304, (79, true)), (225, (76, false)), (32, (77, true)), (202, (62, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (213, (67, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (69, (16, false)), (3, (15, true)), (72, (31, false)), (5, (32, true)), (110, (81, false)), (9, (83, true))], 145),
  ([(101, false), (29, true), (73, true), (5, true)], [(115, (17, false)), (223, (74, false)), (21, (72, true)), (140, (27, false)), (33, (28, true)), (108, (16, false)), (3, (15, true)), (68, (3, false)), (24, (4, true)), (72, (31, false)), (110, (81, false)), (242, (0, true)), (44, (30, false)), (5, (32, true)), (145, (83, false)), (9, (82, true)), (234, (94, false))], 243),
  ([(16, false), (90, true), (86, true), (80, true), (73, true), (29, true), (5, true)], [(69, (4, false)), (24, (3, true)), (77, (66, false)), (108, (28, false)), (33, (27, true)), (114, (100, false)), (134, (51, false)), (140, (72, false)), (21, (74, true)), (118, (20, false)), (163, (41, false)), (223, (101, false)), (11, (99, true)), (104, (12, false)), (128, (21, false)), (242, (0, true)), (35, (9, false)), (38, (18, false)), (22, (19, true)), (41, (24, false)), (50, (39, false)), (19, (40, true)), (53, (48, false)), (56, (57, false)), (65, (102, false)), (96, (13, false)), (0, (14, true)), (100, (50, false)), (23, (49, true)), (103, (56, false)), (159, (52, false)), (28, (53, true)), (166, (44, false)), (180, (79, false)), (29, (78, true)), (184, (104, false)), (17, (103, true)), (156, (37, false)), (185, (54, false)), (25, (55, true)), (120, (22, false)), (16, (23, true)), (124, (71, false)), (189, (85, false)), (15, (84, true)), (89, (6, false)), (215, (69, false)), (4, (70, true)), (132, (25, false)), (14, (26, true)), (85, (8, false)), (30, (7, true)), (81, (10, false)), (31, (11, true)), (87, (46, false)), (94, (38, false)), (8, (36, true)), (149, (42, false)), (6, (43, true)), (152, (45, false)), (1, (47, true)), (168, (64, false)), (171, (67, false)), (13, (68, true)), (175, (65, false)), (10, (63, true)), (178, (92, false)), (20, (91, true)), (197, (60, false)), (204, (61, false)), (34, (62, true)), (193, (59, false)), (18, (58, true)), (195, (97, false)), (206, (96, false)), (7, (98, true))], 214)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(79, true), (73, true), (15, true), (101, true), (21, true), (90, true), (86, true), (80, true)], [(29, (78, true)), (185, (54, false)), (242, (0, true)), (38, (18, false)), (253, (23, false)), (16, (22, true)), (120, (55, false)), (25, (56, true)), (103, (14, false)), (129, (100, false)), (11, (99, true)), (104, (12, false)), (0, (13, true)), (96, (19, false)), (22, (20, true)), (118, (74, false)), (21, (72, true))], 221),
  ([(73, true), (47, true)], [(242, (0, true)), (47, (33, false)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (240, (88, false)), (285, (60, false)), (293, (63, true)), (167, (42, false)), (173, (45, false)), (1, (46, true)), (153, (37, false)), (177, (91, false)), (206, (96, false)), (305, (90, false)), (20, (92, true)), (205, (62, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (201, (76, false)), (32, (77, true)), (213, (67, false)), (226, (80, false)), (229, (89, false)), (2, (87, true)), (209, (66, false)), (13, (68, true)), (139, (29, false)), (238, (86, false)), (306, (101, false)), (289, (13, false)), (307, (16, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (125, (21, false)), (308, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (0, (12, true)), (101, (54, false)), (104, (99, false)), (11, (100, true)), (129, (22, false)), (16, (23, true)), (121, (56, false)), (25, (55, true))], 186),
  ([(68, false), (37, true), (73, false)], [(139, (29, false)), (141, (28, false)), (33, (27, true)), (134, (51, false)), (162, (40, false)), (172, (44, false)), (242, (0, true)), (50, (39, false)), (19, (41, true)), (65, (102, false)), (160, (53, false)), (28, (52, true)), (165, (43, false)), (6, (42, true)), (149, (36, false)), (8, (38, true)), (157, (104, false)), (17, (103, true))], 183),
  ([(62, false), (100, true), (14, true), (91, true)], [(193, (59, false)), (199, (65, false)), (202, (77, false)), (205, (92, false)), (20, (90, true)), (176, (45, false)), (230, (78, false)), (236, (84, false)), (242, (0, true)), (44, (30, false)), (47, (33, false)), (53, (48, false)), (56, (57, false)), (18, (58, true)), (59, (75, false)), (32, (76, true)), (62, (93, false)), (65, (102, false)), (195, (97, false)), (225, (79, false)), (29, (80, true)), (181, (50, false)), (23, (49, true)), (99, (13, false)), (0, (12, true)), (101, (54, false)), (104, (99, false)), (11, (101, true)), (115, (17, false)), (130, (23, false)), (187, (56, false)), (25, (55, true)), (120, (22, false)), (16, (21, true)), (122, (69, false)), (125, (81, false)), (189, (85, false)), (15, (86, true)), (217, (71, false)), (4, (70, true)), (219, (94, false)), (27, (95, true)), (235, (83, false)), (9, (82, true)), (111, (16, false)), (3, (15, true)), (68, (3, false)), (107, (27, false)), (144, (31, false)), (5, (32, true)), (73, (5, false)), (24, (4, true)), (75, (34, false)), (26, (35, true)), (78, (67, false)), (148, (98, false)), (7, (96, true)), (206, (63, false)), (10, (64, true)), (168, (43, false)), (174, (46, false)), (1, (47, true)), (154, (38, false)), (212, (66, false)), (13, (68, true)), (139, (29, false)), (33, (28, true)), (135, (52, false)), (172, (44, false)), (6, (42, true)), (149, (36, false)), (8, (37, true)), (156, (103, false)), (17, (104, true)), (164, (51, false)), (28, (53, true))], 184)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(47, true)], [(242, (0, true)), (38, (18, false)), (44, (30, false)), (47, (33, false)), (56, (57, false)), (243, (94, true)), (234, (82, false)), (285, (60, false)), (293, (63, true)), (173, (45, false)), (1, (46, true)), (153, (37, false)), (177, (91, false)), (206, (96, false)), (309, (73, true)), (117, (19, false)), (22, (20, true)), (97, (14, false)), (141, (28, false)), (222, (100, false)), (310, (68, false)), (311, (62, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (213, (67, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (69, (16, false)), (72, (31, false)), (5, (32, true)), (137, (27, false)), (33, (29, true)), (109, (17, false)), (3, (15, true)), (110, (81, false)), (9, (83, true))], 145),
  ([(77, false), (79, true)], [(202, (62, false)), (226, (80, false)), (29, (78, true)), (185, (54, false)), (229, (89, false)), (230, (90, false)), (242, (0, true)), (47, (33, false)), (56, (57, false)), (243, (94, true)), (234, (82, false)), (240, (88, false)), (2, (87, true)), (209, (66, false)), (285, (60, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (204, (91, false)), (20, (92, true)), (178, (47, false)), (238, (86, false)), (253, (23, false)), (293, (63, true)), (167, (42, false)), (206, (96, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (213, (67, false)), (13, (68, true)), (139, (29, false)), (172, (44, false)), (6, (43, true)), (165, (52, false)), (290, (73, false)), (306, (101, false)), (289, (13, false)), (307, (16, false)), (271, (83, false)), (9, (81, true)), (125, (21, false)), (16, (22, true)), (120, (55, false)), (25, (56, true)), (103, (14, false)), (0, (12, true)), (104, (99, false)), (11, (100, true))], 129),
  ([(79, true), (100, true), (14, true)], [(242, (0, true)), (41, (24, false)), (59, (75, false)), (243, (94, true)), (219, (70, false)), (267, (54, false)), (285, (60, false)), (312, (47, true)), (88, (8, false)), (313, (77, false)), (32, (76, true)), (201, (61, false)), (34, (62, true)), (311, (91, true)), (237, (85, false)), (258, (69, false)), (4, (71, true)), (133, (26, false)), (14, (25, true)), (84, (7, false)), (30, (6, true)), (89, (84, false)), (15, (86, true))], 217),
  ([(73, false), (14, true)], [(141, (28, false)), (162, (40, false)), (222, (100, false)), (242, (0, true)), (50, (39, false)), (19, (41, true)), (56, (57, false)), (59, (75, false)), (160, (53, false)), (243, (94, true)), (240, (88, false)), (285, (60, false)), (312, (47, true)), (175, (65, false)), (314, (79, true)), (225, (76, false)), (32, (77, true)), (202, (62, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (198, (64, false)), (10, (63, true)), (167, (42, false)), (206, (96, false)), (7, (97, true)), (213, (67, false)), (229, (89, false)), (2, (87, true)), (209, (66, false)), (13, (68, true)), (139, (29, false)), (33, (27, true)), (134, (51, false)), (28, (52, true)), (165, (43, false)), (6, (44, true))], 172)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(77, false), (73, true)], [(202, (62, false)), (226, (80, false)), (229, (89, false)), (242, (0, true)), (38, (18, false)), (47, (33, false)), (53, (48, false)), (56, (57, false)), (243, (94, true)), (234, (82, false)), (240, (88, false)), (2, (87, true)), (209, (66, false)), (285, (60, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (198, (64, false)), (204, (91, false)), (309, (47, true)), (175, (65, false)), (10, (63, true)), (178, (92, false)), (20, (90, true)), (206, (96, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (213, (67, false)), (13, (68, true)), (139, (29, false)), (230, (78, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (186, (55, false)), (298, (28, false)), (33, (27, true)), (107, (15, false)), (140, (72, false)), (21, (74, true)), (118, (20, false)), (22, (19, true)), (96, (13, false)), (0, (12, true)), (101, (54, false)), (25, (56, true)), (104, (99, false)), (121, (23, false)), (223, (101, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (112, (83, false)), (9, (81, true)), (125, (21, false)), (16, (22, true))], 129),
  ([(52, false), (29, true), (73, true)], [(135, (28, false)), (33, (27, true)), (140, (72, false)), (21, (74, true)), (159, (40, false)), (163, (41, false)), (19, (39, true)), (50, (0, false))], 242),
  ([(68, false), (52, true), (97, true)], [(79, (5, false)), (139, (29, false)), (172, (44, false)), (214, (98, false)), (7, (96, true)), (206, (63, false)), (242, (0, true)), (65, (102, false)), (291, (47, true)), (154, (38, false)), (175, (65, false)), (10, (64, true)), (168, (43, false)), (6, (42, true)), (149, (36, false)), (8, (37, true)), (156, (103, false)), (17, (104, true)), (164, (51, false)), (28, (53, true))], 184),
  ([(51, false), (84, true), (73, true), (78, true), (29, true)], [(134, (27, false)), (33, (28, true)), (108, (16, false)), (135, (52, false)), (138, (67, false)), (164, (42, false)), (242, (0, true)), (53, (48, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (285, (60, false)), (302, (96, true)), (206, (63, false)), (212, (66, false)), (13, (68, true)), (79, (5, false)), (172, (44, false)), (6, (43, true)), (168, (64, false)), (10, (65, true)), (199, (62, false)), (34, (61, true)), (201, (76, false)), (32, (77, true)), (226, (80, false)), (29, (79, true)), (180, (49, false)), (23, (50, true)), (100, (14, false)), (186, (55, false)), (271, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (115, (101, false)), (125, (21, false)), (289, (13, false)), (0, (12, true)), (101, (54, false)), (25, (56, true)), (104, (99, false)), (11, (100, true)), (121, (23, false)), (16, (22, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(90, false), (14, true)], [(203, (60, false)), (230, (78, false)), (236, (84, false)), (242, (0, true)), (47, (33, false)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (312, (47, true)), (154, (38, false)), (175, (65, false)), (315, (73, false)), (316, (77, false)), (32, (76, true)), (201, (61, false)), (34, (62, true)), (193, (59, false)), (18, (58, true)), (195, (97, false)), (225, (79, false)), (29, (80, true)), (181, (50, false)), (23, (49, true)), (99, (13, false)), (0, (12, true)), (101, (54, false)), (104, (99, false)), (187, (56, false)), (25, (55, true)), (120, (22, false)), (189, (85, false)), (15, (86, true)), (217, (71, false)), (4, (69, true)), (122, (21, false)), (16, (23, true)), (127, (83, false)), (9, (81, true)), (110, (15, false)), (130, (101, false)), (11, (100, true)), (114, (16, false)), (3, (17, true)), (70, (5, false)), (109, (29, false)), (317, (52, false)), (318, (68, false)), (319, (51, false)), (28, (53, true)), (166, (44, false)), (184, (104, false)), (17, (103, true)), (156, (37, false)), (8, (36, true)), (149, (42, false)), (6, (43, true)), (168, (64, false)), (10, (63, true)), (171, (67, false)), (13, (66, true)), (77, (3, false)), (24, (4, true)), (75, (34, false)), (26, (35, true)), (148, (98, false)), (7, (96, true))], 206),
  ([(14, true)], [(242, (0, true)), (47, (33, false)), (50, (39, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (285, (60, false)), (312, (47, true)), (88, (8, false)), (178, (92, false)), (315, (73, false)), (316, (77, false)), (32, (76, true)), (201, (61, false)), (34, (62, true)), (193, (59, false)), (18, (58, true)), (195, (97, false)), (225, (79, false)), (267, (54, false)), (314, (100, true)), (114, (16, false)), (129, (22, false)), (320, (90, false)), (20, (91, true)), (237, (85, false)), (259, (71, false)), (4, (69, true)), (122, (21, false)), (16, (23, true)), (127, (83, false)), (9, (81, true)), (110, (15, false)), (3, (17, true)), (70, (5, false)), (109, (29, false)), (281, (63, true)), (167, (42, false)), (206, (96, false)), (7, (98, true)), (148, (35, false)), (26, (34, true)), (75, (4, false)), (24, (3, true)), (77, (66, false)), (214, (68, false)), (13, (67, true)), (138, (28, false)), (33, (27, true)), (134, (51, false)), (140, (72, false)), (21, (74, true)), (163, (41, false)), (19, (40, true)), (159, (52, false)), (28, (53, true)), (166, (44, false)), (6, (43, true))], 171),
  ([(21, false)], [(119, (54, false)), (122, (69, false)), (125, (81, false)), (128, (99, false)), (242, (0, true)), (41, (24, false)), (44, (30, false)), (47, (33, false)), (50, (39, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (219, (70, false)), (4, (71, true)), (133, (26, false)), (14, (25, true)), (84, (7, false)), (217, (86, false)), (234, (82, false)), (9, (83, true)), (112, (17, false)), (145, (32, false)), (5, (31, true)), (72, (4, false)), (285, (60, false)), (312, (47, true)), (88, (8, false)), (30, (6, true)), (89, (84, false)), (15, (85, true)), (175, (65, false)), (178, (92, false)), (189, (55, false)), (25, (56, true)), (187, (80, false)), (237, (91, false)), (20, (90, true)), (230, (78, false)), (29, (79, true)), (225, (76, false)), (32, (77, true)), (202, (62, false)), (34, (61, true)), (192, (58, false)), (18, (59, true)), (196, (98, false)), (198, (64, false)), (10, (63, true)), (167, (42, false)), (206, (96, false)), (7, (97, true)), (147, (34, false)), (26, (35, true)), (76, (5, false)), (24, (3, true)), (68, (15, false)), (3, (16, true)), (77, (66, false)), (108, (28, false)), (114, (100, false)), (11, (101, true)), (213, (67, false)), (13, (68, true)), (139, (29, false)), (33, (27, true)), (134, (51, false)), (140, (72, false)), (172, (44, false)), (6, (43, true)), (165, (52, false)), (28, (53, true)), (160, (41, false)), (19, (40, true)), (162, (73, false)), (21, (74, true))], 223),
  ([(42, false)], [(149, (36, false)), (164, (51, false)), (167, (63, false)), (242, (0, true)), (38, (18, false)), (50, (39, false)), (59, (75, false)), (65, (102, false)), (243, (94, true)), (219, (70, false)), (234, (82, false)), (285, (60, false)), (293, (47, true)), (154, (38, false)), (8, (37, true)), (156, (103, false)), (17, (104, true)), (175, (65, false)), (10, (64, true)), (184, (53, false)), (28, (52, true)), (135, (28, false)), (159, (40, false)), (19, (41, true)), (163, (74, false)), (198, (61, false)), (34, (62, true)), (202, (77, false)), (32, (76, true)), (225, (79, false)), (269, (90, true)), (230, (78, false)), (29, (80, true)), (187, (56, false)), (236, (84, false)), (320, (14, true)), (97, (20, false)), (22, (19, true)), (106, (101, false)), (117, (73, false)), (21, (72, true)), (140, (27, false)), (33, (29, true)), (109, (17, false)), (221, (99, false)), (11, (100, true)), (114, (16, false)), (3, (15, true)), (110, (81, false)), (9, (83, true)), (127, (23, false)), (129, (22, false)), (16, (21, true)), (119, (54, false)), (25, (55, true)), (122, (69, false)), (4, (71, true)), (189, (85, false)), (15, (86, true))], 217)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([], [(242, (0, true)), (38, (18, false)), (47, (33, false)), (53, (48, false)), (56, (57, false)), (59, (75, false)), (243, (94, true)), (234, (82, false)), (285, (60, false)), (321, (14, true)), (97, (20, false)), (22, (19, true)), (100, (50, false)), (23, (49, true)), (106, (101, false)), (117, (73, false)), (180, (79, false)), (313, (77, false)), (32, (76, true)), (201, (61, false)), (34, (62, true)), (193, (59, false)), (18, (58, true)), (195, (97, false)), (322, (21, false)), (265, (29, false)), (317, (52, false)), (318, (68, false)), (323, (42, false)), (294, (27, false)), (33, (28, true)), (108, (16, false)), (138, (67, false)), (13, (66, true)), (77, (3, false)), (212, (96, false)), (7, (98, true)), (148, (35, false)), (26, (34, true)), (75, (4, false)), (24, (5, true)), (70, (17, false)), (3, (15, true)), (110, (81, false)), (9, (83, true)), (113, (99, false)), (11, (100, true)), (127, (23, false)), (16, (22, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : check db20 steps20 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27769

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27769 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 8), (0, 10), (0, 11), (0, 13), (0, 16), (0, 19), (0, 25), (0, 31), (0, 34), (1, 5), (1, 10), (1, 11), (1, 22), (2, 3), (2, 8), (2, 15), (2, 28), (3, 12), (4, 6), (4, 16), (4, 18), (4, 33), (5, 9), (5, 27), (5, 33), (6, 24), (7, 18), (7, 23), (7, 27), (7, 33), (8, 23), (9, 17), (9, 22), (9, 24), (10, 27), (11, 32), (12, 14), (12, 15), (12, 34), (13, 17), (13, 24), (14, 17), (14, 21), (14, 22), (15, 21), (15, 30), (16, 26), (17, 34), (18, 26), (18, 28), (19, 20), (19, 32), (20, 21), (20, 25), (20, 30), (21, 32), (22, 29), (22, 32), (23, 28), (23, 31), (24, 33), (25, 26), (25, 29), (26, 30), (27, 31), (28, 30), (29, 31)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27769.not_colorable [4, 15, 29, 5, 23, 10, 14, 32, 12, 27, 21, 33, 0, 22, 8, 28, 7, 34, 19, 13, 30, 24, 6, 16, 1, 18, 11, 31, 17, 26, 2, 3, 25, 9, 20] _ (0, 31) (by decide) PEqualNP.Outside.L_lib_27769.db0 (PEqualNP.Outside.L_lib_27769.steps0 ++ (PEqualNP.Outside.L_lib_27769.steps1 ++ (PEqualNP.Outside.L_lib_27769.steps2 ++ (PEqualNP.Outside.L_lib_27769.steps3 ++ (PEqualNP.Outside.L_lib_27769.steps4 ++ (PEqualNP.Outside.L_lib_27769.steps5 ++ (PEqualNP.Outside.L_lib_27769.steps6 ++ (PEqualNP.Outside.L_lib_27769.steps7 ++ (PEqualNP.Outside.L_lib_27769.steps8 ++ (PEqualNP.Outside.L_lib_27769.steps9 ++ (PEqualNP.Outside.L_lib_27769.steps10 ++ (PEqualNP.Outside.L_lib_27769.steps11 ++ (PEqualNP.Outside.L_lib_27769.steps12 ++ (PEqualNP.Outside.L_lib_27769.steps13 ++ (PEqualNP.Outside.L_lib_27769.steps14 ++ (PEqualNP.Outside.L_lib_27769.steps15 ++ (PEqualNP.Outside.L_lib_27769.steps16 ++ (PEqualNP.Outside.L_lib_27769.steps17 ++ (PEqualNP.Outside.L_lib_27769.steps18 ++ (PEqualNP.Outside.L_lib_27769.steps19 ++ PEqualNP.Outside.L_lib_27769.steps20)))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass0 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass1 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass2 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass3 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass4 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass5 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass6 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass7 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass8 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass9 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass10 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass11 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass12 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass13 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass14 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass15 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass16 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass17 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass18 ?_
  refine PEqualNP.Outside.L_lib_27769.append_checked _ _ _ PEqualNP.Outside.L_lib_27769.pass19 ?_
  exact PEqualNP.Outside.L_lib_27769.pass20
