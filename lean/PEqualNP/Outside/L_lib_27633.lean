import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27633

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
  [(63, true), (64, true), (65, true)],
  [(42, true), (43, true), (44, true)],
  [(84, true), (85, true), (86, true)],
  [(33, true), (34, true), (35, true)],
  [(99, true), (100, true), (101, true)],
  [(30, true), (31, true), (32, true)],
  [(0, true), (1, true), (2, true)],
  [(120, true), (121, true), (122, true)],
  [(150, true), (151, true), (152, true)],
  [(48, true), (49, true), (50, true)],
  [(138, true), (139, true), (140, true)],
  [(51, true), (52, true), (53, true)],
  [(24, true), (25, true), (26, true)],
  [(117, true), (118, true), (119, true)],
  [(135, true), (136, true), (137, true)],
  [(153, true), (154, true), (155, true)],
  [(105, true), (106, true), (107, true)],
  [(57, true), (58, true), (59, true)],
  [(147, true), (148, true), (149, true)],
  [(132, true), (133, true), (134, true)],
  [(36, true), (37, true), (38, true)],
  [(66, true), (67, true), (68, true)],
  [(72, true), (73, true), (74, true)],
  [(3, true), (4, true), (5, true)],
  [(87, true), (88, true), (89, true)],
  [(90, true), (91, true), (92, true)],
  [(156, true), (157, true), (158, true)],
  [(21, true), (22, true), (23, true)],
  [(93, true), (94, true), (95, true)],
  [(54, true), (55, true), (56, true)],
  [(108, true), (109, true), (110, true)],
  [(126, true), (127, true), (128, true)],
  [(129, true), (130, true), (131, true)],
  [(114, true), (115, true), (116, true)],
  [(45, true), (46, true), (47, true)],
  [(141, true), (142, true), (143, true)],
  [(78, true), (79, true), (80, true)],
  [(81, true), (82, true), (83, true)],
  [(15, true), (16, true), (17, true)],
  [(6, true), (7, true), (8, true)],
  [(39, true), (40, true), (41, true)],
  [(96, true), (97, true), (98, true)],
  [(144, true), (145, true), (146, true)],
  [(111, true), (112, true), (113, true)],
  [(69, true), (70, true), (71, true)],
  [(18, true), (19, true), (20, true)],
  [(102, true), (103, true), (104, true)],
  [(12, true), (13, true), (14, true)],
  [(9, true), (10, true), (11, true)],
  [(123, true), (124, true), (125, true)],
  [(75, true), (76, true), (77, true)],
  [(27, true), (28, true), (29, true)],
  [(60, true), (61, true), (62, true)],
  [(0, false), (9, false)],
  [(1, false), (10, false)],
  [(2, false), (11, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (54, false)],
  [(1, false), (55, false)],
  [(2, false), (56, false)],
  [(0, false), (102, false)],
  [(1, false), (103, false)],
  [(2, false), (104, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (51, false)],
  [(4, false), (52, false)],
  [(5, false), (53, false)],
  [(3, false), (99, false)],
  [(4, false), (100, false)],
  [(5, false), (101, false)],
  [(3, false), (156, false)],
  [(4, false), (157, false)],
  [(5, false), (158, false)],
  [(6, false), (9, false)],
  [(7, false), (10, false)],
  [(8, false), (11, false)],
  [(6, false), (27, false)],
  [(7, false), (28, false)],
  [(8, false), (29, false)],
  [(6, false), (147, false)],
  [(7, false), (148, false)],
  [(8, false), (149, false)],
  [(9, false), (21, false)],
  [(10, false), (22, false)],
  [(11, false), (23, false)],
  [(9, false), (42, false)],
  [(10, false), (43, false)],
  [(11, false), (44, false)],
  [(9, false), (81, false)],
  [(10, false), (82, false)],
  [(11, false), (83, false)],
  [(12, false), (18, false)],
  [(13, false), (19, false)],
  [(14, false), (20, false)],
  [(12, false), (36, false)],
  [(13, false), (37, false)],
  [(14, false), (38, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (87, false)],
  [(13, false), (88, false)],
  [(14, false), (89, false)],
  [(12, false), (99, false)],
  [(13, false), (100, false)],
  [(14, false), (101, false)],
  [(12, false), (108, false)],
  [(13, false), (109, false)],
  [(14, false), (110, false)],
  [(12, false), (135, false)],
  [(13, false), (136, false)],
  [(14, false), (137, false)],
  [(15, false), (75, false)],
  [(16, false), (76, false)],
  [(17, false), (77, false)],
  [(15, false), (117, false)],
  [(16, false), (118, false)],
  [(17, false), (119, false)],
  [(15, false), (129, false)],
  [(16, false), (130, false)],
  [(17, false), (131, false)],
  [(15, false), (141, false)],
  [(16, false), (142, false)],
  [(17, false), (143, false)],
  [(18, false), (129, false)],
  [(19, false), (130, false)],
  [(20, false), (131, false)],
  [(21, false), (30, false)],
  [(22, false), (31, false)],
  [(23, false), (32, false)],
  [(21, false), (96, false)],
  [(22, false), (97, false)],
  [(23, false), (98, false)],
  [(21, false), (123, false)],
  [(22, false), (124, false)],
  [(23, false), (125, false)],
  [(24, false), (126, false)],
  [(25, false), (127, false)],
  [(26, false), (128, false)],
  [(24, false), (147, false)],
  [(25, false), (148, false)],
  [(26, false), (149, false)],
  [(27, false), (48, false)],
  [(28, false), (49, false)],
  [(29, false), (50, false)],
  [(27, false), (126, false)],
  [(28, false), (127, false)],
  [(29, false), (128, false)],
  [(30, false), (105, false)],
  [(31, false), (106, false)],
  [(32, false), (107, false)],
  [(30, false), (111, false)],
  [(31, false), (112, false)],
  [(32, false), (113, false)],
  [(30, false), (132, false)],
  [(31, false), (133, false)],
  [(32, false), (134, false)],
  [(33, false), (75, false)],
  [(34, false), (76, false)],
  [(35, false), (77, false)],
  [(33, false), (117, false)],
  [(34, false), (118, false)],
  [(35, false), (119, false)],
  [(33, false), (120, false)],
  [(34, false), (121, false)],
  [(35, false), (122, false)],
  [(33, false), (150, false)],
  [(34, false), (151, false)],
  [(35, false), (152, false)],
  [(36, false), (105, false)],
  [(37, false), (106, false)],
  [(38, false), (107, false)],
  [(36, false), (132, false)],
  [(37, false), (133, false)],
  [(38, false), (134, false)],
  [(39, false), (114, false)],
  [(40, false), (115, false)],
  [(41, false), (116, false)],
  [(39, false), (141, false)],
  [(40, false), (142, false)],
  [(41, false), (143, false)],
  [(42, false), (63, false)],
  [(43, false), (64, false)],
  [(44, false), (65, false)],
  [(42, false), (120, false)],
  [(43, false), (121, false)],
  [(44, false), (122, false)],
  [(42, false), (123, false)],
  [(43, false), (124, false)],
  [(44, false), (125, false)],
  [(42, false), (141, false)],
  [(43, false), (142, false)],
  [(44, false), (143, false)],
  [(42, false), (150, false)],
  [(43, false), (151, false)],
  [(44, false), (152, false)],
  [(45, false), (60, false)],
  [(46, false), (61, false)],
  [(47, false), (62, false)],
  [(45, false), (66, false)],
  [(46, false), (67, false)],
  [(47, false), (68, false)],
  [(45, false), (78, false)],
  [(46, false), (79, false)],
  [(47, false), (80, false)],
  [(45, false), (90, false)],
  [(46, false), (91, false)],
  [(47, false), (92, false)],
  [(48, false), (57, false)],
  [(49, false), (58, false)],
  [(50, false), (59, false)],
  [(48, false), (126, false)],
  [(49, false), (127, false)],
  [(50, false), (128, false)],
  [(51, false), (84, false)],
  [(52, false), (85, false)],
  [(53, false), (86, false)],
  [(51, false), (117, false)],
  [(52, false), (118, false)],
  [(53, false), (119, false)],
  [(51, false), (129, false)],
  [(52, false), (130, false)],
  [(53, false), (131, false)],
  [(54, false), (57, false)],
  [(55, false), (58, false)],
  [(56, false), (59, false)],
  [(54, false), (147, false)],
  [(55, false), (148, false)],
  [(56, false), (149, false)],
  [(57, false), (111, false)],
  [(58, false), (112, false)],
  [(59, false), (113, false)],
  [(57, false), (126, false)],
  [(58, false), (127, false)],
  [(59, false), (128, false)],
  [(57, false), (147, false)],
  [(58, false), (148, false)],
  [(59, false), (149, false)],
  [(60, false), (63, false)],
  [(61, false), (64, false)],
  [(62, false), (65, false)],
  [(60, false), (75, false)],
  [(61, false), (76, false)],
  [(62, false), (77, false)],
  [(60, false), (120, false)],
  [(61, false), (121, false)],
  [(62, false), (122, false)],
  [(63, false), (66, false)],
  [(64, false), (67, false)],
  [(65, false), (68, false)],
  [(63, false), (72, false)],
  [(64, false), (73, false)],
  [(65, false), (74, false)],
  [(63, false), (93, false)],
  [(64, false), (94, false)],
  [(65, false), (95, false)],
  [(66, false), (81, false)],
  [(67, false), (82, false)],
  [(68, false), (83, false)],
  [(66, false), (111, false)],
  [(67, false), (112, false)],
  [(68, false), (113, false)],
  [(69, false), (72, false)],
  [(70, false), (73, false)],
  [(71, false), (74, false)],
  [(69, false), (84, false)],
  [(70, false), (85, false)],
  [(71, false), (86, false)],
  [(69, false), (102, false)],
  [(70, false), (103, false)],
  [(71, false), (104, false)],
  [(69, false), (117, false)],
  [(70, false), (118, false)],
  [(71, false), (119, false)],
  [(69, false), (150, false)],
  [(70, false), (151, false)],
  [(71, false), (152, false)],
  [(72, false), (81, false)],
  [(73, false), (82, false)],
  [(74, false), (83, false)],
  [(72, false), (144, false)],
  [(73, false), (145, false)],
  [(74, false), (146, false)],
  [(75, false), (78, false)],
  [(76, false), (79, false)],
  [(77, false), (80, false)],
  [(78, false), (114, false)],
  [(79, false), (115, false)],
  [(80, false), (116, false)],
  [(78, false), (141, false)],
  [(79, false), (142, false)],
  [(80, false), (143, false)],
  [(81, false), (150, false)],
  [(82, false), (151, false)],
  [(83, false), (152, false)],
  [(84, false), (144, false)],
  [(85, false), (145, false)],
  [(86, false), (146, false)],
  [(84, false), (156, false)],
  [(85, false), (157, false)],
  [(86, false), (158, false)],
  [(87, false), (105, false)],
  [(88, false), (106, false)],
  [(89, false), (107, false)],
  [(87, false), (153, false)],
  [(88, false), (154, false)],
  [(89, false), (155, false)],
  [(90, false), (111, false)],
  [(91, false), (112, false)],
  [(92, false), (113, false)],
  [(90, false), (114, false)],
  [(91, false), (115, false)],
  [(92, false), (116, false)],
  [(90, false), (132, false)],
  [(91, false), (133, false)],
  [(92, false), (134, false)],
  [(93, false), (120, false)],
  [(94, false), (121, false)],
  [(95, false), (122, false)],
  [(93, false), (123, false)],
  [(94, false), (124, false)],
  [(95, false), (125, false)],
  [(93, false), (144, false)],
  [(94, false), (145, false)],
  [(95, false), (146, false)],
  [(96, false), (105, false)],
  [(97, false), (106, false)],
  [(98, false), (107, false)],
  [(96, false), (138, false)],
  [(97, false), (139, false)],
  [(98, false), (140, false)],
  [(96, false), (153, false)],
  [(97, false), (154, false)],
  [(98, false), (155, false)],
  [(99, false), (153, false)],
  [(100, false), (154, false)],
  [(101, false), (155, false)],
  [(102, false), (114, false)],
  [(103, false), (115, false)],
  [(104, false), (116, false)],
  [(108, false), (114, false)],
  [(109, false), (115, false)],
  [(110, false), (116, false)],
  [(108, false), (132, false)],
  [(109, false), (133, false)],
  [(110, false), (134, false)],
  [(123, false), (138, false)],
  [(124, false), (139, false)],
  [(125, false), (140, false)],
  [(126, false), (147, false)],
  [(127, false), (148, false)],
  [(128, false), (149, false)],
  [(129, false), (135, false)],
  [(130, false), (136, false)],
  [(131, false), (137, false)],
  [(135, false), (141, false)],
  [(136, false), (142, false)],
  [(137, false), (143, false)],
  [(138, false), (144, false)],
  [(139, false), (145, false)],
  [(140, false), (146, false)],
  [(138, false), (156, false)],
  [(139, false), (157, false)],
  [(140, false), (158, false)],
  [(153, false), (156, false)],
  [(154, false), (157, false)],
  [(155, false), (158, false)],
  [(42, true)],
  [(142, true)]
]

private def steps0 : List Step := [
  ([(68, false), (74, true), (82, true)], [(253, (65, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (63, true)), (185, (42, false))], 371),
  ([(58, false), (126, true), (48, true)], [(213, (49, false)), (9, (50, true)), (217, (128, false)), (31, (127, true))], 237),
  ([(128, false), (6, true), (126, true), (58, true)], [(142, (26, false)), (238, (59, false)), (17, (57, true)), (227, (54, false)), (239, (147, false)), (355, (149, false)), (18, (148, true)), (84, (7, false)), (39, (8, true)), (79, (11, false)), (144, (25, false)), (12, (24, true)), (56, (0, false)), (231, (55, false)), (29, (56, true)), (61, (2, false)), (6, (1, true)), (54, (10, false)), (48, (9, true)), (89, (42, false))], 371),
  ([(27, false)], [(80, (6, false)), (146, (48, false)), (149, (126, false)), (371, (42, true)), (89, (9, false)), (374, (58, false)), (375, (128, false)), (31, (127, true)), (141, (25, false)), (216, (49, false)), (9, (50, true)), (214, (59, false)), (17, (57, true)), (227, (54, false)), (239, (147, false)), (354, (148, false)), (18, (149, true)), (85, (8, false)), (39, (7, true)), (78, (10, false)), (48, (11, true)), (55, (2, false)), (145, (26, false)), (12, (24, true)), (56, (0, false)), (6, (1, true)), (60, (55, false)), (29, (56, true))], 232)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(131, false), (4, true), (99, true), (14, true)], [(130, (20, false)), (358, (137, false)), (372, (142, true)), (360, (136, false)), (14, (135, true)), (113, (12, false)), (47, (13, true)), (96, (19, false)), (45, (18, true)), (65, (3, false)), (23, (5, true)), (73, (101, false)), (4, (100, true))], 108),
  ([(119, true), (70, false), (75, true)], [(276, (118, false)), (13, (117, true)), (119, (15, false)), (164, (33, false)), (279, (151, false)), (371, (42, true)), (197, (150, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (77, true)), (118, (17, false)), (38, (16, true)), (126, (142, false))], 372),
  ([(84, false), (14, true), (155, true), (71, true), (75, true)], [(218, (51, false)), (269, (69, false)), (44, (70, true)), (302, (156, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (225, (130, false)), (32, (131, true)), (130, (20, false)), (358, (137, false)), (14, (135, true)), (113, (12, false)), (47, (13, true)), (96, (19, false)), (45, (18, true)), (65, (3, false)), (23, (5, true)), (73, (101, false)), (76, (158, false)), (26, (157, true)), (108, (100, false)), (4, (99, true)), (338, (153, false)), (15, (154, true))], 369),
  ([(86, false), (157, true), (140, true), (73, true)], [(301, (146, false)), (304, (158, false)), (26, (156, true)), (365, (138, false)), (10, (139, true)), (351, (124, false)), (363, (145, false)), (42, (144, true)), (284, (72, false)), (22, (74, true)), (256, (65, false)), (326, (93, false)), (371, (42, true)), (185, (63, false)), (0, (64, true)), (191, (123, false)), (49, (125, true)), (258, (94, false)), (28, (95, true))], 325)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(85, false), (140, true), (73, true), (71, true)], [(270, (70, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (256, (65, false)), (286, (146, false)), (300, (145, false)), (42, (144, true)), (326, (93, false)), (362, (138, false)), (10, (139, true)), (351, (124, false)), (371, (42, true)), (185, (63, false)), (0, (64, true)), (191, (123, false)), (49, (125, true)), (258, (94, false)), (28, (95, true))], 325),
  ([(130, false), (14, true), (99, true), (4, true), (53, true)], [(129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108),
  ([(69, false), (88, true), (155, true), (140, true), (73, true), (85, true)], [(269, (84, false)), (2, (86, true)), (220, (53, false)), (275, (117, false)), (372, (142, true)), (126, (16, false)), (380, (157, true)), (75, (4, false)), (369, (154, false)), (15, (153, true)), (308, (87, false)), (24, (89, true)), (106, (14, false)), (338, (99, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (121, (119, false)), (13, (118, true)), (222, (52, false)), (11, (51, true))], 224),
  ([(130, false), (99, true), (155, true), (88, true), (53, true), (140, true), (73, true), (85, true)], [(129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (218, (84, false)), (2, (86, true)), (380, (157, true)), (75, (4, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (108, (13, false)), (47, (14, true)), (106, (89, false)), (24, (87, true)), (308, (153, false)), (15, (154, true))], 339)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(14, false), (99, true), (155, true), (88, true)], [(106, (89, false)), (24, (87, true)), (109, (101, false)), (4, (100, true)), (308, (153, false)), (15, (154, true))], 339),
  ([(99, true), (140, true), (73, true), (155, true), (71, true), (75, true), (88, true)], [(371, (42, true)), (185, (63, false)), (191, (123, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (381, (85, false)), (383, (69, false)), (44, (70, true)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (384, (130, false)), (32, (131, true)), (130, (20, false)), (358, (137, false)), (14, (135, true)), (113, (12, false)), (385, (14, false)), (47, (13, true)), (96, (19, false)), (45, (18, true)), (65, (3, false)), (108, (100, false)), (4, (101, true)), (73, (5, false)), (23, (4, true)), (69, (52, false)), (11, (51, true)), (75, (157, false)), (218, (84, false)), (2, (86, true)), (301, (146, false)), (304, (158, false)), (26, (156, true)), (365, (138, false)), (10, (139, true)), (351, (124, false)), (49, (125, true)), (325, (95, false)), (363, (145, false)), (42, (144, true)), (284, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (258, (94, false)), (28, (93, true))], 326),
  ([(133, false), (96, true), (83, true), (68, true), (75, true), (113, true), (105, true), (92, true), (30, true)], [(159, (31, false)), (5, (32, true)), (154, (107, false)), (16, (106, true)), (306, (88, false)), (318, (91, false)), (25, (90, true)), (311, (111, false)), (43, (112, true)), (264, (67, false)), (21, (66, true)), (260, (81, false)), (37, (82, true)), (282, (73, false)), (297, (151, false)), (330, (97, false)), (41, (98, true)), (334, (140, false)), (337, (155, false)), (371, (42, true)), (197, (150, false)), (8, (152, true)), (280, (71, false)), (381, (85, false)), (383, (69, false)), (44, (70, true)), (378, (119, true)), (223, (53, false)), (386, (99, true)), (71, (3, false)), (338, (153, false)), (15, (154, true)), (369, (157, false)), (380, (86, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (69, (4, false)), (23, (5, true)), (76, (158, false)), (26, (156, true))], 302),
  ([(129, false), (20, true), (12, true)], [(128, (18, false)), (45, (19, true)), (96, (13, false)), (47, (14, true)), (115, (137, false)), (356, (135, false)), (14, (136, true)), (360, (142, false))], 372)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(144, false), (139, true), (95, true)], [(326, (93, false)), (28, (94, true)), (324, (124, false)), (362, (138, false)), (10, (140, true)), (352, (125, false)), (49, (123, true)), (191, (42, false))], 371),
  ([(106, false), (12, true), (114, true), (92, true), (133, true), (30, true)], [(153, (31, false)), (5, (32, true)), (160, (134, false)), (19, (132, true)), (174, (37, false)), (176, (36, false)), (20, (38, true)), (100, (14, false)), (47, (13, true)), (111, (109, false)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(99, false), (30, true), (113, true), (102, true), (114, true), (105, true), (96, true), (92, true), (83, true), (68, true), (133, true)], [(71, (3, false)), (107, (12, false)), (338, (153, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (390, (106, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (285, (145, false)), (331, (98, false)), (41, (97, true)), (333, (139, false)), (336, (154, false)), (15, (155, true)), (370, (158, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (157, true)), (75, (4, false)), (23, (5, true)), (67, (20, false)), (70, (53, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (13, (117, true)), (119, (15, false)), (38, (17, true)), (124, (131, false)), (32, (129, true)), (128, (18, false)), (45, (19, true)), (96, (13, false)), (47, (14, true)), (115, (137, false)), (14, (135, true))], 356),
  ([(52, false), (119, true), (129, true)], [(222, (118, false)), (13, (117, true)), (119, (15, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (16, true)), (126, (142, false))], 372)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(13, false), (154, true), (99, true), (89, true)], [(105, (88, false)), (24, (87, true)), (108, (100, false)), (4, (101, true)), (308, (153, false)), (15, (155, true))], 340),
  ([(53, false), (20, true), (129, true), (4, true)], [(70, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(84, false), (129, true), (70, true), (53, true)], [(218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (269, (69, false)), (44, (71, true)), (268, (74, false)), (277, (119, false)), (13, (117, true)), (119, (15, false)), (38, (16, true)), (117, (76, false)), (126, (142, false)), (164, (33, false)), (280, (152, false)), (371, (42, true)), (185, (63, false)), (188, (120, false)), (194, (141, false)), (35, (143, true)), (197, (150, false)), (8, (151, true)), (171, (34, false)), (3, (35, true)), (163, (77, false)), (50, (75, true)), (169, (122, false)), (7, (121, true)), (245, (60, false)), (249, (61, false)), (52, (62, true)), (202, (47, false)), (244, (65, false)), (0, (64, true)), (252, (67, false)), (255, (73, false)), (22, (72, true)), (281, (81, false)), (287, (78, false)), (295, (80, false)), (36, (79, true)), (207, (46, false)), (34, (45, true)), (203, (66, false)), (21, (68, true)), (262, (83, false)), (37, (82, true))], 297),
  ([(107, false), (30, true), (68, true), (113, true), (83, true), (105, true), (99, true), (114, true), (92, true), (96, true)], [(154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (307, (89, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (331, (98, false)), (41, (97, true)), (333, (139, false)), (336, (154, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (256, (74, false)), (22, (73, true)), (259, (95, false)), (267, (70, false)), (285, (145, false)), (372, (142, true)), (183, (40, false)), (40, (39, true)), (101, (12, false)), (360, (136, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (393, (13, false)), (47, (14, true)), (97, (20, false)), (109, (101, false)), (4, (100, true)), (72, (4, false)), (115, (137, false)), (14, (135, true)), (356, (129, false)), (394, (53, false)), (395, (84, false)), (2, (85, true)), (219, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (76, (158, false)), (26, (157, true))], 303)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(21, false), (105, true), (114, true), (92, true), (68, true), (113, true), (83, true), (102, true), (75, true)], [(131, (30, false)), (134, (96, false)), (372, (142, true)), (183, (40, false)), (387, (133, false)), (391, (99, false)), (396, (107, false)), (16, (106, true)), (153, (31, false)), (5, (32, true)), (160, (134, false)), (19, (132, true)), (174, (37, false)), (176, (36, false)), (20, (38, true)), (100, (14, false)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (47, (13, true)), (111, (109, false)), (346, (110, false)), (30, (108, true))], 347),
  ([(111, false), (12, true), (92, true), (114, true), (105, true), (31, true)], [(155, (30, false)), (5, (32, true)), (154, (107, false)), (16, (106, true)), (160, (134, false)), (174, (37, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (318, (133, false)), (19, (132, true)), (176, (36, false)), (20, (38, true)), (100, (14, false)), (47, (13, true)), (111, (109, false)), (346, (110, false)), (30, (108, true))], 347),
  ([(155, false), (85, true), (140, true), (73, true), (97, true)], [(337, (98, false)), (41, (96, true)), (332, (138, false)), (10, (139, true)), (351, (124, false)), (363, (145, false)), (366, (157, false)), (370, (158, false)), (26, (156, true)), (302, (84, false)), (2, (86, true)), (301, (146, false)), (42, (144, true)), (284, (72, false)), (22, (74, true)), (256, (65, false)), (326, (93, false)), (371, (42, true)), (185, (63, false)), (0, (64, true)), (191, (123, false)), (49, (125, true)), (258, (94, false)), (28, (95, true))], 325),
  ([(99, false), (156, true), (155, true), (4, true)], [(71, (3, false)), (23, (5, true)), (76, (158, false)), (26, (157, true)), (338, (153, false)), (15, (154, true))], 369)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(88, false), (155, true), (97, true), (105, true)], [(306, (106, false)), (16, (107, true)), (309, (154, false)), (15, (153, true)), (331, (98, false)), (41, (96, true))], 335),
  ([(111, false), (105, true), (92, true), (114, true), (31, true)], [(155, (30, false)), (5, (32, true)), (154, (107, false)), (16, (106, true)), (160, (134, false)), (174, (37, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (318, (133, false)), (19, (132, true)), (176, (36, false)), (20, (38, true)), (100, (14, false)), (346, (110, false)), (347, (108, false)), (30, (109, true)), (111, (13, false)), (47, (12, true)), (101, (39, false)), (40, (40, true)), (183, (142, false))], 372),
  ([(105, true), (75, true), (83, true), (68, true), (113, true), (92, true), (114, true), (23, true), (102, true)], [(371, (42, true)), (191, (123, false)), (197, (150, false)), (397, (21, false)), (27, (22, true)), (132, (31, false)), (135, (97, false)), (138, (124, false)), (49, (125, true)), (352, (140, false)), (402, (111, false)), (43, (112, true)), (264, (67, false)), (21, (66, true)), (260, (81, false)), (37, (82, true)), (282, (73, false)), (297, (151, false)), (8, (152, true)), (280, (71, false)), (381, (85, false)), (399, (155, false)), (401, (88, false)), (383, (69, false)), (44, (70, true)), (378, (119, true)), (223, (53, false)), (386, (99, true)), (71, (3, false)), (338, (153, false)), (15, (154, true)), (369, (157, false)), (380, (86, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (69, (4, false)), (23, (5, true)), (76, (158, false)), (26, (156, true))], 302),
  ([(13, false), (133, true), (110, true), (36, true)], [(99, (37, false)), (20, (38, true)), (111, (109, false)), (30, (108, true)), (178, (134, false)), (19, (132, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(53, false), (85, true), (36, true), (92, true), (113, true), (68, true), (83, true), (114, true), (102, true), (75, true), (87, true)], [(70, (5, false)), (220, (86, false)), (2, (84, true)), (223, (119, false)), (226, (131, false)), (269, (69, false)), (302, (156, false)), (371, (42, true)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (360, (136, false)), (378, (70, false)), (44, (71, true)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (318, (133, false)), (346, (110, false)), (404, (13, false)), (47, (14, true)), (97, (20, false)), (106, (89, false)), (24, (88, true)), (109, (101, false)), (115, (137, false)), (14, (135, true)), (309, (154, false)), (356, (129, false)), (32, (130, true)), (129, (19, false)), (45, (18, true)), (65, (3, false)), (23, (4, true)), (72, (100, false)), (4, (99, true)), (75, (157, false)), (26, (158, true)), (338, (153, false)), (15, (155, true))], 370),
  ([(65, false), (72, true), (139, true), (146, true)], [(256, (74, false)), (22, (73, true)), (259, (95, false)), (285, (145, false)), (42, (144, true)), (326, (93, false)), (28, (94, true)), (324, (124, false)), (362, (138, false)), (10, (140, true)), (352, (125, false)), (49, (123, true)), (191, (42, false))], 371),
  ([(112, false), (133, true), (92, true), (30, true)], [(156, (31, false)), (5, (32, true)), (160, (134, false)), (19, (132, true)), (312, (91, false)), (25, (90, true))], 317),
  ([(155, false), (146, true), (83, true), (68, true), (113, true), (92, true), (30, true), (36, true), (100, true), (96, true), (87, true)], [(310, (89, false)), (24, (88, true)), (105, (13, false)), (337, (98, false)), (41, (97, true)), (333, (139, false)), (340, (101, false)), (4, (99, true)), (107, (12, false)), (47, (14, true)), (100, (38, false)), (20, (37, true)), (177, (133, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (285, (145, false)), (42, (144, true)), (326, (93, false)), (28, (94, true)), (324, (124, false)), (49, (125, true)), (352, (140, false)), (10, (138, true))], 362)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(4, false), (85, true), (114, true), (92, true), (113, true), (68, true), (83, true), (96, true), (87, true), (30, true), (36, true), (53, true)], [(69, (52, false)), (11, (51, true)), (72, (100, false)), (75, (157, false)), (218, (84, false)), (2, (86, true)), (301, (146, false)), (304, (158, false)), (26, (156, true)), (365, (138, false)), (368, (153, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (372, (142, true)), (183, (40, false)), (408, (155, false)), (15, (154, true)), (309, (88, false)), (24, (89, true)), (106, (14, false)), (336, (97, false)), (41, (98, true)), (334, (140, false)), (10, (139, true)), (351, (124, false)), (49, (125, true)), (325, (95, false)), (363, (145, false)), (42, (144, true)), (284, (72, false)), (326, (93, false)), (28, (94, true)), (258, (64, false)), (0, (65, true)), (256, (74, false)), (22, (73, true)), (282, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (47, (13, true)), (99, (37, false)), (20, (38, true)), (111, (109, false)), (178, (134, false)), (318, (133, false)), (19, (132, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(111, false), (13, true), (85, true), (53, true), (87, true), (96, true), (114, true), (83, true), (92, true), (68, true)], [(263, (66, false)), (21, (67, true)), (252, (64, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (191, (123, false)), (256, (74, false)), (22, (73, true)), (259, (95, false)), (267, (70, false)), (285, (145, false)), (372, (142, true)), (183, (40, false)), (40, (39, true)), (101, (12, false)), (47, (14, true)), (106, (89, false)), (24, (88, true)), (115, (137, false)), (309, (154, false)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (395, (84, false)), (2, (86, true)), (301, (146, false)), (42, (144, true)), (304, (158, false)), (326, (93, false)), (28, (94, true)), (324, (124, false)), (49, (125, true)), (352, (140, false)), (362, (138, false)), (10, (139, true)), (333, (97, false)), (41, (98, true)), (337, (155, false)), (15, (153, true)), (366, (157, false)), (26, (156, true))], 368),
  ([(13, true), (53, true), (75, true), (83, true), (36, true), (68, true), (92, true), (30, true), (113, true), (85, true), (87, true), (96, true), (114, true)], [(371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (409, (4, false)), (410, (111, false)), (43, (112, true)), (156, (31, false)), (5, (32, true)), (160, (134, false)), (264, (67, false)), (21, (66, true)), (260, (81, false)), (37, (82, true)), (297, (151, false)), (8, (152, true)), (172, (35, false)), (312, (91, false)), (25, (90, true)), (317, (132, false)), (19, (133, true)), (177, (37, false)), (20, (38, true)), (100, (14, false)), (47, (12, true)), (107, (99, false)), (113, (135, false)), (14, (137, true)), (358, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (50, (76, true)), (121, (119, false)), (162, (34, false)), (3, (33, true)), (164, (117, false)), (13, (118, true)), (222, (52, false)), (11, (51, true))], 224),
  ([(129, false), (71, true), (75, true), (53, true)], [(122, (15, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (38, (17, true)), (118, (77, false)), (50, (76, true)), (121, (119, false)), (13, (117, true)), (162, (34, false)), (164, (33, false)), (3, (35, true)), (172, (152, false)), (8, (151, true)), (275, (69, false)), (44, (70, true))], 279)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(99, true), (129, true), (53, true), (14, true), (4, true)], [(377, (131, false)), (32, (130, true)), (129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108),
  ([(82, false), (155, true), (96, true), (53, true), (14, true), (4, true), (75, true), (85, true)], [(282, (73, false)), (297, (151, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (197, (150, false)), (8, (152, true)), (280, (71, false)), (379, (84, false)), (2, (86, true)), (301, (146, false)), (304, (158, false)), (412, (129, false)), (413, (99, true)), (338, (153, false)), (15, (154, true)), (336, (97, false)), (41, (98, true)), (334, (140, false)), (369, (157, false)), (26, (156, true)), (365, (138, false)), (10, (139, true)), (351, (124, false)), (49, (125, true)), (325, (95, false)), (363, (145, false)), (42, (144, true)), (284, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (258, (94, false)), (28, (93, true))], 326),
  ([(85, true), (36, true), (114, true), (92, true), (113, true), (68, true), (83, true), (96, true), (75, true), (87, true), (30, true), (102, true)], [(405, (53, false)), (409, (4, false)), (411, (13, true)), (99, (37, false)), (20, (38, true)), (100, (14, false)), (105, (88, false)), (24, (89, true)), (111, (109, false)), (178, (134, false)), (310, (155, false)), (414, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (318, (133, false)), (19, (132, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(91, false), (13, false), (36, true), (114, true)], [(99, (37, false)), (20, (38, true)), (111, (109, false)), (178, (134, false)), (315, (115, false)), (33, (116, true)), (318, (133, false)), (19, (132, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(99, false), (14, true), (83, true), (68, true), (113, true), (92, true), (36, true), (114, true), (96, true), (87, true), (85, false)], [(107, (12, false)), (47, (13, true)), (105, (88, false)), (24, (89, true)), (270, (70, false)), (300, (145, false)), (310, (155, false)), (338, (153, false)), (15, (154, true)), (336, (97, false)), (41, (98, true)), (334, (140, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (197, (150, false)), (416, (91, false)), (25, (90, true)), (311, (111, false)), (43, (112, true)), (264, (67, false)), (21, (66, true)), (260, (81, false)), (37, (82, true)), (282, (73, false)), (297, (151, false)), (8, (152, true)), (280, (71, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (258, (94, false)), (286, (146, false)), (42, (144, true)), (326, (93, false)), (28, (95, true)), (325, (125, false)), (49, (124, true)), (351, (139, false)), (10, (138, true))], 362),
  ([(140, false), (155, true), (157, true), (96, true)], [(334, (98, false)), (41, (97, true)), (336, (154, false)), (15, (153, true)), (367, (158, false)), (26, (156, true))], 368),
  ([(82, false), (140, true), (85, false)], [(270, (70, false)), (282, (73, false)), (297, (151, false)), (300, (145, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (197, (150, false)), (8, (152, true)), (280, (71, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (258, (94, false)), (286, (146, false)), (42, (144, true)), (326, (93, false)), (28, (95, true)), (325, (125, false)), (49, (124, true)), (351, (139, false)), (10, (138, true))], 362),
  ([(14, true), (53, true), (36, true), (92, true), (113, true), (68, true), (83, true), (85, false), (96, true), (114, true), (87, true)], [(219, (52, false)), (11, (51, true)), (224, (129, false)), (303, (157, false)), (372, (142, true)), (183, (40, false)), (417, (99, false)), (413, (4, true)), (72, (100, false)), (4, (101, true)), (340, (155, false)), (418, (140, false)), (419, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (47, (13, true)), (99, (37, false)), (20, (38, true)), (111, (109, false)), (178, (134, false)), (318, (133, false)), (19, (132, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(155, false), (140, true), (157, true), (96, true)], [(337, (98, false)), (41, (97, true)), (333, (139, false)), (10, (138, true)), (365, (156, false)), (26, (158, true))], 370),
  ([(153, false), (3, true), (157, true), (101, true)], [(338, (99, false)), (4, (100, true)), (72, (4, false)), (23, (5, true)), (76, (158, false)), (26, (156, true))], 368),
  ([(53, true), (96, true), (83, true), (68, true), (113, true), (92, true), (30, true), (87, true), (36, true), (85, false), (114, true)], [(219, (52, false)), (11, (51, true)), (68, (3, false)), (300, (145, false)), (303, (157, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (420, (14, true)), (100, (38, false)), (20, (37, true)), (106, (89, false)), (24, (88, true)), (109, (101, false)), (177, (133, false)), (309, (154, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (259, (95, false)), (422, (153, false)), (15, (155, true)), (337, (98, false)), (41, (97, true)), (333, (139, false)), (370, (158, false)), (26, (156, true)), (365, (138, false)), (10, (140, true)), (352, (125, false)), (49, (124, true)), (324, (94, false)), (28, (93, true)), (326, (144, false)), (42, (146, true))], 364),
  ([(140, false), (5, true), (157, true), (83, true), (68, true), (113, true), (92, true), (30, true), (36, true), (96, true), (87, true)], [(334, (98, false)), (41, (97, true)), (336, (154, false)), (352, (125, false)), (364, (146, false)), (367, (158, false)), (26, (156, true)), (74, (3, false)), (23, (4, true)), (72, (100, false)), (368, (153, false)), (15, (155, true)), (310, (89, false)), (24, (88, true)), (105, (13, false)), (340, (101, false)), (4, (99, true)), (107, (12, false)), (47, (14, true)), (100, (38, false)), (20, (37, true)), (177, (133, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (49, (124, true)), (324, (94, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (28, (93, true)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (285, (145, false)), (42, (144, true))], 326)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(47, false), (113, true), (83, true), (102, true), (23, true)], [(205, (68, false)), (208, (80, false)), (211, (92, false)), (372, (142, true)), (183, (40, false)), (294, (79, false)), (36, (78, true)), (287, (75, false)), (290, (114, false)), (360, (136, false)), (403, (105, true)), (152, (30, false)), (173, (36, false)), (305, (87, false)), (329, (96, false)), (415, (85, true)), (303, (157, false)), (423, (53, true)), (70, (5, false)), (226, (131, false)), (424, (140, false)), (419, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (318, (133, false)), (346, (110, false)), (404, (13, false)), (47, (14, true)), (97, (20, false)), (106, (89, false)), (24, (88, true)), (109, (101, false)), (115, (137, false)), (14, (135, true)), (309, (154, false)), (356, (129, false)), (32, (130, true)), (129, (19, false)), (45, (18, true)), (65, (3, false)), (23, (4, true)), (72, (100, false)), (4, (99, true)), (338, (153, false)), (15, (155, true)), (337, (98, false)), (41, (97, true)), (333, (139, false)), (10, (138, true)), (365, (156, false)), (26, (158, true))], 370),
  ([(67, false), (72, true), (47, true)], [(204, (46, false)), (34, (45, true)), (200, (60, false)), (206, (78, false)), (252, (64, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (188, (120, false)), (197, (150, false)), (244, (62, false)), (52, (61, true)), (246, (76, false)), (249, (121, false)), (7, (122, true)), (169, (35, false)), (256, (74, false)), (22, (73, true)), (267, (70, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (80, true)), (289, (77, false)), (50, (75, true)), (116, (15, false)), (38, (17, true)), (121, (119, false)), (161, (33, false)), (3, (34, true)), (165, (118, false)), (13, (117, true)), (171, (151, false)), (8, (152, true)), (275, (69, false)), (44, (71, true))], 280),
  ([(75, false), (35, true), (61, true)], [(161, (33, false)), (3, (34, true)), (168, (121, false)), (245, (60, false)), (52, (62, true)), (250, (122, false)), (7, (120, true)), (188, (42, false))], 371),
  ([(30, false), (88, false), (155, true), (23, true)], [(131, (21, false)), (27, (22, true)), (135, (97, false)), (152, (105, false)), (306, (106, false)), (16, (107, true)), (309, (154, false)), (15, (153, true)), (331, (98, false)), (41, (96, true))], 335)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(133, true), (30, true), (113, true), (91, true), (132, true)], [(19, (134, true)), (160, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (311, (90, false)), (25, (92, true))], 319),
  ([(84, false), (71, true), (155, true), (23, true), (113, true), (61, true), (102, true)], [(218, (51, false)), (269, (69, false)), (44, (70, true)), (273, (103, false)), (46, (104, true)), (279, (151, false)), (302, (156, false)), (343, (116, false)), (371, (42, true)), (197, (150, false)), (8, (152, true)), (172, (35, false)), (372, (142, true)), (183, (40, false)), (427, (75, false)), (378, (119, true)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (379, (14, true)), (100, (38, false)), (103, (41, false)), (40, (39, true)), (106, (89, false)), (109, (101, false)), (112, (110, false)), (179, (114, false)), (33, (115, true)), (315, (91, false)), (345, (109, false)), (30, (108, true)), (347, (132, false)), (400, (99, false)), (4, (100, true)), (339, (154, false)), (15, (153, true)), (308, (87, false)), (24, (88, true)), (306, (106, false)), (428, (30, false)), (429, (133, true)), (159, (31, false)), (5, (32, true)), (154, (107, false)), (16, (105, true)), (173, (36, false)), (20, (37, true))], 177),
  ([(133, false), (106, true), (38, true), (30, true)], [(159, (31, false)), (5, (32, true)), (154, (107, false)), (16, (105, true)), (173, (36, false)), (20, (37, true))], 177),
  ([(91, false), (114, true), (47, true)], [(210, (46, false)), (34, (45, true)), (206, (78, false)), (315, (115, false)), (33, (116, true)), (292, (80, false)), (36, (79, true)), (294, (142, false))], 372)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(75, true), (30, true), (113, true), (47, true), (53, true), (4, true), (99, true), (73, true), (140, true), (71, true), (155, true)], [(372, (142, true)), (183, (40, false)), (386, (88, true)), (306, (106, false)), (412, (129, false)), (413, (14, true)), (100, (38, false)), (103, (41, false)), (40, (39, true)), (112, (110, false)), (179, (114, false)), (431, (133, false)), (432, (91, false)), (429, (132, true)), (317, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347),
  ([(30, true), (53, true), (47, true), (113, true), (4, true), (99, true), (140, true), (155, true), (73, true), (71, true), (61, true)], [(371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (294, (79, false)), (433, (75, true)), (116, (15, false)), (38, (17, true)), (121, (119, false)), (124, (131, false)), (161, (33, false)), (245, (60, false)), (52, (62, true)), (250, (122, false)), (7, (121, true)), (168, (34, false)), (3, (35, true)), (172, (152, false)), (8, (151, true)), (279, (70, false)), (44, (69, true)), (275, (117, false)), (13, (118, true)), (222, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (73, (101, false)), (4, (100, true)), (108, (13, false)), (224, (129, false)), (32, (130, true)), (129, (19, false)), (45, (18, true)), (95, (12, false)), (47, (14, true)), (100, (38, false)), (103, (41, false)), (40, (39, true)), (106, (89, false)), (112, (110, false)), (179, (114, false)), (287, (78, false)), (36, (80, true)), (292, (116, false)), (33, (115, true)), (315, (91, false)), (339, (154, false)), (15, (153, true)), (308, (87, false)), (24, (88, true)), (306, (106, false)), (345, (109, false)), (30, (108, true)), (347, (132, false)), (429, (133, true)), (159, (31, false)), (5, (32, true)), (154, (107, false)), (16, (105, true)), (173, (36, false)), (20, (37, true))], 177),
  ([(82, true), (140, true), (155, true), (23, true), (113, true), (102, true), (83, true)], [(37, (81, true)), (260, (66, false)), (281, (72, false)), (296, (150, false)), (371, (42, true)), (185, (63, false)), (188, (120, false)), (372, (142, true)), (126, (16, false)), (425, (47, false)), (426, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (255, (73, false)), (22, (74, true)), (268, (71, false)), (381, (85, false)), (430, (84, false)), (2, (86, true)), (220, (53, false)), (380, (157, true)), (75, (4, false)), (366, (139, false)), (10, (138, true)), (332, (96, false)), (369, (154, false)), (15, (153, true)), (308, (87, false)), (338, (99, false)), (434, (30, true)), (131, (21, false)), (27, (22, true)), (135, (97, false)), (41, (98, true)), (152, (105, false)), (331, (107, false)), (16, (106, true)), (306, (88, false)), (24, (89, true)), (106, (14, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(61, false), (67, true), (47, true)], [(201, (46, false)), (34, (45, true)), (203, (66, false)), (21, (68, true)), (243, (64, false)), (253, (65, false)), (0, (63, true)), (185, (42, false))], 371)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(140, true), (155, true), (23, true), (113, true), (102, true), (83, true)], [(371, (42, true)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (425, (47, false)), (435, (82, true)), (261, (67, false)), (282, (73, false)), (297, (151, false)), (8, (152, true)), (172, (35, false)), (280, (71, false)), (381, (85, false)), (436, (61, false)), (427, (75, false)), (430, (84, false)), (2, (86, true)), (220, (53, false)), (380, (157, true)), (75, (4, false)), (369, (154, false)), (15, (153, true)), (338, (99, false)), (386, (88, true)), (306, (106, false)), (412, (129, false)), (413, (14, true)), (100, (38, false)), (103, (41, false)), (40, (39, true)), (112, (110, false)), (179, (114, false)), (428, (30, false)), (431, (133, false)), (432, (91, false)), (429, (132, true)), (317, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347),
  ([(14, false), (30, true), (113, true), (47, true), (106, true)], [(100, (38, false)), (103, (41, false)), (112, (110, false)), (372, (142, true)), (183, (40, false)), (40, (39, true)), (179, (114, false)), (431, (133, false)), (432, (91, false)), (429, (132, true)), (317, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347),
  ([(84, false), (61, true), (155, true), (23, true), (113, true), (83, true), (102, true)], [(371, (42, true)), (185, (63, false)), (197, (150, false)), (425, (47, false)), (430, (71, true)), (268, (74, false)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (244, (62, false)), (52, (60, true)), (200, (45, false)), (34, (46, true)), (204, (67, false)), (21, (68, true))], 253),
  ([(86, false), (75, true), (99, true), (4, true), (14, true)], [(220, (53, false)), (271, (71, false)), (371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (50, (76, true)), (121, (119, false)), (162, (34, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (3, (35, true)), (172, (152, false)), (8, (151, true)), (275, (69, false)), (44, (70, true))], 279)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(67, false), (83, true), (47, true)], [(204, (46, false)), (34, (45, true)), (200, (60, false)), (206, (78, false)), (252, (64, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (296, (150, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (188, (120, false)), (244, (62, false)), (52, (61, true)), (246, (76, false)), (249, (121, false)), (7, (122, true)), (169, (35, false)), (256, (74, false)), (22, (73, true)), (267, (70, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (80, true)), (289, (77, false)), (50, (75, true)), (116, (15, false)), (38, (17, true)), (121, (119, false)), (161, (33, false)), (3, (34, true)), (165, (118, false)), (13, (117, true)), (171, (151, false)), (8, (152, true)), (275, (69, false)), (44, (71, true))], 280),
  ([(71, false), (67, true), (83, true)], [(268, (74, false)), (280, (152, false)), (371, (42, true)), (185, (63, false)), (197, (150, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (22, (72, true))], 281),
  ([(53, false), (99, true), (23, true), (71, true), (73, true), (84, true)], [(70, (5, false)), (220, (86, false)), (2, (85, true)), (270, (70, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (256, (65, false)), (286, (146, false)), (300, (145, false)), (42, (144, true)), (303, (157, false)), (326, (93, false)), (362, (138, false)), (371, (42, true)), (185, (63, false)), (0, (64, true)), (191, (123, false)), (258, (94, false)), (28, (95, true)), (325, (125, false)), (49, (124, true)), (138, (22, false)), (27, (21, true)), (134, (96, false)), (351, (139, false)), (10, (140, true)), (334, (98, false)), (41, (97, true)), (336, (154, false)), (367, (158, false)), (26, (156, true)), (74, (3, false)), (23, (4, true)), (72, (100, false)), (4, (101, true)), (340, (155, false)), (15, (153, true))], 368),
  ([(99, true), (14, true), (113, true), (102, true), (83, true), (23, true), (75, true), (73, true), (84, true)], [(371, (42, true)), (191, (123, false)), (425, (47, false)), (441, (67, false)), (442, (71, false)), (443, (53, false)), (412, (129, false)), (413, (4, true)), (72, (100, false)), (4, (101, true)), (75, (157, false)), (340, (155, false)), (437, (140, true)), (334, (98, false)), (352, (125, false)), (49, (124, true)), (138, (22, false)), (27, (21, true)), (134, (96, false)), (41, (97, true)), (336, (154, false)), (15, (153, true)), (367, (158, false)), (26, (156, true))], 368)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(140, false), (109, true), (47, true), (113, true), (37, true), (88, true), (153, true), (23, true)], [(334, (98, false)), (352, (125, false)), (371, (42, true)), (191, (123, false)), (49, (124, true)), (138, (22, false)), (27, (21, true)), (131, (30, false)), (134, (96, false)), (41, (97, true)), (330, (106, false)), (336, (154, false)), (15, (155, true)), (310, (89, false)), (24, (87, true)), (305, (105, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (319, (92, false)), (25, (91, true)), (210, (46, false)), (34, (45, true)), (206, (78, false)), (315, (115, false)), (349, (110, false)), (30, (108, true)), (344, (114, false)), (33, (116, true)), (292, (80, false)), (36, (79, true)), (294, (142, false))], 372),
  ([(97, false), (14, false), (47, true), (113, true), (23, true)], [(100, (38, false)), (103, (41, false)), (112, (110, false)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (330, (106, false)), (372, (142, true)), (183, (40, false)), (40, (39, true)), (179, (114, false)), (431, (133, false)), (432, (91, false)), (429, (132, true)), (317, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347),
  ([(140, true), (97, true), (82, true), (23, true), (113, true), (102, true), (83, true)], [(37, (81, true)), (260, (66, false)), (281, (72, false)), (296, (150, false)), (371, (42, true)), (185, (63, false)), (188, (120, false)), (372, (142, true)), (126, (16, false)), (425, (47, false)), (426, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (255, (73, false)), (22, (74, true)), (268, (71, false)), (381, (85, false)), (399, (155, false)), (430, (84, false)), (2, (86, true)), (220, (53, false)), (380, (157, true)), (75, (4, false)), (366, (139, false)), (10, (138, true)), (332, (96, false)), (41, (98, true)), (331, (107, false)), (369, (154, false)), (15, (153, true)), (308, (87, false)), (338, (99, false)), (434, (30, true)), (152, (105, false)), (16, (106, true)), (306, (88, false)), (24, (89, true)), (106, (14, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(97, true), (82, true), (23, true), (113, true), (102, true), (83, true)], [(371, (42, true)), (191, (123, false)), (447, (140, true)), (334, (98, false)), (41, (96, true)), (134, (21, false)), (27, (22, true)), (138, (124, false)), (49, (125, true))], 352)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(53, true), (99, true), (61, true), (71, true), (4, true), (14, true)], [(371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(99, true), (101, true), (71, true), (23, true), (73, true), (14, true), (61, true)], [(4, (100, true)), (72, (4, false)), (371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (449, (53, true)), (223, (119, false)), (443, (84, true)), (269, (69, false)), (44, (70, true)), (276, (118, false)), (13, (117, true)), (119, (15, false)), (38, (17, true)), (118, (77, false)), (164, (33, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(99, false), (140, false), (113, true), (14, true), (47, true), (23, true)], [(107, (12, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (111, (109, false)), (334, (98, false)), (338, (153, false)), (352, (125, false)), (371, (42, true)), (191, (123, false)), (49, (124, true)), (138, (22, false)), (27, (21, true)), (131, (30, false)), (134, (96, false)), (41, (97, true)), (330, (106, false)), (336, (154, false)), (15, (155, true)), (310, (89, false)), (24, (87, true)), (305, (105, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (319, (92, false)), (25, (91, true)), (210, (46, false)), (34, (45, true)), (206, (78, false)), (315, (115, false)), (349, (110, false)), (30, (108, true)), (344, (114, false)), (33, (116, true)), (292, (80, false)), (36, (79, true)), (294, (142, false))], 372),
  ([(140, false), (14, true), (23, true), (73, true), (96, true), (113, true), (83, true), (102, true)], [(334, (98, false)), (41, (97, true)), (336, (154, false)), (367, (158, false)), (371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (425, (47, false)), (441, (67, false)), (436, (61, false)), (442, (71, false)), (451, (99, false)), (450, (101, true)), (73, (5, false)), (340, (155, false)), (15, (153, true)), (368, (156, false)), (26, (157, true)), (75, (4, false)), (23, (3, true)), (68, (51, false)), (303, (85, false)), (377, (131, false)), (430, (84, false)), (2, (86, true)), (220, (53, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(82, true), (113, true), (23, true), (102, true), (83, true)], [(37, (81, true)), (260, (66, false)), (281, (72, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (294, (79, false)), (425, (47, false)), (426, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (255, (73, false)), (22, (74, true)), (268, (71, false)), (448, (97, true)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (134, (96, false)), (330, (106, false)), (438, (14, false)), (452, (140, false)), (435, (155, true)), (310, (89, false)), (340, (101, false)), (450, (99, true)), (107, (12, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (24, (87, true)), (111, (109, false)), (305, (105, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (319, (92, false)), (25, (91, true)), (210, (46, false)), (34, (45, true)), (206, (78, false)), (36, (80, true)), (292, (116, false)), (315, (115, false)), (33, (114, true)), (344, (108, false)), (30, (110, true))], 349),
  ([(99, false), (14, true), (23, true), (102, true), (83, true), (113, true)], [(107, (12, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (111, (109, false)), (338, (153, false)), (372, (142, true)), (294, (79, false)), (425, (47, false)), (441, (67, false)), (442, (71, false)), (445, (140, false)), (437, (155, true)), (310, (89, false)), (24, (87, true)), (305, (105, false)), (453, (82, true)), (282, (73, false)), (381, (85, false)), (399, (97, true)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (330, (106, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (319, (92, false)), (25, (91, true)), (210, (46, false)), (34, (45, true)), (206, (78, false)), (36, (80, true)), (292, (116, false)), (315, (115, false)), (33, (114, true)), (344, (108, false)), (30, (110, true))], 349),
  ([(14, true), (113, true), (102, true), (83, true), (23, true)], [(371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (425, (47, false)), (441, (67, false)), (436, (61, false)), (442, (71, false)), (453, (82, true)), (282, (73, false)), (297, (151, false)), (8, (152, true)), (172, (35, false)), (427, (75, false)), (454, (99, false)), (444, (84, true)), (218, (51, false)), (269, (69, false)), (44, (70, true)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (225, (130, false)), (32, (131, true)), (130, (20, false)), (358, (137, false)), (14, (135, true)), (113, (12, false)), (47, (13, true)), (96, (19, false)), (45, (18, true)), (65, (3, false)), (23, (5, true)), (73, (101, false)), (4, (100, true))], 108),
  ([(155, true), (154, true), (23, true), (113, true), (102, true), (83, true)], [(15, (153, true)), (335, (96, false)), (338, (99, false)), (368, (156, false)), (371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (425, (47, false)), (437, (140, true)), (334, (98, false)), (41, (97, true)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (330, (106, false)), (367, (158, false)), (26, (157, true)), (75, (4, false)), (303, (85, false)), (438, (14, false)), (377, (131, false)), (441, (67, false)), (436, (61, false)), (439, (84, false)), (2, (86, true)), (220, (53, false)), (271, (71, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(155, false), (97, true), (73, true), (71, true), (23, true)], [(337, (98, false)), (41, (96, true)), (134, (21, false)), (27, (22, true)), (138, (124, false)), (332, (138, false)), (370, (158, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (49, (125, true)), (325, (95, false)), (352, (140, false)), (10, (139, true)), (363, (145, false)), (366, (157, false)), (26, (156, true)), (302, (84, false)), (380, (86, false)), (2, (85, true)), (270, (70, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (258, (94, false)), (28, (93, true)), (286, (146, false)), (42, (144, true))], 326),
  ([(126, true), (128, true), (58, true)], [(31, (127, true)), (150, (28, false)), (216, (49, false)), (354, (148, false)), (371, (42, true)), (89, (9, false)), (191, (123, false)), (376, (27, false)), (51, (29, true)), (82, (8, false)), (148, (50, false)), (9, (48, true)), (212, (57, false)), (17, (59, true)), (229, (56, false)), (235, (113, false)), (241, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (78, (10, false)), (48, (11, true)), (55, (2, false)), (88, (23, false)), (94, (83, false)), (230, (54, false)), (29, (55, true)), (60, (1, false)), (6, (0, true)), (62, (102, false)), (425, (47, false)), (441, (67, false)), (442, (71, false)), (453, (82, true)), (282, (73, false)), (455, (14, true)), (446, (97, false)), (457, (155, false)), (437, (140, true)), (334, (98, false)), (41, (96, true)), (134, (21, false)), (27, (22, true)), (138, (124, false)), (49, (125, true))], 352),
  ([(14, false), (85, true), (96, true), (83, true), (113, true), (155, true), (30, true), (97, false), (23, true)], [(97, (20, false)), (100, (38, false)), (109, (101, false)), (115, (137, false)), (330, (106, false)), (333, (139, false)), (336, (154, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (394, (53, false)), (431, (133, false)), (438, (47, true)), (205, (68, false)), (211, (92, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(75, true), (146, true), (83, true), (155, true), (14, true), (85, true), (99, true), (4, true)], [(371, (42, true)), (197, (150, false)), (440, (86, false)), (2, (84, true)), (299, (144, false)), (42, (145, true)), (285, (73, false)), (379, (71, true)), (268, (74, false)), (22, (72, true)), (280, (152, false)), (8, (151, true)), (281, (81, false)), (37, (82, true))], 297)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(140, false), (155, true), (83, true), (113, true), (23, true)], [(334, (98, false)), (352, (125, false)), (364, (146, false)), (367, (158, false)), (371, (42, true)), (185, (63, false)), (188, (120, false)), (191, (123, false)), (49, (124, true)), (138, (22, false)), (27, (21, true)), (131, (30, false)), (134, (96, false)), (41, (97, true)), (197, (150, false)), (336, (154, false)), (15, (153, true)), (338, (99, false)), (368, (156, false)), (26, (157, true)), (75, (4, false)), (303, (85, false)), (372, (142, true)), (294, (79, false)), (456, (102, true)), (272, (69, false)), (459, (14, false)), (460, (75, true)), (161, (33, false)), (245, (60, false)), (287, (78, false)), (36, (80, true)), (208, (47, false)), (441, (67, false)), (436, (61, false)), (52, (62, true)), (244, (65, false)), (0, (64, true)), (250, (122, false)), (7, (121, true)), (168, (34, false)), (3, (35, true)), (172, (152, false)), (8, (151, true)), (255, (73, false)), (279, (70, false)), (44, (71, true)), (268, (74, false)), (22, (72, true)), (281, (81, false)), (37, (82, true))], 297),
  ([(61, true), (99, true), (14, true), (71, true), (140, true), (155, true), (70, false)], [(267, (73, false)), (270, (85, false)), (279, (151, false)), (371, (42, true)), (197, (150, false)), (8, (152, true)), (172, (35, false)), (372, (142, true)), (126, (16, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (379, (84, false)), (2, (86, true)), (380, (157, true)), (75, (4, false)), (377, (131, false)), (32, (130, true)), (129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108),
  ([(97, false), (14, true), (113, true), (71, true), (155, true), (67, true), (83, true), (23, true)], [(336, (154, false)), (15, (153, true)), (338, (99, false)), (368, (156, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (455, (102, true)), (272, (69, false)), (44, (70, true)), (270, (85, false)), (276, (118, false)), (461, (140, false)), (462, (61, true)), (201, (46, false)), (243, (64, false)), (0, (65, true)), (246, (76, false)), (253, (68, false)), (21, (66, true)), (203, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (287, (75, false)), (50, (77, true)), (118, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (122, (129, false)), (223, (53, false)), (379, (84, false)), (2, (86, true)), (304, (158, false)), (26, (157, true)), (75, (4, false)), (377, (131, false)), (32, (130, true)), (129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108),
  ([(47, false), (14, true), (155, true), (140, true), (97, true), (71, true), (70, false), (83, true), (67, true)], [(208, (80, false)), (267, (73, false)), (270, (85, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (78, true)), (287, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (379, (84, false)), (2, (86, true)), (380, (157, true)), (75, (4, false)), (369, (154, false)), (15, (153, true)), (338, (99, false)), (377, (131, false)), (32, (130, true)), (129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(14, true), (67, true), (71, true), (155, true), (83, true), (113, true), (23, true)], [(371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (455, (102, true)), (272, (69, false)), (44, (70, true)), (267, (73, false)), (270, (85, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (461, (140, false)), (463, (97, false)), (464, (47, false)), (436, (61, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (379, (84, false)), (2, (86, true)), (380, (157, true)), (75, (4, false)), (369, (154, false)), (15, (153, true)), (338, (99, false)), (377, (131, false)), (32, (130, true)), (129, (19, false)), (225, (52, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (73, (101, false)), (4, (100, true)), (95, (12, false)), (47, (13, true))], 108),
  ([(157, false), (14, false), (23, true), (83, true), (113, true), (155, true)], [(75, (4, false)), (97, (20, false)), (100, (38, false)), (106, (89, false)), (115, (137, false)), (303, (85, false)), (366, (139, false)), (369, (154, false)), (15, (153, true)), (308, (87, false)), (24, (88, true)), (306, (106, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (394, (53, false)), (428, (30, false)), (431, (133, false)), (438, (47, true)), (205, (68, false)), (211, (92, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(47, false), (38, true), (155, true), (23, true), (140, true), (71, true), (156, true), (51, true), (70, false), (113, true), (67, true)], [(205, (68, false)), (21, (66, true)), (208, (80, false)), (211, (92, false)), (263, (111, false)), (43, (112, true)), (156, (31, false)), (312, (91, false)), (25, (90, true)), (317, (132, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (78, true)), (287, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (225, (130, false)), (32, (131, true)), (400, (99, false)), (377, (14, true)), (106, (89, false)), (109, (101, false)), (4, (100, true)), (339, (154, false)), (15, (153, true)), (308, (87, false)), (24, (88, true)), (306, (106, false)), (428, (30, false)), (5, (32, true)), (154, (107, false)), (16, (105, true)), (160, (134, false)), (19, (133, true)), (173, (36, false)), (20, (37, true))], 177),
  ([(67, true), (71, true), (23, true), (155, true), (113, true), (83, true)], [(371, (42, true)), (197, (150, false)), (461, (140, false)), (437, (102, true)), (272, (69, false)), (44, (70, true)), (267, (73, false)), (270, (85, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (341, (114, false)), (465, (14, true)), (100, (38, false)), (106, (89, false)), (109, (101, false)), (112, (110, false)), (466, (157, false)), (380, (86, false)), (2, (84, true)), (218, (51, false)), (302, (156, false)), (26, (158, true)), (76, (5, false)), (467, (47, false)), (432, (91, false)), (436, (61, false)), (427, (75, false)), (378, (119, true)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (23, (3, true)), (71, (99, false)), (4, (100, true)), (339, (154, false)), (15, (153, true)), (308, (87, false)), (24, (88, true)), (306, (106, false)), (428, (30, false)), (431, (133, false)), (429, (132, true)), (317, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(71, true), (155, true), (23, true), (83, true), (113, true)], [(371, (42, true)), (185, (63, false)), (461, (140, false)), (437, (102, true)), (272, (69, false)), (44, (70, true)), (267, (73, false)), (468, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (22, (72, true)), (261, (82, false)), (37, (81, true))], 281),
  ([(88, false), (155, true), (23, true), (83, true), (113, true)], [(105, (13, false)), (309, (154, false)), (15, (153, true)), (338, (99, false)), (368, (156, false)), (371, (42, true)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (360, (136, false)), (456, (102, true)), (341, (114, false)), (469, (71, true)), (268, (74, false)), (271, (86, false)), (277, (119, false)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (253, (68, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (426, (47, true)), (211, (92, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (47, (14, true)), (97, (20, false)), (109, (101, false)), (4, (100, true)), (72, (4, false)), (115, (137, false)), (14, (135, true)), (356, (129, false)), (392, (52, false)), (394, (53, false)), (11, (51, true)), (68, (3, false)), (23, (5, true)), (76, (158, false)), (26, (157, true)), (218, (84, false)), (2, (85, true))], 303),
  ([(99, true), (155, true), (113, true), (83, true), (23, true)], [(371, (42, true)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (461, (140, false)), (437, (102, true)), (341, (114, false)), (469, (71, true)), (268, (74, false)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (253, (68, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (155, (30, false)), (311, (90, false)), (426, (47, true)), (211, (92, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (318, (133, false)), (346, (110, false)), (390, (106, false)), (470, (88, false)), (385, (14, false)), (47, (13, true)), (99, (37, false)), (111, (109, false)), (30, (108, true)), (347, (132, false)), (19, (134, true)), (160, (32, false)), (5, (31, true)), (132, (22, false)), (27, (21, true)), (134, (96, false)), (178, (38, false)), (20, (36, true)), (173, (105, false)), (16, (107, true)), (307, (89, false)), (24, (87, true)), (308, (153, false)), (15, (154, true)), (331, (98, false)), (41, (97, true))], 336),
  ([(105, true), (97, true), (23, true), (114, true), (92, true), (111, false)], [(155, (30, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (318, (133, false)), (372, (142, true)), (183, (40, false)), (40, (39, true)), (101, (12, false)), (390, (106, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (132, (22, false)), (27, (21, true)), (134, (96, false)), (41, (98, true))], 331)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(155, true), (23, true), (113, true), (83, true)], [(371, (42, true)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (461, (140, false)), (437, (102, true)), (341, (114, false)), (469, (71, true)), (268, (74, false)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (253, (68, false)), (21, (67, true)), (264, (112, false)), (43, (111, true)), (311, (90, false)), (426, (47, true)), (211, (92, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (181, (41, false)), (40, (39, true)), (101, (12, false)), (318, (133, false)), (346, (110, false)), (470, (88, false)), (471, (99, true)), (338, (153, false)), (15, (154, true)), (336, (97, false)), (472, (105, true)), (173, (36, false)), (305, (87, false)), (24, (89, true)), (106, (14, false)), (47, (13, true)), (99, (37, false)), (20, (38, true)), (111, (109, false)), (30, (108, true)), (178, (134, false)), (19, (132, true))], 347),
  ([(97, false), (66, true), (83, true), (129, true), (105, true), (113, true), (30, true), (14, false), (23, true)], [(103, (41, false)), (135, (22, false)), (27, (21, true)), (134, (96, false)), (330, (106, false)), (16, (107, true)), (333, (139, false)), (336, (154, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (40, (39, true)), (179, (114, false)), (438, (47, true)), (205, (68, false)), (21, (67, true)), (211, (92, false)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (396, (99, true)), (71, (3, false)), (338, (153, false)), (15, (155, true)), (370, (158, false)), (26, (157, true)), (75, (4, false)), (23, (5, true)), (70, (53, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(111, false), (105, true), (83, true), (23, true), (129, true), (113, true), (14, false)], [(100, (38, false)), (155, (30, false)), (263, (66, false)), (311, (90, false)), (371, (42, true)), (185, (63, false)), (191, (123, false)), (197, (150, false)), (473, (155, true)), (337, (98, false)), (370, (158, false)), (474, (97, false)), (41, (96, true)), (134, (21, false)), (27, (22, true)), (132, (31, false)), (5, (32, true)), (138, (124, false)), (49, (125, true)), (154, (107, false)), (16, (106, true)), (160, (134, false)), (174, (37, false)), (20, (36, true)), (176, (132, false)), (19, (133, true)), (318, (91, false)), (25, (92, true)), (211, (47, false)), (325, (95, false)), (332, (138, false)), (352, (140, false)), (10, (139, true)), (363, (145, false)), (366, (157, false)), (26, (156, true)), (302, (84, false)), (441, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (258, (94, false)), (28, (93, true)), (326, (144, false)), (42, (146, true)), (286, (74, false)), (22, (72, true)), (266, (69, false)), (281, (81, false)), (37, (82, true)), (297, (151, false)), (8, (152, true)), (280, (71, false)), (44, (70, true)), (270, (85, false)), (2, (86, true))], 301),
  ([(97, true), (71, true), (113, true), (83, true), (23, true)], [(371, (42, true)), (185, (63, false)), (188, (120, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (469, (155, true)), (457, (73, true)), (255, (64, false)), (0, (65, true)), (244, (62, false)), (253, (68, false)), (267, (70, false)), (44, (69, true)), (272, (102, false)), (275, (117, false)), (282, (82, false)), (37, (81, true)), (260, (66, false)), (21, (67, true)), (204, (46, false)), (425, (47, false)), (34, (45, true)), (200, (60, false)), (52, (61, true)), (206, (78, false)), (36, (80, true)), (246, (76, false)), (249, (121, false)), (7, (122, true)), (169, (35, false)), (289, (77, false)), (50, (75, true)), (116, (15, false)), (38, (17, true)), (121, (119, false)), (13, (118, true)), (161, (33, false)), (3, (34, true))], 165)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(105, true), (129, true), (113, true), (83, true), (23, true), (14, false)], [(475, (111, false)), (43, (112, true)), (156, (31, false)), (264, (67, false)), (442, (71, false)), (476, (97, true)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (5, (32, true)), (154, (107, false)), (16, (106, true))], 330),
  ([(12, true), (13, true), (113, true), (83, true), (23, true)], [(47, (14, true)), (97, (20, false)), (100, (38, false)), (115, (137, false)), (371, (42, true)), (185, (63, false)), (372, (142, true)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (473, (155, true)), (337, (98, false)), (370, (158, false)), (477, (105, true)), (152, (30, false)), (173, (36, false)), (20, (37, true)), (174, (106, false)), (177, (133, false)), (329, (96, false)), (41, (97, true)), (333, (139, false)), (438, (47, true)), (205, (68, false)), (211, (92, false)), (407, (112, false)), (43, (111, true)), (263, (66, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (157, true)), (75, (4, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (392, (52, false)), (11, (53, true)), (70, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(47, true), (69, true), (101, true), (23, true), (99, true), (14, true), (83, true)], [(4, (100, true)), (72, (4, false)), (108, (13, false)), (47, (12, true)), (95, (18, false)), (113, (135, false)), (371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (137, true)), (358, (131, false)), (441, (67, false)), (436, (61, false)), (442, (71, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (32, (130, true)), (129, (19, false)), (45, (20, true)), (67, (5, false)), (23, (3, true)), (68, (51, false)), (223, (53, false)), (11, (52, true))], 225),
  ([(13, true), (83, true), (113, true), (23, true)], [(371, (42, true)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (294, (79, false)), (360, (136, false)), (473, (155, true)), (340, (101, false)), (478, (12, true)), (95, (18, false)), (101, (39, false)), (40, (41, true)), (103, (14, false)), (107, (99, false)), (4, (100, true)), (72, (4, false)), (113, (135, false)), (14, (137, true)), (181, (116, false)), (358, (131, false)), (455, (102, true)), (272, (69, false)), (341, (114, false)), (33, (115, true)), (315, (91, false)), (479, (47, true)), (205, (68, false)), (208, (80, false)), (36, (78, true)), (211, (92, false)), (25, (90, true)), (287, (75, false)), (311, (111, false)), (43, (112, true)), (264, (67, false)), (21, (66, true)), (260, (81, false)), (37, (82, true)), (297, (151, false)), (8, (152, true)), (280, (71, false)), (44, (70, true)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (32, (130, true)), (129, (19, false)), (45, (20, true)), (67, (5, false)), (23, (3, true)), (68, (51, false)), (223, (53, false)), (11, (52, true))], 225)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(71, true), (83, true), (113, true), (23, true)], [(371, (42, true)), (185, (63, false)), (372, (142, true)), (294, (79, false)), (469, (155, true)), (310, (89, false)), (370, (158, false)), (476, (97, true)), (135, (22, false)), (27, (21, true)), (131, (30, false)), (330, (106, false)), (333, (139, false)), (480, (13, true)), (99, (37, false)), (105, (88, false)), (24, (87, true)), (111, (109, false)), (305, (105, false)), (16, (107, true)), (154, (32, false)), (5, (31, true)), (156, (112, false)), (43, (111, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (263, (66, false)), (311, (90, false)), (319, (92, false)), (25, (91, true)), (210, (46, false)), (315, (115, false)), (349, (110, false)), (30, (108, true)), (344, (114, false)), (33, (116, true)), (292, (80, false)), (36, (78, true)), (206, (45, false)), (34, (47, true)), (205, (68, false)), (21, (67, true)), (252, (64, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (261, (82, false)), (37, (81, true)), (281, (72, false)), (22, (73, true)), (267, (70, false)), (44, (69, true)), (269, (84, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (2, (85, true)), (303, (157, false)), (26, (156, true)), (364, (140, false)), (10, (138, true))], 365),
  ([(126, false), (58, true)], [(140, (24, false)), (149, (27, false)), (215, (48, false)), (236, (57, false)), (17, (59, true)), (214, (50, false)), (9, (49, true)), (147, (28, false)), (51, (29, true)), (82, (8, false)), (229, (56, false)), (235, (113, false)), (241, (149, false)), (353, (147, false)), (18, (148, true)), (84, (7, false)), (39, (6, true)), (77, (9, false)), (144, (25, false)), (12, (26, true)), (58, (2, false)), (231, (55, false)), (29, (54, true)), (59, (0, false)), (6, (1, true)), (54, (10, false)), (48, (11, true)), (63, (103, false)), (88, (23, false)), (94, (83, false)), (371, (42, true)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (473, (155, true)), (337, (98, false)), (340, (101, false)), (370, (158, false)), (480, (13, true)), (96, (19, false)), (108, (100, false)), (4, (99, true)), (71, (3, false)), (111, (109, false)), (481, (71, true)), (268, (74, false)), (271, (86, false)), (274, (104, false)), (46, (102, true)), (277, (119, false)), (280, (152, false)), (8, (151, true)), (297, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (253, (68, false)), (21, (67, true)), (259, (95, false)), (264, (112, false)), (43, (111, true)), (155, (30, false)), (285, (145, false)), (311, (90, false)), (341, (114, false)), (426, (47, true)), (211, (92, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (318, (133, false)), (346, (110, false)), (30, (108, true)), (347, (132, false)), (19, (134, true)), (160, (32, false)), (5, (31, true)), (132, (22, false)), (27, (21, true)), (134, (96, false)), (41, (97, true)), (333, (139, false)), (389, (144, false)), (42, (146, true)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (157, true)), (75, (4, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (70, (53, false)), (128, (129, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (119, (15, false)), (38, (17, true)), (124, (131, false)), (32, (130, true))], 225),
  ([(58, true)], [(376, (27, false)), (482, (126, false)), (458, (128, true)), (151, (29, false)), (51, (28, true)), (147, (49, false)), (217, (50, false)), (9, (48, true)), (212, (57, false)), (17, (59, true))], 238),
  ([(12, false), (22, true), (67, false), (45, true), (96, true), (114, true)], [(98, (36, false)), (101, (39, false)), (110, (108, false)), (204, (46, false)), (34, (47, true)), (211, (92, false)), (264, (112, false)), (372, (142, true)), (183, (40, false)), (40, (41, true)), (181, (116, false)), (33, (115, true)), (315, (91, false)), (25, (90, true)), (311, (111, false)), (43, (113, true)), (157, (32, false)), (317, (132, false)), (345, (109, false)), (30, (110, true)), (349, (134, false)), (19, (133, true)), (159, (31, false)), (5, (30, true)), (131, (21, false)), (27, (23, true)), (136, (98, false)), (41, (97, true)), (152, (105, false)), (177, (37, false)), (20, (38, true)), (175, (107, false)), (16, (106, true))], 330)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(157, false), (129, true), (70, true), (86, true), (20, true)], [(75, (4, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (392, (52, false)), (11, (53, true)), (70, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(14, false), (12, true), (154, true), (140, true), (96, true), (70, true), (86, true), (119, true)], [(97, (20, false)), (109, (101, false)), (115, (137, false)), (372, (142, true)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (392, (52, false)), (485, (157, false)), (421, (155, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (368, (156, false)), (26, (158, true)), (76, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (68, (51, false)), (11, (53, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(22, true), (13, false), (45, true), (96, true), (99, true), (114, true), (154, true), (67, false), (32, true), (23, true)], [(27, (21, true)), (99, (37, false)), (105, (88, false)), (108, (100, false)), (4, (101, true)), (111, (109, false)), (131, (30, false)), (5, (31, true)), (153, (106, false)), (159, (133, false)), (204, (46, false)), (34, (47, true)), (211, (92, false)), (340, (155, false)), (15, (153, true)), (308, (87, false)), (24, (89, true)), (307, (107, false)), (16, (105, true)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(128, false), (25, true)], [(142, (26, false)), (12, (24, true)), (56, (0, false)), (143, (147, false)), (151, (29, false)), (217, (50, false)), (238, (59, false)), (355, (149, false)), (18, (148, true)), (84, (7, false)), (231, (55, false)), (240, (58, false)), (17, (57, true)), (212, (48, false)), (9, (49, true)), (147, (28, false)), (51, (27, true)), (80, (6, false)), (39, (8, true)), (79, (11, false)), (227, (54, false)), (29, (56, true)), (61, (2, false)), (6, (1, true)), (54, (10, false)), (48, (9, true)), (89, (42, false))], 371)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(25, true)], [(483, (58, true)), (237, (127, false)), (240, (148, false)), (488, (128, false)), (31, (126, true)), (140, (24, false)), (12, (26, true)), (145, (149, false)), (18, (147, true))], 353),
  ([(45, true), (23, true), (96, true), (13, false), (114, true), (22, true), (154, true), (67, false), (12, true), (99, true)], [(111, (109, false)), (204, (46, false)), (34, (47, true)), (211, (92, false)), (264, (112, false)), (487, (32, true)), (157, (113, false)), (43, (111, true)), (160, (134, false)), (311, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (318, (133, false)), (19, (132, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(45, false), (34, true), (62, true)], [(200, (60, false)), (52, (61, true)), (206, (78, false)), (246, (76, false)), (249, (121, false)), (371, (42, true)), (188, (120, false)), (7, (122, true)), (169, (35, false)), (3, (33, true)), (161, (75, false)), (50, (77, true)), (289, (80, false)), (36, (79, true)), (294, (142, false))], 372),
  ([(45, true), (22, true), (96, true), (13, false), (114, true), (99, true), (154, true), (67, false), (12, true)], [(99, (37, false)), (105, (88, false)), (108, (100, false)), (4, (101, true)), (111, (109, false)), (204, (46, false)), (34, (47, true)), (211, (92, false)), (340, (155, false)), (15, (153, true)), (308, (87, false)), (24, (89, true)), (307, (107, false)), (490, (23, true)), (133, (32, false)), (136, (98, false)), (41, (97, true)), (330, (106, false)), (16, (105, true)), (152, (30, false)), (5, (31, true)), (159, (133, false)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(45, false), (67, false)], [(200, (60, false)), (206, (78, false)), (252, (64, false)), (261, (82, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (188, (120, false)), (197, (150, false)), (244, (62, false)), (52, (61, true)), (246, (76, false)), (249, (121, false)), (7, (122, true)), (169, (35, false)), (256, (74, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (80, true)), (289, (77, false)), (50, (75, true)), (116, (15, false)), (38, (17, true)), (121, (119, false)), (161, (33, false)), (3, (34, true)), (165, (118, false)), (13, (117, true)), (171, (151, false)), (8, (152, true)), (275, (69, false)), (280, (71, false)), (44, (70, true)), (267, (73, false)), (22, (72, true)), (281, (81, false)), (37, (83, true))], 298),
  ([(72, true), (20, true), (157, false), (129, true), (65, false)], [(75, (4, false)), (256, (74, false)), (22, (73, true)), (259, (95, false)), (267, (70, false)), (285, (145, false)), (303, (85, false)), (366, (139, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (392, (52, false)), (11, (53, true)), (70, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(11, false)], [(55, (2, false)), (79, (8, false)), (376, (27, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215),
  ([(70, false), (74, true)], [(267, (73, false)), (22, (72, true)), (279, (151, false)), (281, (81, false)), (371, (42, true)), (89, (9, false)), (197, (150, false)), (8, (152, true)), (298, (83, false)), (37, (82, true)), (93, (10, false)), (48, (11, true)), (55, (2, false)), (79, (8, false)), (376, (27, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(140, true), (157, true), (96, true), (67, false), (154, true), (12, true), (86, true), (119, true)], [(204, (46, false)), (371, (42, true)), (89, (9, false)), (372, (142, true)), (294, (79, false)), (376, (27, false)), (421, (155, false)), (15, (153, true)), (338, (99, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (493, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (287, (75, false)), (290, (114, false)), (378, (70, false)), (486, (14, false)), (47, (13, true)), (492, (22, true)), (87, (10, false)), (48, (11, true)), (55, (2, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (79, (8, false)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215),
  ([(157, true), (86, true), (144, true), (96, true), (67, false), (154, true), (12, true), (119, true)], [(497, (140, true)), (364, (146, false)), (42, (145, true)), (300, (85, false)), (2, (84, true)), (302, (156, false)), (26, (158, true))], 367),
  ([(20, true), (86, true), (70, true), (157, false), (12, true)], [(75, (4, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (388, (129, false)), (392, (52, false)), (11, (53, true)), (70, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (129, (130, false)), (32, (131, true))], 226),
  ([(72, false), (154, true), (96, true), (67, false), (12, true)], [(204, (46, false)), (252, (64, false)), (254, (63, false)), (0, (65, true)), (244, (62, false)), (261, (82, false)), (266, (69, false)), (281, (81, false)), (37, (83, true)), (94, (11, false)), (284, (144, false)), (298, (152, false)), (371, (42, true)), (89, (9, false)), (48, (10, true)), (87, (22, false)), (197, (150, false)), (8, (151, true)), (171, (34, false)), (279, (70, false)), (44, (71, true)), (271, (86, false)), (277, (119, false)), (372, (142, true)), (294, (79, false)), (491, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (211, (92, false)), (290, (114, false)), (498, (157, true)), (75, (4, false)), (499, (20, true)), (67, (5, false)), (23, (3, true)), (71, (99, false)), (97, (14, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (108, (100, false)), (4, (101, true)), (111, (109, false)), (340, (155, false)), (15, (153, true)), (308, (87, false)), (24, (89, true)), (307, (107, false)), (490, (23, true)), (133, (32, false)), (136, (98, false)), (41, (97, true)), (330, (106, false)), (16, (105, true)), (152, (30, false)), (5, (31, true)), (159, (133, false)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(157, false), (96, true), (12, true), (67, false)], [(75, (4, false)), (204, (46, false)), (252, (64, false)), (303, (85, false)), (366, (139, false)), (369, (154, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (389, (144, false)), (493, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (290, (114, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (496, (70, false)), (500, (72, false)), (22, (73, true)), (285, (145, false)), (42, (146, true)), (301, (86, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (71, true)), (277, (119, false)), (364, (140, false)), (486, (14, false)), (47, (13, true)), (96, (19, false)), (492, (99, true)), (71, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (70, (53, false)), (11, (52, true)), (128, (129, false)), (222, (118, false)), (13, (117, true)), (119, (15, false)), (38, (17, true)), (124, (131, false)), (32, (130, true))], 225),
  ([(154, true), (14, true), (96, true), (67, false), (12, true)], [(47, (13, true)), (96, (19, false)), (204, (46, false)), (252, (64, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (493, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (290, (114, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (492, (99, true)), (71, (3, false)), (338, (153, false)), (15, (155, true)), (337, (98, false)), (41, (97, true)), (333, (139, false)), (370, (158, false)), (389, (144, false)), (496, (70, false)), (500, (72, false)), (22, (73, true)), (285, (145, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (157, true)), (75, (4, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (70, (53, false)), (128, (129, false)), (303, (85, false)), (2, (84, true)), (218, (51, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(133, false), (30, true), (92, true)], [(159, (31, false)), (5, (32, true)), (157, (113, false)), (318, (91, false)), (25, (90, true)), (311, (111, false)), (43, (112, true)), (234, (58, false)), (376, (27, false)), (482, (126, false)), (458, (128, true)), (151, (29, false)), (51, (28, true)), (147, (49, false)), (217, (50, false)), (9, (48, true)), (212, (57, false)), (17, (59, true))], 238),
  ([(14, true), (96, true), (45, true), (67, false), (12, true)], [(47, (13, true)), (99, (37, false)), (111, (109, false)), (204, (46, false)), (34, (47, true)), (208, (80, false)), (211, (92, false)), (371, (42, true)), (89, (9, false)), (372, (142, true)), (294, (79, false)), (36, (78, true)), (290, (114, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (502, (154, true)), (336, (97, false)), (41, (98, true)), (136, (23, false)), (27, (21, true)), (131, (30, false)), (331, (107, false)), (503, (133, false)), (390, (106, false)), (16, (105, true)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : prefixOK db32 steps32 = true := by decide +kernel

private def db33 : List Clause := extend db32 steps32

private def steps33 : List Step := [
  ([(154, false), (96, true), (92, true), (114, true), (89, true)], [(309, (88, false)), (24, (87, true)), (104, (12, false)), (305, (105, false)), (336, (97, false)), (41, (98, true)), (136, (23, false)), (331, (107, false)), (16, (106, true)), (153, (31, false)), (371, (42, true)), (89, (9, false)), (376, (27, false)), (398, (111, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (234, (112, false)), (43, (113, true)), (157, (32, false)), (5, (30, true)), (131, (21, false)), (27, (22, true)), (87, (10, false)), (48, (11, true)), (55, (2, false)), (79, (8, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215),
  ([(106, false), (154, true), (96, true), (89, true)], [(306, (88, false)), (24, (87, true)), (308, (153, false)), (15, (155, true)), (330, (97, false)), (41, (98, true))], 337),
  ([(98, false), (96, true), (70, true), (95, true), (154, true), (157, true), (14, false), (12, true)], [(97, (20, false)), (109, (101, false)), (115, (137, false)), (337, (155, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (368, (156, false)), (26, (158, true)), (76, (5, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (68, (51, false)), (129, (130, false)), (304, (86, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (226, (53, false)), (11, (52, true)), (219, (85, false)), (2, (84, true)), (222, (118, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(96, true), (67, false), (12, true), (45, true)], [(204, (46, false)), (34, (47, true)), (208, (80, false)), (211, (92, false)), (252, (64, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (36, (78, true)), (290, (114, false)), (360, (136, false)), (496, (70, false)), (501, (157, false)), (504, (14, true)), (97, (20, false)), (106, (89, false)), (109, (101, false)), (115, (137, false)), (14, (135, true)), (356, (129, false)), (505, (154, false)), (500, (72, false)), (22, (73, true)), (285, (145, false)), (507, (98, false)), (41, (97, true)), (333, (139, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (158, true)), (76, (5, false)), (370, (155, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (68, (51, false)), (129, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (226, (53, false)), (11, (52, true)), (219, (85, false)), (2, (84, true)), (222, (118, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass33 : prefixOK db33 steps33 = true := by decide +kernel

private def db34 : List Clause := extend db33 steps33

private def steps34 : List Step := [
  ([(67, false), (12, true)], [(252, (64, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (0, (65, true)), (191, (123, false)), (256, (74, false)), (259, (95, false)), (493, (45, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (496, (70, false)), (508, (96, true)), (134, (21, false)), (27, (23, true)), (139, (125, false)), (49, (124, true)), (324, (94, false)), (28, (93, true)), (326, (144, false)), (332, (138, false)), (335, (153, false)), (351, (139, false)), (10, (140, true)), (364, (146, false)), (42, (145, true)), (285, (73, false)), (22, (72, true)), (266, (69, false)), (44, (71, true)), (271, (86, false)), (300, (85, false)), (2, (84, true)), (302, (156, false)), (367, (158, false)), (26, (157, true)), (75, (4, false)), (369, (154, false)), (15, (155, true)), (340, (101, false)), (499, (20, true)), (67, (5, false)), (23, (3, true)), (71, (99, false)), (4, (100, true)), (97, (14, false)), (47, (13, true))], 108),
  ([(13, false), (84, false), (32, true), (45, true), (105, true), (12, true), (4, true), (154, true), (89, true)], [(96, (19, false)), (99, (37, false)), (105, (88, false)), (24, (87, true)), (108, (100, false)), (218, (51, false)), (269, (69, false)), (308, (153, false)), (15, (155, true)), (340, (101, false)), (4, (99, true)), (71, (3, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (70, (53, false)), (11, (52, true)), (128, (129, false)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (277, (71, false)), (44, (70, true)), (267, (73, false)), (279, (151, false)), (8, (152, true)), (298, (83, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (252, (67, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (210, (91, false)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (5, (31, true)), (153, (106, false)), (16, (107, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (25, (92, true))], 319),
  ([(84, false), (32, true), (12, true), (45, true), (105, true), (154, true), (89, true), (158, true)], [(218, (51, false)), (269, (69, false)), (302, (156, false)), (26, (157, true)), (75, (4, false)), (371, (42, true)), (89, (9, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (360, (136, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (510, (13, false)), (47, (14, true)), (97, (20, false)), (103, (41, false)), (40, (39, true)), (112, (110, false)), (115, (137, false)), (14, (135, true)), (179, (114, false)), (356, (129, false)), (394, (53, false)), (11, (52, true)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (277, (71, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (298, (83, false)), (37, (81, true)), (260, (66, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (210, (91, false)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (5, (31, true)), (159, (133, false)), (311, (90, false)), (25, (92, true)), (316, (116, false)), (33, (115, true)), (319, (134, false)), (19, (132, true)), (345, (109, false)), (30, (108, true))], 347),
  ([(68, false), (105, true), (12, true), (32, true), (45, true)], [(205, (47, false)), (34, (46, true)), (210, (91, false)), (265, (113, false)), (372, (142, true)), (183, (40, false)), (483, (58, true)), (234, (112, false)), (43, (111, true)), (155, (30, false)), (5, (31, true)), (153, (106, false)), (16, (107, true)), (159, (133, false)), (175, (38, false)), (311, (90, false)), (25, (92, true)), (316, (116, false)), (319, (134, false)), (19, (132, true)), (176, (36, false)), (20, (37, true)), (99, (13, false)), (47, (14, true)), (103, (41, false)), (40, (39, true)), (112, (110, false)), (179, (114, false)), (33, (115, true)), (345, (109, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass34 : prefixOK db34 steps34 = true := by decide +kernel

private def db35 : List Clause := extend db34 steps34

private def steps35 : List Step := [
  ([(72, true), (139, true), (146, true), (74, true)], [(22, (73, true)), (255, (64, false)), (285, (145, false)), (42, (144, true)), (326, (93, false)), (362, (138, false)), (10, (140, true)), (352, (125, false)), (371, (42, true)), (185, (63, false)), (0, (65, true)), (191, (123, false)), (49, (124, true)), (259, (95, false)), (28, (94, true))], 324),
  ([(96, false), (154, true), (45, true), (12, true)], [(134, (21, false)), (329, (105, false)), (332, (138, false)), (335, (153, false)), (15, (155, true)), (310, (89, false)), (370, (158, false)), (371, (42, true)), (89, (9, false)), (191, (123, false)), (197, (150, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (27, (23, true)), (93, (82, false)), (133, (32, false)), (139, (125, false)), (49, (124, true)), (351, (139, false)), (10, (140, true)), (364, (146, false)), (509, (67, false)), (511, (84, false)), (512, (68, false)), (21, (66, true)), (260, (81, false)), (37, (83, true)), (283, (74, false)), (298, (152, false)), (8, (151, true)), (279, (70, false)), (513, (72, true)), (266, (69, false)), (44, (71, true)), (271, (86, false)), (2, (85, true)), (284, (144, false)), (42, (145, true))], 300),
  ([(106, false), (32, true), (96, true)], [(153, (31, false)), (5, (30, true)), (131, (21, false)), (330, (97, false)), (41, (98, true)), (136, (23, false)), (27, (22, true)), (87, (10, false)), (371, (42, true)), (89, (9, false)), (48, (11, true)), (55, (2, false)), (79, (8, false)), (376, (27, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215),
  ([(85, false), (92, true), (45, true), (106, true), (154, true), (12, true), (119, true), (86, true), (144, true)], [(270, (70, false)), (300, (145, false)), (42, (146, true)), (286, (74, false)), (303, (157, false)), (364, (140, false)), (372, (142, true)), (294, (79, false)), (419, (82, false)), (373, (68, false)), (483, (58, true)), (234, (112, false)), (509, (67, false)), (21, (66, true)), (263, (111, false)), (43, (113, true)), (157, (32, false)), (514, (96, false)), (421, (155, false)), (15, (153, true)), (308, (87, false)), (486, (14, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (24, (89, true)), (111, (109, false)), (307, (107, false)), (16, (105, true)), (152, (30, false)), (5, (31, true)), (159, (133, false)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (210, (46, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (290, (114, false)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass35 : prefixOK db35 steps35 = true := by decide +kernel

private def db36 : List Clause := extend db35 steps35

private def steps36 : List Step := [
  ([(89, false), (92, true), (45, true), (106, true), (12, true)], [(106, (14, false)), (47, (13, true)), (99, (37, false)), (111, (109, false)), (307, (107, false)), (16, (105, true)), (152, (30, false)), (173, (36, false)), (20, (38, true)), (178, (134, false)), (372, (142, true)), (294, (79, false)), (503, (133, false)), (19, (132, true)), (317, (90, false)), (25, (91, true)), (210, (46, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (290, (114, false)), (315, (115, false)), (33, (116, true)), (346, (110, false)), (30, (108, true))], 347),
  ([(114, false), (92, true), (45, true)], [(290, (78, false)), (314, (90, false)), (25, (91, true)), (210, (46, false)), (34, (47, true)), (208, (80, false)), (36, (79, true)), (294, (142, false))], 372),
  ([(13, false), (32, true), (45, true), (12, true), (154, true), (84, false), (89, true)], [(96, (19, false)), (99, (37, false)), (105, (88, false)), (24, (87, true)), (108, (100, false)), (218, (51, false)), (269, (69, false)), (302, (156, false)), (305, (105, false)), (308, (153, false)), (15, (155, true)), (340, (101, false)), (4, (99, true)), (71, (3, false)), (370, (158, false)), (26, (157, true)), (75, (4, false)), (23, (5, true)), (67, (20, false)), (45, (18, true)), (70, (53, false)), (11, (52, true)), (128, (129, false)), (222, (118, false)), (225, (130, false)), (32, (131, true)), (124, (17, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (38, (15, true)), (119, (117, false)), (13, (119, true)), (277, (71, false)), (44, (70, true)), (267, (73, false)), (279, (151, false)), (8, (152, true)), (298, (83, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (37, (81, true)), (260, (66, false)), (281, (72, false)), (22, (74, true)), (256, (65, false)), (0, (64, true)), (252, (67, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (210, (91, false)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (5, (31, true)), (153, (106, false)), (16, (107, true)), (159, (133, false)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (311, (90, false)), (25, (92, true))], 319),
  ([(72, false), (70, true), (154, true), (12, true), (45, true)], [(266, (69, false)), (44, (71, true)), (271, (86, false)), (277, (119, false)), (280, (152, false)), (281, (81, false)), (284, (144, false)), (371, (42, true)), (197, (150, false)), (8, (151, true)), (297, (82, false)), (37, (83, true)), (262, (68, false)), (372, (142, true)), (360, (136, false)), (483, (58, true)), (234, (112, false)), (509, (67, false)), (21, (66, true)), (263, (111, false)), (43, (113, true)), (157, (32, false)), (313, (92, false)), (514, (96, false)), (515, (106, false)), (516, (85, false)), (2, (84, true)), (218, (51, false)), (302, (156, false)), (517, (89, false)), (519, (13, false)), (47, (14, true)), (97, (20, false)), (109, (101, false)), (115, (137, false)), (14, (135, true)), (356, (129, false)), (392, (52, false)), (11, (53, true)), (70, (5, false)), (226, (131, false)), (32, (130, true)), (129, (19, false)), (45, (18, true)), (65, (3, false)), (23, (4, true)), (72, (100, false)), (4, (99, true)), (75, (157, false)), (26, (158, true)), (338, (153, false)), (15, (155, true))], 370)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass36 : prefixOK db36 steps36 = true := by decide +kernel

private def db37 : List Clause := extend db36 steps36

private def steps37 : List Step := [
  ([(68, false), (14, false), (106, true)], [(205, (47, false)), (265, (113, false)), (376, (27, false)), (438, (30, true)), (155, (111, false)), (43, (112, true)), (234, (58, false)), (482, (126, false)), (458, (128, true)), (151, (29, false)), (51, (28, true)), (147, (49, false)), (217, (50, false)), (9, (48, true)), (212, (57, false)), (17, (59, true))], 238),
  ([(14, false), (106, true), (154, true), (70, true), (12, true), (72, true), (96, true)], [(97, (20, false)), (109, (101, false)), (115, (137, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (135, true)), (356, (129, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (521, (68, false)), (21, (66, true)), (260, (81, false)), (37, (83, true)), (283, (74, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (259, (95, false)), (285, (145, false)), (494, (157, false)), (507, (98, false)), (41, (97, true)), (333, (139, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (158, true)), (76, (5, false)), (370, (155, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (68, (51, false)), (129, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (226, (53, false)), (11, (52, true)), (219, (85, false)), (2, (84, true)), (222, (118, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277),
  ([(89, true), (70, true), (45, true), (154, true), (12, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (514, (96, false)), (506, (106, false)), (520, (72, false)), (522, (14, false)), (47, (13, true)), (105, (88, false)), (24, (87, true)), (305, (105, false)), (16, (107, true)), (154, (32, false)), (308, (153, false)), (15, (155, true)), (331, (98, false)), (41, (97, true)), (333, (139, false)), (370, (158, false)), (511, (84, false)), (512, (68, false)), (21, (66, true)), (260, (81, false)), (37, (83, true)), (283, (74, false)), (22, (73, true)), (255, (64, false)), (0, (65, true)), (259, (95, false)), (285, (145, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (2, (85, true)), (303, (157, false)), (26, (156, true)), (364, (140, false)), (10, (138, true))], 365),
  ([(157, false), (84, true), (99, true), (61, true), (14, true), (71, true)], [(75, (4, false)), (303, (85, false)), (2, (86, true)), (220, (53, false)), (371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (377, (131, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass37 : prefixOK db37 steps37 = true := by decide +kernel

private def db38 : List Clause := extend db37 steps37

private def steps38 : List Step := [
  ([(92, false), (88, true), (155, true), (96, true), (99, true), (14, true), (70, true), (67, true)], [(211, (47, false)), (313, (113, false)), (371, (42, true)), (185, (63, false)), (436, (61, false)), (483, (58, true)), (234, (112, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (442, (71, false)), (44, (69, true)), (266, (72, false)), (22, (74, true)), (269, (84, false)), (272, (102, false)), (286, (146, false)), (455, (23, true)), (136, (98, false)), (41, (97, true)), (333, (139, false)), (336, (154, false)), (15, (153, true)), (368, (156, false)), (524, (157, false)), (26, (158, true)), (304, (86, false)), (2, (85, true)), (300, (145, false)), (42, (144, true)), (362, (138, false)), (10, (140, true))], 367),
  ([(70, true), (154, true), (45, true), (12, true)], [(371, (42, true)), (89, (9, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (509, (67, false)), (514, (96, false)), (523, (89, true)), (106, (14, false)), (47, (13, true)), (105, (88, false)), (310, (155, false)), (15, (153, true)), (338, (99, false)), (525, (92, false)), (517, (106, true)), (153, (31, false)), (330, (97, false)), (41, (98, true)), (136, (23, false)), (27, (21, true)), (131, (30, false)), (5, (32, true)), (157, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (210, (91, false)), (25, (90, true))], 311),
  ([(154, true), (12, true), (45, true)], [(371, (42, true)), (89, (9, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (526, (70, true)), (270, (85, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (280, (71, false)), (298, (83, false)), (37, (81, true)), (260, (66, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (201, (61, false)), (210, (91, false)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (311, (90, false)), (25, (92, true)), (319, (134, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (153, (106, false)), (159, (133, false)), (19, (132, true)), (176, (36, false)), (438, (14, false)), (47, (13, true)), (96, (19, false)), (99, (37, false)), (20, (38, true)), (105, (88, false)), (108, (100, false)), (175, (107, false)), (16, (105, true)), (305, (87, false)), (24, (89, true)), (310, (155, false)), (15, (153, true)), (338, (99, false)), (4, (101, true)), (73, (5, false)), (368, (156, false)), (379, (84, false)), (2, (86, true)), (304, (158, false)), (26, (157, true)), (75, (4, false)), (23, (3, true)), (65, (18, false)), (45, (20, true)), (68, (51, false)), (11, (52, true)), (130, (131, false)), (32, (130, true))], 225),
  ([(96, false), (140, true)], [(134, (21, false)), (332, (138, false)), (10, (139, true)), (351, (124, false)), (371, (42, true)), (89, (9, false)), (191, (123, false)), (49, (125, true)), (139, (23, false)), (27, (22, true)), (87, (10, false)), (48, (11, true)), (55, (2, false)), (79, (8, false)), (376, (27, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass38 : prefixOK db38 steps38 = true := by decide +kernel

private def db39 : List Clause := extend db38 steps38

private def steps39 : List Step := [
  ([(140, true), (106, true), (45, true), (12, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (197, (150, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (527, (154, true)), (309, (88, false)), (336, (97, false)), (369, (157, false)), (528, (96, false)), (41, (98, true)), (331, (107, false)), (16, (105, true)), (305, (87, false)), (24, (89, true)), (106, (14, false)), (310, (155, false)), (517, (92, true)), (211, (47, false)), (34, (46, true)), (201, (61, false)), (313, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (380, (86, false)), (381, (85, false)), (2, (84, true)), (269, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (379, (75, true)), (161, (33, false)), (3, (34, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(140, false), (12, true), (45, true)], [(334, (98, false)), (352, (125, false)), (364, (146, false)), (367, (158, false)), (371, (42, true)), (89, (9, false)), (191, (123, false)), (49, (124, true)), (138, (22, false)), (197, (150, false)), (351, (139, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (527, (154, true)), (336, (97, false)), (41, (96, true)), (134, (21, false)), (27, (23, true)), (133, (32, false)), (329, (105, false)), (369, (157, false)), (26, (156, true)), (302, (84, false)), (512, (68, false)), (21, (66, true)), (260, (81, false)), (37, (83, true)), (283, (74, false)), (298, (152, false)), (8, (151, true)), (279, (70, false)), (513, (72, true)), (266, (69, false)), (44, (71, true)), (271, (86, false)), (2, (85, true)), (284, (144, false)), (42, (145, true))], 300),
  ([(12, true), (45, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (93, (82, false)), (509, (67, false)), (527, (154, true)), (336, (97, false)), (339, (100, false)), (369, (157, false)), (530, (140, false)), (528, (96, false)), (41, (98, true)), (136, (23, false)), (27, (21, true)), (131, (30, false)), (529, (106, true)), (153, (31, false)), (5, (32, true)), (157, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (205, (47, false)), (34, (46, true)), (201, (61, false)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (380, (86, false)), (381, (85, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (302, (156, false)), (26, (158, true)), (76, (5, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (23, (3, true)), (65, (18, false)), (71, (99, false)), (4, (101, true)), (109, (14, false)), (47, (13, true)), (96, (19, false)), (45, (20, true)), (130, (131, false)), (32, (130, true))], 225),
  ([(67, false), (96, true)], [(204, (46, false)), (252, (64, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (0, (65, true)), (256, (74, false)), (259, (95, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (360, (136, false)), (493, (45, false)), (34, (47, true)), (208, (80, false)), (36, (78, true)), (211, (92, false)), (290, (114, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (484, (12, false)), (496, (70, false)), (501, (157, false)), (504, (14, true)), (97, (20, false)), (106, (89, false)), (109, (101, false)), (115, (137, false)), (14, (135, true)), (356, (129, false)), (505, (154, false)), (500, (72, false)), (22, (73, true)), (285, (145, false)), (507, (98, false)), (41, (97, true)), (333, (139, false)), (389, (144, false)), (42, (146, true)), (301, (86, false)), (364, (140, false)), (10, (138, true)), (365, (156, false)), (26, (158, true)), (76, (5, false)), (370, (155, false)), (15, (153, true)), (338, (99, false)), (4, (100, true)), (72, (4, false)), (23, (3, true)), (65, (18, false)), (45, (19, true)), (68, (51, false)), (129, (130, false)), (32, (131, true)), (124, (17, false)), (38, (15, true)), (119, (117, false)), (226, (53, false)), (11, (52, true)), (219, (85, false)), (2, (84, true)), (222, (118, false)), (13, (119, true)), (269, (69, false)), (44, (71, true))], 277)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass39 : prefixOK db39 steps39 = true := by decide +kernel

private def db40 : List Clause := extend db39 steps39

private def steps40 : List Step := [
  ([(32, false), (155, true), (99, true), (67, true)], [(133, (23, false)), (157, (113, false)), (376, (27, false)), (471, (83, true)), (262, (68, false)), (21, (66, true)), (263, (111, false)), (43, (112, true)), (234, (58, false)), (482, (126, false)), (458, (128, true)), (151, (29, false)), (51, (28, true)), (147, (49, false)), (217, (50, false)), (9, (48, true)), (212, (57, false)), (17, (59, true))], 238),
  ([(92, true), (106, true), (45, true)], [(372, (142, true)), (183, (40, false)), (483, (58, true)), (234, (112, false)), (518, (114, false)), (531, (12, true)), (98, (36, false)), (101, (39, false)), (40, (41, true)), (110, (108, false)), (181, (116, false)), (33, (115, true)), (315, (91, false)), (25, (90, true)), (311, (111, false)), (43, (113, true)), (157, (32, false)), (317, (132, false)), (345, (109, false)), (30, (110, true)), (349, (134, false)), (19, (133, true)), (159, (31, false)), (5, (30, true)), (152, (105, false)), (16, (107, true)), (175, (38, false)), (20, (37, true))], 177),
  ([(157, true), (140, true), (45, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (183, (40, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (528, (96, false)), (421, (155, false)), (531, (12, true)), (101, (39, false)), (40, (41, true)), (103, (14, false)), (107, (99, false)), (532, (67, false)), (533, (32, false)), (515, (106, false)), (534, (92, true)), (211, (47, false)), (34, (46, true)), (201, (61, false)), (313, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (380, (86, false)), (381, (85, false)), (2, (84, true)), (269, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (379, (75, true)), (161, (33, false)), (3, (34, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(155, true), (140, true), (45, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (360, (136, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (528, (96, false)), (531, (12, true)), (101, (39, false)), (40, (41, true)), (103, (14, false)), (107, (99, false)), (113, (135, false)), (14, (137, true)), (358, (131, false)), (532, (67, false)), (533, (32, false)), (515, (106, false)), (534, (92, true)), (211, (47, false)), (34, (46, true)), (201, (61, false)), (313, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (381, (85, false)), (462, (70, false)), (44, (69, true)), (269, (84, false)), (2, (86, true)), (220, (53, false)), (275, (117, false)), (380, (157, true)), (75, (4, false)), (382, (130, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (121, (119, false)), (13, (118, true)), (222, (52, false)), (11, (51, true))], 224)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass40 : prefixOK db40 steps40 = true := by decide +kernel

private def db41 : List Clause := extend db40 steps40

private def steps41 : List Step := [
  ([(140, true), (45, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (183, (40, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (528, (96, false)), (531, (12, true)), (101, (39, false)), (40, (41, true)), (103, (14, false)), (104, (87, false)), (107, (99, false)), (532, (67, false)), (535, (157, true)), (75, (4, false)), (303, (85, false)), (536, (155, true)), (310, (89, false)), (24, (88, true)), (306, (106, false)), (534, (92, true)), (211, (47, false)), (34, (46, true)), (201, (61, false)), (313, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (449, (53, true)), (220, (86, false)), (2, (84, true)), (223, (119, false)), (269, (69, false)), (44, (70, true)), (276, (118, false)), (13, (117, true)), (119, (15, false)), (38, (17, true)), (118, (77, false)), (164, (33, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(84, false), (61, true), (99, true), (71, true), (14, true), (158, true)], [(218, (51, false)), (269, (69, false)), (44, (70, true)), (279, (151, false)), (302, (156, false)), (26, (157, true)), (75, (4, false)), (371, (42, true)), (197, (150, false)), (8, (152, true)), (172, (35, false)), (372, (142, true)), (126, (16, false)), (377, (131, false)), (427, (75, false)), (378, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (32, (130, true)), (223, (53, false)), (11, (52, true))], 225),
  ([(4, true), (3, true), (99, true), (71, true), (14, true), (61, true)], [(23, (5, true)), (67, (20, false)), (70, (53, false)), (73, (101, false)), (4, (100, true)), (108, (13, false)), (47, (12, true)), (95, (18, false)), (45, (19, true)), (113, (135, false)), (129, (130, false)), (371, (42, true)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (360, (136, false)), (14, (137, true)), (358, (131, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (118, (77, false)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (275, (69, false)), (44, (70, true)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (34, true)), (162, (76, false)), (50, (75, true)), (168, (121, false)), (7, (122, true)), (245, (60, false)), (52, (62, true))], 250),
  ([(106, true), (45, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (183, (40, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (531, (12, true)), (101, (39, false)), (40, (41, true)), (103, (14, false)), (104, (87, false)), (107, (99, false)), (534, (92, true)), (211, (47, false)), (34, (46, true)), (201, (61, false)), (204, (67, false)), (313, (113, false)), (43, (111, true)), (263, (66, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (481, (23, true)), (136, (98, false)), (537, (140, true)), (367, (158, false)), (538, (84, false)), (524, (157, false)), (26, (156, true)), (74, (3, false)), (368, (153, false)), (539, (4, true)), (72, (100, false)), (4, (101, true)), (340, (155, false)), (15, (154, true)), (309, (88, false)), (24, (89, true)), (307, (107, false)), (16, (105, true)), (329, (96, false)), (41, (97, true))], 336)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass41 : prefixOK db41 steps41 = true := by decide +kernel

private def db42 : List Clause := extend db41 steps41

private def steps42 : List Step := [
  ([(72, true), (68, true), (146, true), (139, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (376, (27, false)), (406, (65, false)), (0, (64, true)), (252, (67, false)), (21, (66, true)), (255, (73, false)), (22, (74, true)), (260, (81, false)), (283, (83, false)), (37, (82, true)), (93, (10, false)), (48, (11, true)), (55, (2, false)), (79, (8, false)), (483, (58, true)), (213, (49, false)), (228, (55, false)), (237, (127, false)), (240, (148, false)), (489, (25, true)), (57, (1, false)), (6, (0, true)), (59, (54, false)), (29, (56, true)), (232, (149, false)), (18, (147, true)), (83, (6, false)), (39, (7, true)), (81, (28, false)), (51, (29, true)), (148, (50, false)), (9, (48, true)), (151, (128, false)), (31, (126, true))], 215),
  ([(45, true)], [(371, (42, true)), (89, (9, false)), (191, (123, false)), (197, (150, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (93, (82, false)), (531, (12, true)), (104, (87, false)), (537, (140, true)), (334, (98, false)), (352, (125, false)), (49, (124, true)), (351, (139, false)), (364, (146, false)), (367, (158, false)), (540, (106, true)), (153, (31, false)), (306, (88, false)), (24, (89, true)), (310, (155, false)), (330, (97, false)), (41, (96, true)), (134, (21, false)), (27, (23, true)), (133, (32, false)), (5, (30, true)), (155, (111, false)), (43, (113, true)), (265, (68, false)), (335, (153, false)), (15, (154, true)), (369, (157, false)), (26, (156, true)), (302, (84, false)), (541, (72, true)), (266, (69, false)), (281, (81, false)), (37, (83, true)), (284, (144, false)), (42, (145, true)), (298, (152, false)), (8, (151, true)), (279, (70, false)), (44, (71, true)), (271, (86, false)), (2, (85, true))], 300),
  ([(13, false), (38, true)], [(99, (37, false)), (20, (36, true)), (98, (12, false)), (111, (109, false)), (176, (132, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (294, (79, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (509, (67, false)), (531, (45, true)), (203, (66, false)), (21, (68, true)), (206, (78, false)), (36, (80, true)), (209, (90, false)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (292, (116, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (159, (133, false)), (19, (134, true)), (319, (92, false)), (25, (91, true)), (315, (115, false)), (33, (114, true)), (344, (108, false)), (30, (110, true))], 349),
  ([(96, false), (157, true)], [(134, (21, false)), (329, (105, false)), (332, (138, false)), (335, (153, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (191, (123, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (360, (136, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (27, (23, true)), (93, (82, false)), (133, (32, false)), (139, (125, false)), (49, (124, true)), (351, (139, false)), (10, (140, true)), (367, (158, false)), (26, (156, true)), (74, (3, false)), (542, (45, true)), (200, (60, false)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (208, (47, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (52, (62, true)), (250, (122, false)), (7, (121, true)), (168, (34, false)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (5, (31, true)), (153, (106, false)), (16, (107, true)), (175, (38, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (307, (89, false)), (438, (14, false)), (543, (13, false)), (47, (12, true)), (95, (18, false)), (104, (87, false)), (24, (88, true)), (107, (99, false)), (113, (135, false)), (14, (137, true)), (309, (154, false)), (15, (155, true)), (340, (101, false)), (4, (100, true)), (72, (4, false)), (23, (5, true)), (67, (20, false)), (45, (19, true)), (70, (53, false)), (129, (130, false)), (358, (131, false)), (32, (129, true)), (122, (15, false)), (38, (17, true)), (121, (119, false)), (224, (51, false)), (11, (52, true)), (222, (118, false)), (13, (117, true)), (164, (33, false)), (3, (35, true)), (172, (152, false)), (8, (151, true)), (275, (69, false)), (44, (70, true))], 279)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass42 : prefixOK db42 steps42 = true := by decide +kernel

private def db43 : List Clause := extend db42 steps42

private def steps43 : List Step := [
  ([(99, true), (101, true), (3, true)], [(4, (100, true)), (72, (4, false)), (23, (5, true)), (70, (53, false)), (339, (154, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (183, (40, false)), (294, (79, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (87, (22, false)), (93, (82, false)), (542, (45, true)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (209, (90, false)), (292, (116, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (449, (14, true)), (100, (38, false)), (103, (41, false)), (40, (39, true)), (106, (89, false)), (112, (110, false)), (179, (114, false)), (33, (115, true)), (315, (91, false)), (25, (92, true)), (319, (134, false)), (345, (109, false)), (30, (108, true)), (347, (132, false)), (19, (133, true)), (159, (31, false)), (5, (32, true)), (133, (23, false)), (27, (21, true)), (134, (96, false)), (154, (107, false)), (177, (37, false)), (20, (36, true)), (173, (105, false)), (16, (106, true)), (306, (88, false)), (24, (87, true)), (308, (153, false)), (15, (155, true)), (330, (97, false)), (41, (98, true))], 337),
  ([(155, false), (157, true)], [(310, (89, false)), (340, (101, false)), (370, (158, false)), (26, (156, true)), (74, (3, false)), (371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (294, (79, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (542, (45, true)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (208, (47, false)), (209, (90, false)), (292, (116, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (153, (106, false)), (159, (133, false)), (438, (14, false)), (545, (99, true)), (107, (12, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (24, (87, true)), (111, (109, false)), (305, (105, false)), (16, (107, true)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (319, (92, false)), (25, (91, true)), (315, (115, false)), (33, (114, true)), (344, (108, false)), (30, (110, true))], 349),
  ([(157, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (191, (123, false)), (197, (150, false)), (372, (142, true)), (126, (16, false)), (294, (79, false)), (360, (136, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (542, (45, true)), (200, (60, false)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (208, (47, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (52, (62, true)), (250, (122, false)), (7, (121, true)), (168, (34, false)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (286, (146, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (136, (98, false)), (139, (125, false)), (49, (124, true)), (153, (106, false)), (351, (139, false)), (438, (14, false)), (544, (96, false)), (41, (97, true)), (336, (154, false)), (546, (155, false)), (15, (153, true)), (368, (156, false)), (26, (158, true)), (76, (5, false)), (304, (86, false)), (367, (140, false)), (10, (138, true)), (362, (144, false)), (42, (145, true)), (300, (85, false)), (2, (84, true)), (218, (51, false)), (269, (69, false)), (44, (70, true)), (276, (118, false)), (279, (151, false)), (8, (152, true)), (172, (35, false)), (3, (33, true)), (164, (117, false)), (13, (119, true)), (121, (17, false)), (38, (15, true)), (122, (129, false)), (223, (53, false)), (11, (52, true)), (69, (4, false)), (23, (3, true)), (65, (18, false)), (225, (130, false)), (32, (131, true)), (130, (20, false)), (45, (19, true)), (96, (13, false)), (47, (12, true)), (113, (135, false)), (14, (137, true))], 358),
  ([(99, true)], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (188, (120, false)), (197, (150, false)), (372, (142, true)), (294, (79, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (542, (45, true)), (200, (60, false)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (208, (47, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (243, (61, false)), (52, (62, true)), (250, (122, false)), (7, (121, true)), (168, (34, false)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (153, (106, false)), (438, (14, false)), (547, (157, true)), (75, (4, false)), (303, (85, false)), (449, (53, true)), (220, (86, false)), (2, (84, true)), (223, (119, false)), (269, (69, false)), (44, (70, true)), (276, (118, false)), (13, (117, true)), (164, (33, false)), (3, (35, true)), (172, (152, false)), (8, (151, true))], 279)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass43 : prefixOK db43 steps43 = true := by decide +kernel

private def db44 : List Clause := extend db43 steps43

private def steps44 : List Step := [
  ([], [(371, (42, true)), (89, (9, false)), (185, (63, false)), (372, (142, true)), (294, (79, false)), (483, (58, true)), (234, (112, false)), (495, (11, false)), (48, (10, true)), (93, (82, false)), (542, (45, true)), (203, (66, false)), (206, (78, false)), (36, (80, true)), (208, (47, false)), (209, (90, false)), (292, (116, false)), (493, (67, false)), (21, (68, true)), (253, (65, false)), (0, (64, true)), (255, (73, false)), (262, (83, false)), (37, (81, true)), (265, (113, false)), (43, (111, true)), (155, (30, false)), (281, (72, false)), (22, (74, true)), (268, (71, false)), (481, (23, true)), (133, (32, false)), (5, (31, true)), (153, (106, false)), (159, (133, false)), (438, (14, false)), (547, (157, true)), (369, (154, false)), (548, (99, true)), (107, (12, false)), (47, (13, true)), (99, (37, false)), (105, (88, false)), (111, (109, false)), (338, (153, false)), (15, (155, true)), (310, (89, false)), (24, (87, true)), (305, (105, false)), (16, (107, true)), (175, (38, false)), (20, (36, true)), (176, (132, false)), (19, (134, true)), (319, (92, false)), (25, (91, true)), (315, (115, false)), (33, (114, true)), (344, (108, false)), (30, (110, true))], 349)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass44 : check db44 steps44 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27633

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27633 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 8), (0, 18), (0, 34), (1, 6), (1, 17), (1, 33), (1, 52), (2, 3), (2, 9), (2, 49), (3, 7), (3, 14), (3, 27), (4, 6), (4, 12), (4, 13), (4, 29), (4, 33), (4, 36), (4, 45), (5, 25), (5, 39), (5, 43), (5, 47), (6, 43), (7, 10), (7, 32), (7, 41), (8, 42), (8, 49), (9, 16), (9, 42), (10, 35), (10, 37), (10, 44), (11, 25), (11, 39), (11, 40), (11, 50), (12, 35), (12, 44), (13, 38), (13, 47), (14, 21), (14, 40), (14, 41), (14, 47), (14, 50), (15, 20), (15, 22), (15, 26), (15, 30), (16, 19), (16, 42), (17, 28), (17, 39), (17, 43), (18, 19), (18, 49), (19, 37), (19, 42), (19, 49), (20, 21), (20, 25), (20, 40), (21, 22), (21, 24), (21, 31), (22, 27), (22, 37), (23, 24), (23, 28), (23, 34), (23, 39), (23, 50), (24, 27), (24, 48), (25, 26), (26, 38), (26, 47), (27, 50), (28, 48), (28, 52), (29, 35), (29, 51), (30, 37), (30, 38), (30, 44), (31, 40), (31, 41), (31, 48), (32, 35), (32, 46), (32, 51), (33, 51), (34, 38), (36, 38), (36, 44), (41, 46), (42, 49), (43, 45), (45, 47), (46, 48), (46, 52), (51, 52)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27633.not_colorable [21, 14, 28, 11, 33, 10, 0, 40, 50, 16, 46, 17, 8, 39, 45, 51, 35, 19, 49, 44, 12, 22, 24, 1, 29, 30, 52, 7, 31, 18, 36, 42, 43, 38, 15, 47, 26, 27, 5, 2, 13, 32, 48, 37, 23, 6, 34, 4, 3, 41, 25, 9, 20] _ (14, 47) (by decide) PEqualNP.Outside.L_lib_27633.db0 (PEqualNP.Outside.L_lib_27633.steps0 ++ (PEqualNP.Outside.L_lib_27633.steps1 ++ (PEqualNP.Outside.L_lib_27633.steps2 ++ (PEqualNP.Outside.L_lib_27633.steps3 ++ (PEqualNP.Outside.L_lib_27633.steps4 ++ (PEqualNP.Outside.L_lib_27633.steps5 ++ (PEqualNP.Outside.L_lib_27633.steps6 ++ (PEqualNP.Outside.L_lib_27633.steps7 ++ (PEqualNP.Outside.L_lib_27633.steps8 ++ (PEqualNP.Outside.L_lib_27633.steps9 ++ (PEqualNP.Outside.L_lib_27633.steps10 ++ (PEqualNP.Outside.L_lib_27633.steps11 ++ (PEqualNP.Outside.L_lib_27633.steps12 ++ (PEqualNP.Outside.L_lib_27633.steps13 ++ (PEqualNP.Outside.L_lib_27633.steps14 ++ (PEqualNP.Outside.L_lib_27633.steps15 ++ (PEqualNP.Outside.L_lib_27633.steps16 ++ (PEqualNP.Outside.L_lib_27633.steps17 ++ (PEqualNP.Outside.L_lib_27633.steps18 ++ (PEqualNP.Outside.L_lib_27633.steps19 ++ (PEqualNP.Outside.L_lib_27633.steps20 ++ (PEqualNP.Outside.L_lib_27633.steps21 ++ (PEqualNP.Outside.L_lib_27633.steps22 ++ (PEqualNP.Outside.L_lib_27633.steps23 ++ (PEqualNP.Outside.L_lib_27633.steps24 ++ (PEqualNP.Outside.L_lib_27633.steps25 ++ (PEqualNP.Outside.L_lib_27633.steps26 ++ (PEqualNP.Outside.L_lib_27633.steps27 ++ (PEqualNP.Outside.L_lib_27633.steps28 ++ (PEqualNP.Outside.L_lib_27633.steps29 ++ (PEqualNP.Outside.L_lib_27633.steps30 ++ (PEqualNP.Outside.L_lib_27633.steps31 ++ (PEqualNP.Outside.L_lib_27633.steps32 ++ (PEqualNP.Outside.L_lib_27633.steps33 ++ (PEqualNP.Outside.L_lib_27633.steps34 ++ (PEqualNP.Outside.L_lib_27633.steps35 ++ (PEqualNP.Outside.L_lib_27633.steps36 ++ (PEqualNP.Outside.L_lib_27633.steps37 ++ (PEqualNP.Outside.L_lib_27633.steps38 ++ (PEqualNP.Outside.L_lib_27633.steps39 ++ (PEqualNP.Outside.L_lib_27633.steps40 ++ (PEqualNP.Outside.L_lib_27633.steps41 ++ (PEqualNP.Outside.L_lib_27633.steps42 ++ (PEqualNP.Outside.L_lib_27633.steps43 ++ PEqualNP.Outside.L_lib_27633.steps44)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass0 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass1 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass2 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass3 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass4 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass5 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass6 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass7 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass8 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass9 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass10 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass11 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass12 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass13 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass14 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass15 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass16 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass17 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass18 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass19 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass20 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass21 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass22 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass23 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass24 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass25 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass26 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass27 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass28 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass29 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass30 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass31 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass32 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass33 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass34 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass35 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass36 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass37 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass38 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass39 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass40 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass41 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass42 ?_
  refine PEqualNP.Outside.L_lib_27633.append_checked _ _ _ PEqualNP.Outside.L_lib_27633.pass43 ?_
  exact PEqualNP.Outside.L_lib_27633.pass44
