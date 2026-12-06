import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27582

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
  [(117, true), (118, true), (119, true)],
  [(99, true), (100, true), (101, true)],
  [(42, true), (43, true), (44, true)],
  [(45, true), (46, true), (47, true)],
  [(30, true), (31, true), (32, true)],
  [(138, true), (139, true), (140, true)],
  [(33, true), (34, true), (35, true)],
  [(48, true), (49, true), (50, true)],
  [(93, true), (94, true), (95, true)],
  [(108, true), (109, true), (110, true)],
  [(120, true), (121, true), (122, true)],
  [(126, true), (127, true), (128, true)],
  [(84, true), (85, true), (86, true)],
  [(24, true), (25, true), (26, true)],
  [(0, true), (1, true), (2, true)],
  [(66, true), (67, true), (68, true)],
  [(57, true), (58, true), (59, true)],
  [(36, true), (37, true), (38, true)],
  [(135, true), (136, true), (137, true)],
  [(72, true), (73, true), (74, true)],
  [(63, true), (64, true), (65, true)],
  [(141, true), (142, true), (143, true)],
  [(87, true), (88, true), (89, true)],
  [(114, true), (115, true), (116, true)],
  [(54, true), (55, true), (56, true)],
  [(3, true), (4, true), (5, true)],
  [(105, true), (106, true), (107, true)],
  [(51, true), (52, true), (53, true)],
  [(90, true), (91, true), (92, true)],
  [(21, true), (22, true), (23, true)],
  [(132, true), (133, true), (134, true)],
  [(78, true), (79, true), (80, true)],
  [(81, true), (82, true), (83, true)],
  [(15, true), (16, true), (17, true)],
  [(6, true), (7, true), (8, true)],
  [(39, true), (40, true), (41, true)],
  [(96, true), (97, true), (98, true)],
  [(129, true), (130, true), (131, true)],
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
  [(0, false), (15, false)],
  [(1, false), (16, false)],
  [(2, false), (17, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (63, false)],
  [(1, false), (64, false)],
  [(2, false), (65, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (15, false)],
  [(4, false), (16, false)],
  [(5, false), (17, false)],
  [(3, false), (126, false)],
  [(4, false), (127, false)],
  [(5, false), (128, false)],
  [(6, false), (9, false)],
  [(7, false), (10, false)],
  [(8, false), (11, false)],
  [(6, false), (33, false)],
  [(7, false), (34, false)],
  [(8, false), (35, false)],
  [(6, false), (120, false)],
  [(7, false), (121, false)],
  [(8, false), (122, false)],
  [(6, false), (126, false)],
  [(7, false), (127, false)],
  [(8, false), (128, false)],
  [(9, false), (36, false)],
  [(10, false), (37, false)],
  [(11, false), (38, false)],
  [(9, false), (96, false)],
  [(10, false), (97, false)],
  [(11, false), (98, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (42, false)],
  [(13, false), (43, false)],
  [(14, false), (44, false)],
  [(12, false), (93, false)],
  [(13, false), (94, false)],
  [(14, false), (95, false)],
  [(12, false), (114, false)],
  [(13, false), (115, false)],
  [(14, false), (116, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(15, false), (54, false)],
  [(16, false), (55, false)],
  [(17, false), (56, false)],
  [(15, false), (57, false)],
  [(16, false), (58, false)],
  [(17, false), (59, false)],
  [(15, false), (60, false)],
  [(16, false), (61, false)],
  [(17, false), (62, false)],
  [(15, false), (66, false)],
  [(16, false), (67, false)],
  [(17, false), (68, false)],
  [(15, false), (72, false)],
  [(16, false), (73, false)],
  [(17, false), (74, false)],
  [(15, false), (78, false)],
  [(16, false), (79, false)],
  [(17, false), (80, false)],
  [(15, false), (84, false)],
  [(16, false), (85, false)],
  [(17, false), (86, false)],
  [(15, false), (105, false)],
  [(16, false), (106, false)],
  [(17, false), (107, false)],
  [(15, false), (117, false)],
  [(16, false), (118, false)],
  [(17, false), (119, false)],
  [(15, false), (129, false)],
  [(16, false), (130, false)],
  [(17, false), (131, false)],
  [(18, false), (24, false)],
  [(19, false), (25, false)],
  [(20, false), (26, false)],
  [(18, false), (39, false)],
  [(19, false), (40, false)],
  [(20, false), (41, false)],
  [(18, false), (93, false)],
  [(19, false), (94, false)],
  [(20, false), (95, false)],
  [(18, false), (117, false)],
  [(19, false), (118, false)],
  [(20, false), (119, false)],
  [(21, false), (87, false)],
  [(22, false), (88, false)],
  [(23, false), (89, false)],
  [(21, false), (129, false)],
  [(22, false), (130, false)],
  [(23, false), (131, false)],
  [(21, false), (141, false)],
  [(22, false), (142, false)],
  [(23, false), (143, false)],
  [(24, false), (81, false)],
  [(25, false), (82, false)],
  [(26, false), (83, false)],
  [(24, false), (99, false)],
  [(25, false), (100, false)],
  [(26, false), (101, false)],
  [(27, false), (48, false)],
  [(28, false), (49, false)],
  [(29, false), (50, false)],
  [(27, false), (108, false)],
  [(28, false), (109, false)],
  [(29, false), (110, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(30, false), (51, false)],
  [(31, false), (52, false)],
  [(32, false), (53, false)],
  [(30, false), (93, false)],
  [(31, false), (94, false)],
  [(32, false), (95, false)],
  [(30, false), (96, false)],
  [(31, false), (97, false)],
  [(32, false), (98, false)],
  [(33, false), (51, false)],
  [(34, false), (52, false)],
  [(35, false), (53, false)],
  [(33, false), (96, false)],
  [(34, false), (97, false)],
  [(35, false), (98, false)],
  [(33, false), (102, false)],
  [(34, false), (103, false)],
  [(35, false), (104, false)],
  [(36, false), (81, false)],
  [(37, false), (82, false)],
  [(38, false), (83, false)],
  [(39, false), (87, false)],
  [(40, false), (88, false)],
  [(41, false), (89, false)],
  [(39, false), (123, false)],
  [(40, false), (124, false)],
  [(41, false), (125, false)],
  [(42, false), (57, false)],
  [(43, false), (58, false)],
  [(44, false), (59, false)],
  [(42, false), (72, false)],
  [(43, false), (73, false)],
  [(44, false), (74, false)],
  [(45, false), (69, false)],
  [(46, false), (70, false)],
  [(47, false), (71, false)],
  [(45, false), (105, false)],
  [(46, false), (106, false)],
  [(47, false), (107, false)],
  [(45, false), (135, false)],
  [(46, false), (136, false)],
  [(47, false), (137, false)],
  [(48, false), (78, false)],
  [(49, false), (79, false)],
  [(50, false), (80, false)],
  [(48, false), (90, false)],
  [(49, false), (91, false)],
  [(50, false), (92, false)],
  [(48, false), (138, false)],
  [(49, false), (139, false)],
  [(50, false), (140, false)],
  [(51, false), (54, false)],
  [(52, false), (55, false)],
  [(53, false), (56, false)],
  [(51, false), (72, false)],
  [(52, false), (73, false)],
  [(53, false), (74, false)],
  [(54, false), (102, false)],
  [(55, false), (103, false)],
  [(56, false), (104, false)],
  [(57, false), (114, false)],
  [(58, false), (115, false)],
  [(59, false), (116, false)],
  [(60, false), (63, false)],
  [(61, false), (64, false)],
  [(62, false), (65, false)],
  [(60, false), (126, false)],
  [(61, false), (127, false)],
  [(62, false), (128, false)],
  [(63, false), (75, false)],
  [(64, false), (76, false)],
  [(65, false), (77, false)],
  [(63, false), (141, false)],
  [(64, false), (142, false)],
  [(65, false), (143, false)],
  [(66, false), (102, false)],
  [(67, false), (103, false)],
  [(68, false), (104, false)],
  [(66, false), (108, false)],
  [(67, false), (109, false)],
  [(68, false), (110, false)],
  [(69, false), (99, false)],
  [(70, false), (100, false)],
  [(71, false), (101, false)],
  [(69, false), (111, false)],
  [(70, false), (112, false)],
  [(71, false), (113, false)],
  [(75, false), (90, false)],
  [(76, false), (91, false)],
  [(77, false), (92, false)],
  [(75, false), (120, false)],
  [(76, false), (121, false)],
  [(77, false), (122, false)],
  [(75, false), (126, false)],
  [(76, false), (127, false)],
  [(77, false), (128, false)],
  [(78, false), (123, false)],
  [(79, false), (124, false)],
  [(80, false), (125, false)],
  [(81, false), (93, false)],
  [(82, false), (94, false)],
  [(83, false), (95, false)],
  [(81, false), (96, false)],
  [(82, false), (97, false)],
  [(83, false), (98, false)],
  [(84, false), (99, false)],
  [(85, false), (100, false)],
  [(86, false), (101, false)],
  [(84, false), (135, false)],
  [(85, false), (136, false)],
  [(86, false), (137, false)],
  [(87, false), (114, false)],
  [(88, false), (115, false)],
  [(89, false), (116, false)],
  [(87, false), (138, false)],
  [(88, false), (139, false)],
  [(89, false), (140, false)],
  [(90, false), (108, false)],
  [(91, false), (109, false)],
  [(92, false), (110, false)],
  [(90, false), (141, false)],
  [(91, false), (142, false)],
  [(92, false), (143, false)],
  [(99, false), (105, false)],
  [(100, false), (106, false)],
  [(101, false), (107, false)],
  [(99, false), (111, false)],
  [(100, false), (112, false)],
  [(101, false), (113, false)],
  [(99, false), (132, false)],
  [(100, false), (133, false)],
  [(101, false), (134, false)],
  [(102, false), (120, false)],
  [(103, false), (121, false)],
  [(104, false), (122, false)],
  [(105, false), (132, false)],
  [(106, false), (133, false)],
  [(107, false), (134, false)],
  [(108, false), (120, false)],
  [(109, false), (121, false)],
  [(110, false), (122, false)],
  [(111, false), (132, false)],
  [(112, false), (133, false)],
  [(113, false), (134, false)],
  [(114, false), (129, false)],
  [(115, false), (130, false)],
  [(116, false), (131, false)],
  [(117, false), (123, false)],
  [(118, false), (124, false)],
  [(119, false), (125, false)],
  [(123, false), (138, false)],
  [(124, false), (139, false)],
  [(125, false), (140, false)],
  [(132, false), (135, false)],
  [(133, false), (136, false)],
  [(134, false), (137, false)],
  [(138, false), (141, false)],
  [(139, false), (142, false)],
  [(140, false), (143, false)],
  [(15, true)],
  [(106, true)]
]

private def steps0 : List Step := [
  ([(132, false)], [(297, (99, false)), (309, (111, false)), (321, (135, false)), (327, (15, true)), (120, (84, false)), (328, (106, true)), (205, (46, false)), (292, (100, false)), (1, (101, true)), (251, (71, false)), (275, (86, false)), (12, (85, true)), (277, (136, false)), (18, (137, true)), (209, (47, false)), (3, (45, true)), (201, (69, false)), (39, (70, true)), (253, (112, false)), (38, (113, true))], 296),
  ([(90, false), (49, true), (110, true)], [(213, (48, false)), (7, (50, true)), (161, (29, false)), (285, (108, false)), (9, (109, true)), (163, (28, false)), (46, (27, true)), (96, (15, false))], 327),
  ([(64, false), (127, true), (77, true)], [(232, (61, false)), (238, (76, false)), (45, (75, true)), (261, (126, false)), (11, (128, true)), (236, (62, false)), (47, (60, true)), (108, (15, false))], 327),
  ([(75, false), (64, true), (88, true), (23, true), (124, true)], [(237, (63, false)), (20, (65, true)), (56, (2, false)), (242, (143, false)), (255, (90, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (29, (21, true)), (117, (78, false)), (144, (87, false)), (22, (89, true)), (150, (141, false)), (21, (142, true)), (284, (140, false)), (289, (91, false)), (28, (92, true)), (215, (50, false)), (325, (139, false)), (5, (138, true)), (216, (48, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (266, (125, false)), (44, (123, true))], 318)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(140, false), (64, true), (23, true), (88, true)], [(284, (89, false)), (22, (87, true)), (144, (21, false)), (29, (22, true)), (52, (1, false)), (151, (142, false)), (326, (143, false)), (21, (141, true)), (240, (63, false)), (20, (65, true)), (56, (2, false)), (14, (0, true)), (48, (15, false))], 327),
  ([(138, false), (91, true), (110, true), (124, true)], [(216, (48, false)), (318, (123, false)), (44, (125, true)), (266, (80, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (31, (79, true)), (211, (49, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (108, true)), (215, (92, false)), (28, (90, true))], 285),
  ([(7, false), (124, true), (23, true), (88, true), (120, true)], [(73, (121, false)), (10, (122, true)), (76, (127, false)), (260, (77, false)), (308, (110, false)), (327, (15, true)), (48, (0, false)), (331, (64, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (333, (140, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (330, (90, false)), (28, (92, true)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(141, false), (64, true), (23, true)], [(150, (21, false)), (29, (22, true)), (52, (1, false)), (240, (63, false)), (20, (65, true)), (56, (2, false)), (14, (0, true)), (48, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(8, false), (82, true), (31, true), (53, true), (33, true)], [(68, (11, false)), (71, (35, false)), (6, (34, true)), (178, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (176, (98, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (270, (81, false)), (32, (83, true)), (188, (38, false)), (17, (36, true)), (99, (15, false))], 327),
  ([(98, false), (53, true), (33, true), (31, true)], [(176, (32, false)), (4, (30, true)), (168, (51, false)), (27, (52, true)), (178, (34, false)), (6, (35, true))], 182),
  ([(34, false), (128, true), (93, true), (31, true), (53, true), (33, true)], [(70, (7, false)), (178, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (176, (98, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (268, (82, false)), (270, (81, false)), (32, (83, true)), (188, (38, false)), (327, (15, true)), (60, (3, false)), (99, (36, false)), (17, (37, true)), (79, (10, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true)), (68, (8, false)), (34, (6, true))], 75),
  ([(10, false), (31, true), (93, true), (98, true)], [(79, (37, false)), (82, (97, false)), (36, (96, true)), (174, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (268, (82, false)), (270, (81, false)), (32, (83, true)), (188, (38, false)), (17, (36, true)), (99, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(7, false), (88, true), (23, true), (39, true), (120, true)], [(73, (121, false)), (10, (122, true)), (76, (127, false)), (260, (77, false)), (327, (15, true)), (48, (0, false)), (117, (78, false)), (331, (64, false)), (333, (140, false)), (335, (124, true)), (193, (40, false)), (35, (41, true)), (191, (89, false)), (22, (87, true)), (144, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true)), (151, (142, false)), (237, (75, false)), (45, (76, true)), (240, (141, false)), (21, (143, true)), (256, (91, false)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (282, (138, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true))], 290),
  ([(138, false), (77, true), (120, true), (88, true), (23, true), (64, true), (39, true)], [(216, (48, false)), (282, (87, false)), (22, (89, true)), (191, (41, false)), (35, (40, true)), (193, (124, false)), (318, (123, false)), (44, (125, true)), (266, (80, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (31, (79, true)), (211, (49, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (215, (92, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (28, (90, true)), (259, (121, false)), (10, (122, true)), (285, (108, false)), (9, (110, true))], 308),
  ([(77, true), (64, true), (88, true), (23, true), (120, true), (39, true)], [(327, (15, true)), (96, (27, false)), (333, (140, false)), (336, (141, false)), (342, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (242, (65, false)), (20, (63, true)), (237, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (285, (108, false)), (9, (110, true))], 308),
  ([(128, true), (7, true), (33, true), (93, true), (31, true), (53, true)], [(327, (15, true)), (60, (3, false)), (99, (36, false)), (338, (98, false)), (339, (34, false)), (6, (35, true)), (71, (8, false)), (34, (6, true)), (66, (9, false)), (75, (126, false)), (11, (127, true)), (64, (4, false)), (25, (5, true)), (59, (11, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (82, (97, false)), (36, (96, true)), (174, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (188, (83, false)), (268, (82, false)), (32, (81, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(74, false), (120, true), (39, true), (33, true), (93, true), (114, true), (42, true)], [(200, (44, false)), (2, (43, true)), (166, (31, false)), (196, (58, false)), (224, (53, false)), (327, (15, true)), (96, (27, false)), (105, (57, false)), (16, (59, true)), (108, (60, false)), (129, (129, false)), (230, (116, false)), (23, (115, true)), (280, (88, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (341, (7, false)), (344, (128, true)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (333, (140, false)), (336, (141, false)), (342, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (242, (65, false)), (20, (63, true)), (237, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (285, (108, false)), (9, (110, true))], 308),
  ([(64, false), (120, true), (39, true), (89, true), (22, true)], [(55, (1, false)), (238, (76, false)), (241, (142, false)), (327, (15, true)), (48, (0, false)), (14, (2, true)), (53, (23, false)), (29, (21, true)), (96, (27, false)), (117, (78, false)), (144, (87, false)), (22, (88, true)), (150, (141, false)), (21, (143, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (290, (92, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (214, (91, false)), (28, (90, true)), (255, (75, false)), (45, (77, true)), (260, (122, false)), (10, (121, true)), (285, (108, false)), (9, (109, true))], 307),
  ([(91, false), (125, true), (139, true), (141, true)], [(214, (49, false)), (289, (142, false)), (21, (143, true)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (78, true)), (117, (15, false))], 327),
  ([(77, false), (110, true), (120, true), (91, true)], [(257, (92, false)), (28, (90, true)), (260, (122, false)), (10, (121, true)), (285, (108, false)), (9, (109, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(30, false), (98, true), (33, true), (52, true)], [(168, (51, false)), (27, (53, true)), (174, (96, false)), (36, (97, true)), (179, (35, false)), (6, (34, true))], 181),
  ([(11, false), (32, true), (93, true), (33, true), (52, true)], [(80, (38, false)), (83, (98, false)), (327, (15, true)), (99, (36, false)), (17, (37, true)), (187, (82, false)), (349, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (36, (96, true)), (269, (83, false)), (32, (81, true))], 270),
  ([(75, false), (128, true), (64, true)], [(237, (63, false)), (20, (65, true)), (233, (62, false)), (261, (126, false)), (11, (127, true)), (235, (61, false)), (47, (60, true)), (108, (15, false))], 327),
  ([(76, false), (7, true), (128, true), (120, true)], [(259, (121, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true))], 262)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(138, false), (124, true), (39, true), (89, true)], [(282, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (44, (123, true))], 318),
  ([(139, false), (141, true), (22, true), (89, true)], [(283, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (152, (143, false)), (21, (142, true))], 325),
  ([(140, false), (77, false), (120, true), (139, true), (141, true)], [(218, (50, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (307, (109, false)), (326, (143, false)), (21, (142, true)), (289, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (160, (28, false)), (285, (108, false)), (9, (110, true)), (164, (29, false)), (46, (27, true)), (96, (15, false))], 327),
  ([(77, false), (120, true), (39, true), (89, true), (22, true)], [(239, (65, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (307, (109, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (346, (64, false)), (20, (63, true)), (240, (141, false)), (354, (139, false)), (355, (140, false)), (5, (138, true)), (216, (48, false)), (282, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (108, true)), (214, (91, false)), (28, (90, true))], 285)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(7, false), (32, true), (33, true), (52, true), (11, true)], [(67, (10, false)), (43, (9, true)), (70, (34, false)), (6, (35, true)), (81, (96, false)), (179, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (175, (97, false)), (36, (98, true))], 182),
  ([(128, false), (11, true), (7, true)], [(65, (5, false)), (77, (8, false)), (34, (6, true)), (66, (9, false)), (43, (10, true)), (58, (4, false)), (25, (3, true)), (60, (15, false))], 327),
  ([(102, false), (39, true), (93, true), (114, true), (42, true)], [(183, (33, false)), (300, (120, false)), (327, (15, true)), (105, (57, false)), (114, (72, false)), (129, (129, false)), (345, (74, false)), (19, (73, true)), (199, (43, false)), (2, (44, true)), (167, (32, false)), (197, (59, false)), (16, (58, true)), (223, (52, false)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (346, (64, false)), (350, (11, false)), (356, (77, false)), (357, (7, false)), (358, (128, false)), (351, (75, false)), (45, (76, true)), (259, (121, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true))], 262),
  ([(74, false), (52, true), (39, true), (120, true), (93, true), (114, true), (42, true)], [(200, (44, false)), (2, (43, true)), (166, (31, false)), (196, (58, false)), (224, (53, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (176, (98, false)), (177, (33, false)), (268, (82, false)), (327, (15, true)), (60, (3, false)), (96, (27, false)), (105, (57, false)), (16, (59, true)), (108, (60, false)), (129, (129, false)), (230, (116, false)), (23, (115, true)), (280, (88, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (337, (8, false)), (340, (10, false)), (341, (7, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (75, (126, false)), (11, (128, true)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (333, (140, false)), (336, (141, false)), (342, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (242, (65, false)), (20, (63, true)), (237, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (285, (108, false)), (9, (110, true))], 308)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(120, true), (77, false), (39, true), (114, true), (42, true), (93, true)], [(239, (65, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (301, (103, false)), (307, (109, false)), (327, (15, true)), (96, (27, false)), (102, (54, false)), (105, (57, false)), (114, (72, false)), (117, (78, false)), (129, (129, false)), (359, (102, false)), (41, (104, true)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (360, (74, false)), (19, (73, true)), (199, (43, false)), (2, (44, true)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (346, (64, false)), (20, (63, true)), (240, (141, false)), (354, (139, false)), (355, (140, false)), (5, (138, true)), (216, (48, false)), (282, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (108, true)), (214, (91, false)), (28, (90, true))], 285),
  ([(90, false), (49, true), (89, true), (22, true), (39, true)], [(213, (48, false)), (7, (50, true)), (212, (80, false)), (218, (140, false)), (288, (141, false)), (327, (15, true)), (117, (78, false)), (31, (79, true)), (265, (124, false)), (353, (138, false)), (5, (139, true)), (283, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (152, (143, false)), (21, (142, true))], 325),
  ([(141, true), (139, true), (89, true), (39, true), (91, false)], [(214, (49, false)), (289, (142, false)), (21, (143, true)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (282, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (78, true)), (117, (15, false))], 327),
  ([(141, false), (22, true), (65, true)], [(150, (21, false)), (29, (23, true)), (53, (2, false)), (240, (63, false)), (20, (64, true)), (55, (1, false)), (14, (0, true)), (48, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(44, false), (52, true), (6, true), (93, true), (102, true), (108, true), (39, true), (92, true), (65, true), (114, true)], [(167, (32, false)), (197, (59, false)), (327, (15, true)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (105, (57, false)), (16, (58, true)), (111, (66, false)), (129, (129, false)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (364, (141, false)), (354, (139, false)), (363, (91, false)), (28, (90, true)), (362, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (34, (7, true)), (67, (10, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (269, (83, false)), (32, (81, true))], 270),
  ([(89, false), (91, true), (110, true), (139, true), (39, true)], [(191, (41, false)), (35, (40, true)), (193, (124, false)), (284, (140, false)), (5, (138, true)), (216, (48, false)), (318, (123, false)), (44, (125, true)), (266, (80, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (31, (79, true)), (211, (49, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (108, true)), (215, (92, false)), (28, (90, true))], 285),
  ([(52, true), (92, true), (39, true), (108, true), (93, true), (128, true), (114, true), (42, true), (6, true), (65, true)], [(327, (15, true)), (96, (27, false)), (105, (57, false)), (111, (66, false)), (114, (72, false)), (129, (129, false)), (359, (102, false)), (365, (44, false)), (2, (43, true)), (166, (31, false)), (196, (58, false)), (16, (59, true)), (199, (73, false)), (19, (74, true)), (224, (53, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (177, (33, false)), (230, (116, false)), (23, (115, true)), (268, (82, false)), (280, (88, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (337, (8, false)), (34, (7, true)), (70, (34, false)), (6, (35, true)), (185, (104, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (217, (139, false)), (288, (141, false)), (366, (89, false)), (22, (87, true)), (144, (21, false)), (29, (22, true)), (151, (142, false)), (21, (143, true)), (282, (138, false)), (5, (140, true))], 326),
  ([(77, false), (39, true), (114, true), (42, true), (93, true)], [(239, (65, false)), (257, (92, false)), (263, (128, false)), (327, (15, true)), (96, (27, false)), (102, (54, false)), (105, (57, false)), (111, (66, false)), (114, (72, false)), (129, (129, false)), (359, (102, false)), (361, (120, true)), (72, (6, false)), (306, (108, false)), (367, (52, true)), (220, (55, false)), (24, (56, true)), (223, (73, false)), (19, (74, true)), (200, (44, false)), (2, (43, true)), (196, (58, false)), (16, (59, true)), (227, (104, false)), (41, (103, true)), (230, (116, false)), (23, (115, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (280, (88, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (217, (139, false)), (288, (141, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (366, (89, false)), (22, (87, true)), (144, (21, false)), (29, (22, true)), (151, (142, false)), (21, (143, true)), (282, (138, false)), (5, (140, true))], 326)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(22, false), (141, true), (139, true), (89, true)], [(145, (88, false)), (22, (87, true)), (151, (142, false)), (21, (143, true)), (282, (138, false)), (5, (140, true))], 326),
  ([(143, false), (44, false), (93, true), (102, true), (39, true), (114, true), (77, true), (91, true)], [(152, (23, false)), (167, (32, false)), (197, (59, false)), (200, (74, false)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (255, (75, false)), (45, (76, true)), (262, (127, false)), (285, (108, false)), (326, (140, false)), (327, (15, true)), (60, (3, false)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (105, (57, false)), (16, (58, true)), (111, (66, false)), (114, (72, false)), (19, (73, true)), (117, (78, false)), (129, (129, false)), (223, (52, false)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (5, (138, true)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (269, (83, false)), (270, (81, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (43, (10, true)), (58, (4, false)), (25, (5, true)), (65, (128, false)), (11, (126, true)), (67, (7, false)), (34, (6, true))], 75),
  ([(120, false), (7, true), (52, true), (110, true)], [(72, (6, false)), (34, (8, true)), (71, (35, false)), (300, (102, false)), (306, (108, false)), (9, (109, true)), (247, (67, false)), (327, (15, true)), (102, (54, false)), (111, (66, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (6, (33, true)), (177, (51, false)), (27, (53, true)), (221, (56, false)), (24, (55, true))], 226),
  ([(128, true), (7, true), (77, true), (120, true), (64, true)], [(351, (75, false)), (45, (76, true)), (259, (121, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true))], 262)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(7, true), (32, true), (93, true), (52, true), (77, true), (64, true), (110, true)], [(327, (15, true)), (60, (3, false)), (99, (36, false)), (371, (120, false)), (372, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (77, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (80, (38, false)), (17, (37, true)), (83, (98, false)), (187, (82, false)), (349, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (36, (96, true)), (269, (83, false)), (32, (81, true))], 270),
  ([(104, false), (121, true), (110, true)], [(245, (68, false)), (302, (122, false)), (10, (120, true)), (306, (108, false)), (9, (109, true)), (247, (67, false)), (15, (66, true)), (111, (15, false))], 327),
  ([(44, false), (141, true), (102, true), (110, true), (77, true), (93, true), (39, true), (114, true), (91, true)], [(167, (32, false)), (200, (74, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (114, (72, false)), (19, (73, true)), (223, (52, false)), (370, (143, false)), (21, (142, true)), (241, (64, false)), (373, (7, true)), (67, (10, false)), (70, (34, false)), (73, (121, false)), (374, (104, false)), (41, (103, true)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (269, (83, false)), (32, (81, true))], 270),
  ([(141, true), (110, true), (42, true), (114, true), (93, true), (39, true), (91, true), (139, true)], [(327, (15, true)), (105, (57, false)), (129, (129, false)), (359, (102, false)), (366, (89, false)), (368, (77, false)), (369, (22, false)), (375, (44, false)), (2, (43, true)), (196, (58, false)), (16, (59, true)), (230, (116, false)), (23, (115, true)), (280, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (149, (131, false)), (37, (130, true))], 313)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(7, false), (53, true), (11, true), (42, true), (114, true), (141, false), (77, true)], [(67, (10, false)), (43, (9, true)), (70, (34, false)), (76, (127, false)), (81, (96, false)), (150, (21, false)), (240, (63, false)), (327, (15, true)), (48, (0, false)), (105, (57, false)), (114, (72, false)), (129, (129, false)), (331, (64, false)), (20, (65, true)), (56, (2, false)), (14, (1, true)), (52, (22, false)), (29, (23, true)), (149, (131, false)), (37, (130, true)), (313, (115, false)), (23, (116, true)), (230, (59, false)), (16, (58, true)), (196, (43, false)), (2, (44, true)), (167, (32, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (175, (97, false)), (36, (98, true)), (177, (33, false)), (6, (35, true))], 182),
  ([(33, false), (121, true), (141, false), (42, true), (77, true), (114, true), (53, true), (7, true)], [(69, (6, false)), (34, (8, true)), (74, (122, false)), (10, (120, true)), (150, (21, false)), (177, (51, false)), (27, (52, true)), (223, (73, false)), (240, (63, false)), (258, (75, false)), (45, (76, true)), (238, (64, false)), (20, (65, true)), (56, (2, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (29, (23, true)), (105, (57, false)), (114, (72, false)), (19, (74, true)), (129, (129, false)), (149, (131, false)), (37, (130, true)), (200, (44, false)), (2, (43, true)), (196, (58, false)), (16, (59, true)), (230, (116, false)), (23, (115, true))], 313),
  ([(103, false), (11, true), (39, true), (89, true), (110, true), (42, true), (93, true), (141, false), (114, true)], [(150, (21, false)), (184, (34, false)), (226, (55, false)), (240, (63, false)), (301, (121, false)), (327, (15, true)), (48, (0, false)), (99, (36, false)), (102, (54, false)), (24, (56, true)), (105, (57, false)), (108, (60, false)), (129, (129, false)), (221, (53, false)), (368, (77, false)), (377, (7, false)), (358, (128, false)), (378, (33, false)), (6, (35, true)), (71, (8, false)), (34, (6, true)), (66, (9, false)), (43, (10, true)), (75, (126, false)), (11, (127, true)), (79, (37, false)), (17, (38, true)), (82, (97, false)), (182, (98, false)), (36, (96, true)), (174, (30, false)), (188, (83, false)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (22, true)), (148, (130, false)), (37, (131, true)), (270, (81, false)), (32, (82, true)), (268, (94, false)), (8, (95, true)), (173, (32, false)), (4, (31, true)), (166, (43, false)), (2, (44, true)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true))], 314),
  ([(11, true), (89, true), (42, true), (39, true), (114, true), (93, true), (110, true), (141, false)], [(150, (21, false)), (240, (63, false)), (327, (15, true)), (48, (0, false)), (99, (36, false)), (102, (54, false)), (105, (57, false)), (108, (60, false)), (111, (66, false)), (114, (72, false)), (129, (129, false)), (359, (102, false)), (368, (77, false)), (379, (103, false)), (41, (104, true)), (185, (35, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (302, (122, false)), (306, (120, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (45, (75, true)), (261, (126, false)), (358, (128, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (22, true)), (148, (130, false)), (37, (131, true)), (314, (116, false)), (23, (115, true)), (229, (58, false)), (16, (59, true)), (197, (44, false)), (2, (43, true)), (166, (31, false)), (199, (73, false)), (19, (74, true)), (224, (53, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (176, (98, false)), (177, (33, false)), (6, (34, true)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (188, (83, false)), (268, (82, false)), (32, (81, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(49, false), (93, true), (42, true), (114, true), (39, true)], [(160, (28, false)), (214, (91, false)), (217, (139, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (96, (27, false)), (46, (29, true)), (102, (54, false)), (105, (57, false)), (111, (66, false)), (114, (72, false)), (129, (129, false)), (164, (110, false)), (359, (102, false)), (366, (89, false)), (368, (77, false)), (376, (141, true)), (150, (21, false)), (240, (63, false)), (380, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (68, (8, false)), (331, (64, false)), (20, (65, true)), (56, (2, false)), (14, (1, true)), (52, (22, false)), (29, (23, true)), (149, (131, false)), (37, (130, true)), (313, (115, false)), (23, (116, true)), (230, (59, false)), (16, (58, true)), (196, (43, false)), (2, (44, true)), (167, (32, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (350, (33, true)), (69, (6, false)), (34, (7, true)), (73, (121, false)), (177, (51, false)), (27, (53, true)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (302, (122, false)), (10, (120, true))], 306),
  ([(122, false), (141, false), (93, true), (32, true), (42, true), (39, true), (114, true), (89, true), (52, true)], [(74, (8, false)), (150, (21, false)), (240, (63, false)), (302, (104, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (99, (36, false)), (102, (54, false)), (105, (57, false)), (108, (60, false)), (129, (129, false)), (359, (102, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (166, (43, false)), (2, (44, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true)), (269, (83, false)), (270, (81, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (43, (10, true)), (58, (4, false)), (25, (5, true)), (65, (128, false)), (67, (7, false)), (34, (6, true)), (75, (126, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (22, true)), (148, (130, false)), (37, (131, true))], 314),
  ([(141, false), (121, true), (93, true), (32, true), (52, true), (42, true), (39, true), (114, true), (89, true)], [(288, (90, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (359, (102, false)), (368, (77, false)), (382, (122, false)), (10, (120, true)), (72, (6, false)), (258, (75, false)), (45, (76, true)), (256, (91, false)), (28, (92, true)), (287, (110, false)), (306, (108, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (34, (7, true)), (67, (10, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (269, (83, false)), (32, (81, true))], 270),
  ([(141, true), (44, false), (102, true), (77, true), (93, true), (39, true), (114, true), (90, true), (143, true)], [(21, (142, true)), (167, (32, false)), (200, (74, false)), (241, (64, false)), (289, (91, false)), (28, (92, true)), (287, (110, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (114, (72, false)), (19, (73, true)), (223, (52, false)), (373, (7, true)), (67, (10, false)), (70, (34, false)), (73, (121, false)), (374, (104, false)), (41, (103, true)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (269, (83, false)), (32, (81, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(23, false), (64, true), (93, true), (42, true), (39, true), (114, true)], [(53, (2, false)), (146, (89, false)), (149, (131, false)), (152, (143, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (60, (3, false)), (99, (36, false)), (105, (57, false)), (108, (60, false)), (114, (72, false)), (129, (129, false)), (37, (130, true)), (313, (115, false)), (23, (116, true)), (230, (59, false)), (16, (58, true)), (196, (43, false)), (2, (44, true)), (167, (32, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (359, (102, false)), (368, (77, false)), (381, (49, false)), (362, (90, false)), (384, (141, true)), (240, (63, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (383, (121, true)), (73, (7, false)), (259, (76, false)), (45, (75, true)), (261, (126, false)), (11, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (77, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (80, (38, false)), (17, (37, true)), (83, (98, false)), (187, (82, false)), (301, (103, false)), (41, (104, true)), (185, (35, false)), (6, (34, true)), (181, (97, false)), (36, (96, true)), (174, (30, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (269, (83, false)), (32, (81, true))], 270),
  ([(52, true), (6, true), (93, true), (114, true), (141, true), (39, true), (121, true), (42, true), (51, true)], [(27, (53, true)), (221, (56, false)), (224, (74, false)), (327, (15, true)), (96, (27, false)), (102, (54, false)), (24, (55, true)), (105, (57, false)), (111, (66, false)), (114, (72, false)), (19, (73, true)), (117, (78, false)), (129, (129, false)), (199, (43, false)), (2, (44, true)), (197, (59, false)), (16, (58, true)), (226, (103, false)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (354, (139, false)), (359, (102, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (302, (122, false)), (10, (120, true)), (306, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (362, (90, false)), (28, (91, true)), (289, (142, false)), (21, (143, true)), (152, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(52, false), (64, true), (114, true), (93, true), (39, true), (42, true)], [(220, (55, false)), (223, (73, false)), (327, (15, true)), (96, (27, false)), (102, (54, false)), (24, (56, true)), (105, (57, false)), (111, (66, false)), (114, (72, false)), (19, (74, true)), (129, (129, false)), (200, (44, false)), (2, (43, true)), (196, (58, false)), (16, (59, true)), (227, (104, false)), (230, (116, false)), (23, (115, true)), (280, (88, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (336, (141, false)), (359, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (368, (77, false)), (343, (120, true)), (258, (75, false)), (45, (76, true)), (256, (91, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (376, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (290, (143, false)), (21, (142, true))], 325),
  ([(91, false), (64, true), (141, true), (77, true)], [(256, (76, false)), (45, (75, true)), (237, (63, false)), (20, (65, true)), (242, (143, false)), (21, (142, true))], 289)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(90, true), (141, true), (114, true), (93, true), (39, true), (42, true), (91, true)], [(28, (92, true)), (257, (77, false)), (287, (110, false)), (290, (143, false)), (21, (142, true)), (151, (22, false)), (325, (139, false)), (327, (15, true)), (105, (57, false)), (129, (129, false)), (359, (102, false)), (366, (89, false)), (375, (44, false)), (2, (43, true)), (196, (58, false)), (16, (59, true)), (230, (116, false)), (23, (115, true)), (280, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (149, (131, false)), (37, (130, true))], 313),
  ([(64, true), (93, true), (42, true), (114, true), (39, true)], [(327, (15, true)), (48, (0, false)), (96, (27, false)), (99, (36, false)), (105, (57, false)), (111, (66, false)), (117, (78, false)), (359, (102, false)), (368, (77, false)), (381, (49, false)), (385, (23, false)), (336, (141, false)), (387, (52, false)), (388, (91, false)), (389, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (212, (80, false)), (31, (79, true)), (215, (92, false)), (218, (140, false)), (255, (75, false)), (45, (76, true)), (259, (121, false)), (265, (124, false)), (285, (108, false)), (9, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (41, (104, true)), (185, (35, false)), (302, (122, false)), (10, (120, true)), (72, (6, false)), (386, (51, true)), (168, (30, false)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (68, (11, false)), (77, (128, false)), (181, (97, false)), (367, (65, true)), (56, (2, false)), (14, (1, true)), (52, (22, false)), (29, (21, true)), (144, (87, false)), (242, (143, false)), (21, (142, true)), (325, (139, false)), (5, (138, true)), (318, (123, false)), (44, (125, true)), (194, (41, false)), (35, (40, true)), (190, (88, false)), (22, (89, true)), (281, (116, false)), (23, (115, true)), (229, (58, false)), (16, (59, true)), (197, (44, false)), (2, (43, true)), (166, (31, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (176, (98, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (188, (83, false)), (268, (82, false)), (32, (81, true))], 270),
  ([(74, false), (39, true), (93, true), (114, true), (42, true)], [(200, (44, false)), (2, (43, true)), (166, (31, false)), (224, (53, false)), (327, (15, true)), (102, (54, false)), (108, (60, false)), (359, (102, false)), (368, (77, false)), (390, (64, true)), (232, (61, false)), (47, (62, true)), (236, (128, false)), (238, (76, false)), (45, (75, true)), (258, (120, false)), (261, (126, false)), (11, (127, true)), (76, (7, false)), (344, (33, true)), (69, (6, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (177, (51, false)), (27, (52, true)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true))], 301),
  ([(12, false)], [(84, (39, false)), (87, (42, false)), (90, (93, false)), (93, (114, false)), (327, (15, true)), (48, (0, false)), (105, (57, false)), (114, (72, false)), (117, (78, false)), (129, (129, false)), (381, (49, false)), (390, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (241, (142, false)), (391, (74, false)), (19, (73, true)), (199, (43, false)), (2, (44, true)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (150, (141, false)), (21, (143, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(42, true), (93, true), (114, true), (39, true)], [(327, (15, true)), (48, (0, false)), (105, (57, false)), (114, (72, false)), (117, (78, false)), (129, (129, false)), (381, (49, false)), (390, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (241, (142, false)), (391, (74, false)), (19, (73, true)), (199, (43, false)), (2, (44, true)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (150, (141, false)), (21, (143, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(64, false), (77, true), (31, true), (93, true), (53, true)], [(232, (61, false)), (238, (76, false)), (45, (75, true)), (258, (120, false)), (261, (126, false)), (327, (15, true)), (102, (54, false)), (108, (60, false)), (47, (62, true)), (236, (128, false)), (11, (127, true)), (76, (7, false)), (344, (33, true)), (69, (6, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true))], 301),
  ([(110, true), (140, true), (124, true), (91, true), (90, false)], [(213, (48, false)), (285, (108, false)), (9, (109, true)), (163, (28, false)), (327, (15, true)), (96, (27, false)), (46, (29, true)), (117, (78, false)), (161, (50, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (217, (139, false)), (5, (138, true)), (266, (125, false)), (44, (123, true))], 318),
  ([(77, true), (82, true), (53, true), (31, true), (124, true), (142, true), (88, true), (23, true), (39, true), (93, true)], [(327, (15, true)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (394, (64, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (333, (140, false)), (336, (141, false)), (21, (143, true)), (290, (92, false)), (28, (90, true)), (343, (120, true)), (72, (6, false)), (300, (102, false)), (395, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (41, (104, true)), (185, (35, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (176, (98, false)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (68, (11, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (188, (83, false)), (32, (81, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(104, false), (31, true), (93, true), (53, true), (128, true)], [(185, (35, false)), (227, (56, false)), (327, (15, true)), (60, (3, false)), (99, (36, false)), (102, (54, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (176, (98, false)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (268, (82, false)), (270, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true)), (68, (8, false)), (34, (6, true))], 75),
  ([(120, false), (142, true), (124, true), (92, true), (104, true)], [(300, (102, false)), (41, (103, true)), (244, (67, false)), (306, (108, false)), (327, (15, true)), (96, (27, false)), (111, (66, false)), (15, (68, true)), (117, (78, false)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (217, (139, false)), (266, (125, false)), (44, (123, true)), (288, (141, false)), (21, (143, true)), (318, (138, false)), (5, (140, true))], 326),
  ([(22, false), (93, true), (39, true), (114, true)], [(52, (1, false)), (145, (88, false)), (148, (130, false)), (151, (142, false)), (327, (15, true)), (48, (0, false)), (14, (2, true)), (53, (23, false)), (60, (3, false)), (129, (129, false)), (37, (131, true)), (314, (116, false)), (23, (115, true)), (94, (13, false)), (392, (12, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (92, (95, false)), (8, (94, true)), (172, (31, false)), (193, (124, false)), (268, (82, false)), (393, (42, true)), (165, (30, false)), (4, (32, true)), (170, (53, false)), (176, (98, false)), (340, (10, false)), (396, (77, true)), (257, (92, false)), (260, (122, false)), (263, (128, false)), (397, (104, false)), (398, (120, false)), (10, (121, true)), (73, (7, false)), (301, (103, false)), (41, (102, true)), (183, (33, false)), (337, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true))], 75),
  ([(33, false), (104, true), (39, true), (114, true), (93, true), (120, true)], [(69, (6, false)), (177, (51, false)), (183, (102, false)), (41, (103, true)), (226, (55, false)), (301, (121, false)), (10, (122, true)), (74, (8, false)), (34, (7, true)), (76, (127, false)), (260, (77, false)), (308, (110, false)), (327, (15, true)), (48, (0, false)), (102, (54, false)), (24, (56, true)), (129, (129, false)), (221, (53, false)), (27, (52, true)), (169, (31, false)), (331, (64, false)), (387, (42, true)), (87, (12, false)), (165, (30, false)), (4, (32, true)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (333, (140, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (330, (90, false)), (28, (92, true)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(32, true), (7, false), (33, true), (93, true), (30, true)], [(4, (31, true)), (67, (10, false)), (70, (34, false)), (6, (35, true)), (172, (94, false)), (8, (95, true)), (175, (97, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (269, (83, false)), (270, (81, false)), (32, (82, true)), (187, (37, false)), (17, (36, true)), (99, (15, false))], 327),
  ([(7, false), (33, true), (39, true), (114, true), (93, true), (120, true)], [(73, (121, false)), (10, (122, true)), (76, (127, false)), (260, (77, false)), (308, (110, false)), (327, (15, true)), (96, (27, false)), (129, (129, false)), (331, (64, false)), (390, (42, true)), (87, (12, false)), (165, (30, false)), (399, (22, false)), (401, (32, true)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (29, (21, true)), (144, (87, false)), (22, (89, true)), (150, (141, false)), (284, (140, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (108, true))], 285),
  ([(23, false), (33, true), (93, true), (114, true), (120, true), (39, true)], [(53, (2, false)), (146, (89, false)), (149, (131, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (55, (64, false)), (129, (129, false)), (37, (130, true)), (313, (115, false)), (23, (116, true)), (95, (14, false)), (356, (77, false)), (385, (42, true)), (87, (12, false)), (42, (13, true)), (91, (94, false)), (8, (95, true)), (165, (30, false)), (173, (32, false)), (4, (31, true)), (169, (52, false)), (350, (11, false)), (357, (7, false)), (358, (128, false)), (351, (75, false)), (45, (76, true)), (259, (121, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true))], 262),
  ([(32, true), (7, true), (120, true), (39, true), (22, true), (93, true), (33, true), (30, true)], [(4, (31, true)), (169, (52, false)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (350, (11, false)), (358, (128, false)), (352, (76, false)), (392, (12, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (191, (89, false)), (194, (125, false)), (346, (64, false)), (351, (75, false)), (45, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (307, (109, false)), (354, (139, false)), (347, (91, false)), (28, (90, true)), (213, (48, false)), (285, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(33, true), (120, true), (39, true), (93, true), (114, true)], [(327, (15, true)), (60, (3, false)), (96, (27, false)), (108, (60, false)), (392, (12, false)), (393, (42, true)), (165, (30, false)), (399, (22, false)), (402, (7, false)), (403, (23, false)), (29, (21, true)), (144, (87, false)), (150, (141, false)), (404, (32, true)), (170, (53, false)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (172, (31, false)), (176, (98, false)), (190, (88, false)), (22, (89, true)), (193, (124, false)), (268, (82, false)), (284, (140, false)), (337, (8, false)), (34, (6, true)), (66, (9, false)), (75, (126, false)), (340, (10, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (128, true)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (308, (110, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (108, true))], 285),
  ([(120, true), (93, true), (39, true), (114, true)], [(327, (15, true)), (96, (27, false)), (102, (54, false)), (111, (66, false)), (117, (78, false)), (392, (12, false)), (393, (42, true)), (165, (30, false)), (399, (22, false)), (405, (33, true)), (69, (6, false)), (177, (51, false)), (400, (104, true)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (53, true)), (170, (32, false)), (4, (31, true)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (191, (89, false)), (194, (125, false)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (34, (8, true)), (77, (128, false)), (259, (76, false)), (346, (64, false)), (351, (75, false)), (45, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (354, (139, false)), (347, (91, false)), (28, (90, true)), (213, (48, false)), (285, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(31, false), (7, true), (22, true), (91, true), (93, true), (120, false), (39, true)], [(166, (43, false)), (169, (52, false)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (327, (15, true)), (96, (27, false)), (105, (57, false)), (371, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (28, (90, true)), (362, (89, true)), (191, (41, false)), (35, (40, true)), (85, (13, false)), (42, (12, true)), (87, (42, false)), (2, (44, true)), (93, (114, false)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true))], 281),
  ([(31, false), (91, true), (39, true), (22, true), (121, true), (93, true), (30, true), (120, false)], [(169, (52, false)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (173, (32, false)), (300, (102, false)), (306, (108, false)), (327, (15, true)), (96, (27, false)), (102, (54, false)), (111, (66, false)), (117, (78, false)), (392, (12, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (191, (89, false)), (194, (125, false)), (407, (7, true)), (401, (33, true)), (177, (51, false)), (27, (53, true)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (265, (124, false)), (44, (123, true)), (288, (141, false)), (318, (138, false)), (5, (139, true)), (283, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (152, (143, false)), (21, (142, true))], 325)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(77, true), (64, true), (93, true), (114, true), (39, true)], [(327, (15, true)), (96, (27, false)), (102, (54, false)), (111, (66, false)), (117, (78, false)), (129, (129, false)), (390, (42, true)), (87, (12, false)), (165, (30, false)), (399, (22, false)), (406, (120, true)), (72, (6, false)), (258, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (300, (102, false)), (306, (108, false)), (408, (31, false)), (4, (32, true)), (170, (53, false)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (95, (116, false)), (23, (115, true)), (176, (98, false)), (190, (88, false)), (193, (124, false)), (268, (82, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (29, (21, true)), (144, (87, false)), (22, (89, true)), (284, (140, false)), (340, (10, false)), (396, (142, true)), (325, (139, false)), (5, (138, true)), (216, (48, false)), (318, (123, false)), (44, (125, true)), (266, (80, false)), (31, (79, true)), (211, (49, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (41, (104, true)), (185, (35, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (68, (11, false)), (43, (9, true)), (81, (96, false)), (36, (97, true))], 181),
  ([(31, true), (64, true), (114, true), (39, true), (93, true)], [(327, (15, true)), (96, (27, false)), (111, (66, false)), (117, (78, false)), (129, (129, false)), (390, (42, true)), (87, (12, false)), (165, (30, false)), (4, (32, true)), (170, (53, false)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (333, (140, false)), (406, (120, true)), (300, (102, false)), (306, (108, false)), (409, (77, true)), (257, (92, false)), (263, (128, false)), (397, (104, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (217, (139, false)), (5, (138, true)), (266, (125, false)), (44, (123, true))], 318),
  ([(64, true), (93, true), (39, true), (114, true)], [(327, (15, true)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (390, (42, true)), (87, (12, false)), (399, (22, false)), (406, (120, true)), (72, (6, false)), (300, (102, false)), (306, (108, false)), (409, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (410, (31, true)), (169, (52, false)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (175, (97, false)), (191, (89, false)), (194, (125, false)), (269, (83, false)), (354, (139, false)), (347, (91, false)), (28, (90, true)), (362, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (34, (7, true)), (67, (10, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 270),
  ([(31, false), (93, true), (39, true), (114, true)], [(169, (52, false)), (172, (94, false)), (8, (95, true)), (92, (14, false)), (175, (97, false)), (269, (83, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (117, (78, false)), (129, (129, false)), (392, (12, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (94, (115, false)), (23, (116, true)), (191, (89, false)), (194, (125, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (406, (120, true)), (72, (6, false)), (300, (102, false)), (306, (108, false)), (411, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (150, (141, false)), (241, (142, false)), (21, (143, true)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (34, (7, true)), (67, (10, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(93, true), (114, true), (39, true)], [(327, (15, true)), (48, (0, false)), (96, (27, false)), (108, (60, false)), (111, (66, false)), (117, (78, false)), (392, (12, false)), (393, (42, true)), (165, (30, false)), (399, (22, false)), (406, (120, true)), (258, (75, false)), (300, (102, false)), (306, (108, false)), (411, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (21, true)), (150, (141, false)), (232, (61, false)), (47, (62, true)), (236, (128, false)), (238, (76, false)), (45, (77, true)), (241, (142, false)), (21, (143, true)), (257, (92, false)), (326, (140, false)), (412, (31, false)), (4, (32, true)), (170, (53, false)), (173, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (193, (124, false)), (397, (104, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (217, (139, false)), (5, (138, true)), (266, (125, false)), (44, (123, true))], 318),
  ([(64, false), (120, false), (104, true), (124, true), (127, true)], [(238, (76, false)), (241, (142, false)), (258, (75, false)), (45, (77, true)), (257, (92, false)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (306, (108, false)), (327, (15, true)), (96, (27, false)), (111, (66, false)), (15, (68, true)), (117, (78, false)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (211, (79, false)), (31, (80, true)), (217, (139, false)), (266, (125, false)), (44, (123, true)), (288, (141, false)), (21, (143, true)), (318, (138, false)), (5, (140, true))], 326),
  ([(7, false), (104, true), (124, true), (88, true), (23, true), (91, true), (39, true)], [(76, (127, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (111, (66, false)), (335, (120, true)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (334, (138, false)), (414, (64, false)), (333, (140, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (290, (143, false)), (325, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(64, true), (110, true), (91, true), (124, true), (88, true), (23, true)], [(327, (15, true)), (48, (0, false)), (333, (140, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (330, (90, false)), (28, (92, true)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(120, false), (104, true), (124, true), (91, true), (88, true), (23, true)], [(258, (75, false)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (306, (108, false)), (327, (15, true)), (96, (27, false)), (111, (66, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (334, (138, false)), (416, (64, true)), (238, (76, false)), (45, (77, true)), (241, (142, false)), (257, (92, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (217, (139, false)), (5, (140, true)), (288, (141, false)), (21, (143, true))], 326),
  ([(8, false), (104, true), (120, true), (82, true), (53, true), (31, true)], [(68, (11, false)), (71, (35, false)), (74, (122, false)), (10, (121, true)), (301, (103, false)), (41, (102, true)), (183, (33, false)), (6, (34, true)), (178, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (176, (98, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (270, (81, false)), (32, (83, true)), (188, (38, false)), (17, (36, true)), (99, (15, false))], 327),
  ([(6, false), (23, true), (88, true), (39, true), (10, true)], [(66, (9, false)), (43, (11, true)), (59, (5, false)), (72, (120, false)), (75, (126, false)), (327, (15, true)), (60, (3, false)), (25, (4, true)), (64, (127, false)), (11, (128, true)), (96, (27, false)), (108, (60, false)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (333, (140, false)), (336, (141, false)), (342, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (21, (143, true)), (242, (65, false)), (20, (63, true)), (237, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (285, (108, false)), (9, (110, true))], 308),
  ([(120, true), (82, true), (53, true), (31, true), (6, true), (88, true), (39, true), (23, true)], [(327, (15, true)), (102, (54, false)), (341, (7, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (301, (103, false)), (337, (33, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (41, (104, true)), (220, (55, false)), (24, (56, true))], 227)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(104, false), (6, true), (82, true), (53, true), (31, true)], [(185, (35, false)), (227, (56, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (176, (98, false)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (68, (11, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (188, (83, false)), (32, (81, true))], 270),
  ([(14, false), (31, true), (39, true), (114, true)], [(86, (41, false)), (35, (40, true)), (95, (116, false)), (23, (115, true)), (136, (19, false)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (327, (15, true)), (96, (27, false)), (99, (36, false)), (111, (66, false)), (129, (129, false)), (37, (131, true)), (149, (23, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (413, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (171, (30, false)), (4, (32, true)), (170, (53, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (419, (6, false)), (420, (120, true)), (258, (75, false)), (300, (102, false)), (306, (108, false)), (421, (104, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (334, (138, false)), (416, (64, true)), (238, (76, false)), (45, (77, true)), (241, (142, false)), (257, (92, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (217, (139, false)), (5, (140, true)), (288, (141, false)), (21, (143, true))], 326),
  ([(120, false), (104, true), (33, true), (7, true)], [(72, (6, false)), (34, (8, true)), (71, (35, false)), (6, (34, true)), (184, (103, false)), (41, (102, true))], 300),
  ([(120, true), (7, true), (128, true), (39, true), (22, true), (89, true)], [(327, (15, true)), (96, (27, false)), (117, (78, false)), (346, (64, false)), (351, (75, false)), (352, (76, false)), (45, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (307, (109, false)), (354, (139, false)), (355, (140, false)), (5, (138, true)), (216, (48, false)), (282, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (318, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (108, true)), (214, (91, false)), (28, (90, true))], 285)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(31, true), (114, true), (39, true)], [(327, (15, true)), (60, (3, false)), (96, (27, false)), (99, (36, false)), (111, (66, false)), (117, (78, false)), (129, (129, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (413, (93, true)), (138, (18, false)), (171, (30, false)), (4, (32, true)), (176, (98, false)), (267, (81, false)), (422, (14, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (94, (115, false)), (23, (116, true)), (137, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (155, (83, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (191, (89, false)), (194, (125, false)), (271, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (58, (4, false)), (25, (5, true)), (65, (128, false)), (67, (7, false)), (180, (33, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (424, (120, true)), (72, (6, false)), (34, (8, true)), (71, (35, false)), (6, (34, true)), (184, (103, false)), (258, (75, false)), (300, (102, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (306, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (362, (90, false)), (28, (91, true)), (256, (76, false)), (45, (77, true)), (239, (65, false)), (289, (142, false)), (364, (141, false)), (21, (143, true)), (152, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(83, false), (11, true), (97, true)], [(188, (38, false)), (272, (98, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (36, true)), (99, (15, false))], 327),
  ([(41, false), (75, true), (39, true), (92, true), (49, true), (114, true)], [(86, (14, false)), (191, (89, false)), (194, (125, false)), (327, (15, true)), (117, (78, false)), (129, (129, false)), (392, (12, false)), (42, (13, true)), (94, (115, false)), (23, (116, true)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (362, (90, false)), (28, (91, true)), (256, (76, false)), (45, (77, true)), (239, (65, false)), (289, (142, false)), (364, (141, false)), (21, (143, true)), (152, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(120, false), (35, true), (39, true), (114, true), (109, true)], [(72, (6, false)), (258, (75, false)), (306, (108, false)), (9, (110, true)), (164, (29, false)), (287, (92, false)), (327, (15, true)), (96, (27, false)), (46, (28, true)), (99, (36, false)), (160, (49, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (413, (93, true)), (138, (18, false)), (267, (81, false)), (425, (31, true)), (175, (97, false)), (427, (41, false)), (35, (40, true)), (136, (19, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (272, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (68, (8, false)), (34, (7, true)), (70, (34, false)), (6, (33, true))], 180)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(11, false), (7, true), (39, true), (114, true)], [(59, (5, false)), (68, (8, false)), (34, (6, true)), (69, (33, false)), (72, (120, false)), (75, (126, false)), (80, (38, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (25, (4, true)), (64, (127, false)), (11, (128, true)), (99, (36, false)), (17, (37, true)), (108, (60, false)), (129, (129, false)), (187, (82, false)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (405, (93, true)), (138, (18, false)), (267, (81, false)), (32, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (40, (20, true)), (137, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (332, (75, false)), (45, (76, true)), (256, (91, false)), (259, (121, false)), (10, (122, true)), (308, (110, false)), (333, (140, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (330, (90, false)), (28, (92, true)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(104, false), (114, true), (39, true)], [(185, (35, false)), (245, (68, false)), (302, (122, false)), (327, (15, true)), (96, (27, false)), (111, (66, false)), (15, (67, true)), (117, (78, false)), (129, (129, false)), (247, (109, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (413, (93, true)), (138, (18, false)), (267, (81, false)), (425, (31, true)), (175, (97, false)), (428, (120, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (429, (11, false)), (358, (128, false)), (426, (83, false)), (32, (82, true)), (154, (25, false)), (13, (26, true)), (134, (20, false)), (40, (19, true)), (136, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (94, (115, false)), (23, (116, true)), (191, (89, false)), (194, (125, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (346, (64, false)), (351, (75, false)), (45, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (354, (139, false)), (347, (91, false)), (28, (90, true)), (213, (48, false)), (285, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(7, true), (89, true), (52, true), (104, true), (39, true), (22, true), (11, true)], [(327, (15, true)), (102, (54, false)), (358, (128, false)), (424, (120, true)), (72, (6, false)), (34, (8, true)), (71, (35, false)), (300, (102, false)), (41, (103, true)), (184, (34, false)), (6, (33, true)), (177, (51, false)), (27, (53, true)), (221, (56, false)), (24, (55, true))], 226),
  ([(33, false), (104, true), (52, true)], [(177, (51, false)), (27, (53, true)), (183, (102, false)), (41, (103, true)), (221, (56, false)), (226, (55, false)), (24, (54, true)), (102, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(120, false), (114, true), (39, true)], [(72, (6, false)), (300, (102, false)), (306, (108, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (129, (129, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (413, (93, true)), (138, (18, false)), (267, (81, false)), (425, (31, true)), (169, (52, false)), (175, (97, false)), (430, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (51, true)), (177, (33, false)), (6, (35, true)), (71, (8, false)), (34, (7, true)), (67, (10, false)), (76, (127, false)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (40, (20, true)), (137, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (334, (138, false)), (414, (64, false)), (333, (140, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (290, (143, false)), (325, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(7, false), (114, true), (39, true)], [(67, (10, false)), (70, (34, false)), (76, (127, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (99, (36, false)), (111, (66, false)), (129, (129, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (413, (93, true)), (138, (18, false)), (267, (81, false)), (425, (31, true)), (169, (52, false)), (175, (97, false)), (430, (104, false)), (432, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (40, (20, true)), (137, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (95, (116, false)), (23, (115, true)), (190, (88, false)), (193, (124, false)), (313, (130, false)), (37, (131, true)), (149, (23, false)), (335, (120, true)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (334, (138, false)), (414, (64, false)), (333, (140, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (290, (143, false)), (325, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(114, true), (39, true)], [(327, (15, true)), (96, (27, false)), (117, (78, false)), (129, (129, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (413, (93, true)), (138, (18, false)), (267, (81, false)), (425, (31, true)), (175, (97, false)), (433, (120, false)), (434, (7, false)), (429, (11, false)), (358, (128, false)), (352, (76, false)), (426, (83, false)), (32, (82, true)), (154, (25, false)), (13, (26, true)), (134, (20, false)), (40, (19, true)), (136, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (94, (115, false)), (23, (116, true)), (191, (89, false)), (194, (125, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (346, (64, false)), (351, (75, false)), (45, (77, true)), (239, (65, false)), (20, (63, true)), (240, (141, false)), (257, (92, false)), (260, (122, false)), (10, (121, true)), (307, (109, false)), (354, (139, false)), (347, (91, false)), (28, (90, true)), (213, (48, false)), (285, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(91, false), (22, true), (75, true), (89, true), (39, true)], [(214, (49, false)), (256, (76, false)), (45, (77, true)), (239, (65, false)), (289, (142, false)), (327, (15, true)), (117, (78, false)), (364, (141, false)), (21, (143, true)), (152, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(110, false), (22, true), (89, true), (39, true), (91, true)], [(164, (29, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (288, (141, false)), (327, (15, true)), (96, (27, false)), (46, (28, true)), (117, (78, false)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (265, (124, false)), (353, (138, false)), (5, (139, true)), (283, (88, false)), (22, (87, true)), (144, (21, false)), (29, (23, true)), (152, (143, false)), (21, (142, true))], 325),
  ([(23, false), (11, true), (39, true), (7, true), (83, true)], [(53, (2, false)), (146, (89, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (55, (64, false)), (102, (54, false)), (111, (66, false)), (114, (72, false)), (358, (128, false)), (351, (75, false)), (392, (12, false)), (424, (120, true)), (72, (6, false)), (34, (8, true)), (71, (35, false)), (300, (102, false)), (306, (108, false)), (433, (114, true)), (279, (87, false)), (22, (88, true)), (190, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (88, (43, false)), (91, (94, false)), (436, (91, false)), (437, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (6, (33, true)), (177, (51, false)), (180, (96, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (27, (52, true)), (169, (31, false)), (223, (73, false)), (19, (74, true)), (200, (44, false)), (2, (42, true)), (165, (30, false)), (4, (32, true)), (173, (95, false)), (8, (93, true)), (176, (98, false)), (36, (97, true)), (267, (81, false)), (32, (82, true))], 271),
  ([(13, false), (93, true), (31, true), (44, true)], [(88, (43, false)), (2, (42, true)), (91, (94, false)), (8, (95, true)), (165, (30, false)), (4, (32, true))], 173),
  ([(97, false), (31, true), (39, true), (104, true), (91, true), (53, true), (23, true), (44, true), (83, true)], [(82, (10, false)), (271, (82, false)), (32, (81, true)), (267, (93, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (108, (60, false)), (392, (12, false)), (413, (114, true)), (279, (87, false)), (439, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (190, (88, false)), (22, (89, true)), (193, (124, false)), (284, (140, false)), (415, (7, false)), (417, (120, false)), (418, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (75, (126, false)), (11, (128, true)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (332, (75, false)), (45, (76, true)), (259, (121, false)), (10, (122, true)), (308, (110, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (325, (142, false)), (330, (90, false)), (28, (92, true)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(40, false), (31, true), (83, true), (53, true), (110, true), (91, true), (23, true), (104, true)], [(136, (19, false)), (190, (88, false)), (193, (124, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (416, (64, true)), (417, (120, false)), (348, (77, false)), (394, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (81, true))], 267),
  ([(52, false), (91, true), (39, true), (7, true), (11, true), (83, true), (110, true), (104, true)], [(169, (31, false)), (178, (34, false)), (220, (55, false)), (223, (73, false)), (327, (15, true)), (102, (54, false)), (24, (56, true)), (108, (60, false)), (114, (72, false)), (19, (74, true)), (200, (44, false)), (221, (53, false)), (358, (128, false)), (392, (12, false)), (425, (114, true)), (279, (87, false)), (438, (23, false)), (440, (97, false)), (441, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (88, (43, false)), (2, (42, true)), (165, (30, false)), (4, (32, true)), (176, (98, false)), (36, (96, true)), (180, (33, false)), (6, (35, true)), (71, (8, false)), (34, (6, true)), (72, (120, false)), (75, (126, false)), (11, (127, true)), (191, (89, false)), (22, (88, true)), (145, (22, false)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (262, (76, false)), (346, (64, false)), (20, (63, true)), (237, (75, false)), (45, (77, true)), (257, (92, false)), (28, (90, true)), (260, (122, false)), (10, (121, true)), (285, (108, false)), (9, (109, true))], 307),
  ([(31, true), (40, false), (83, true), (110, true), (91, true), (23, true), (104, true)], [(85, (13, false)), (327, (15, true)), (114, (72, false)), (392, (12, false)), (42, (14, true)), (89, (44, false)), (441, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224),
  ([(91, true), (104, true), (110, true), (83, true), (39, true), (7, true), (11, true)], [(327, (15, true)), (108, (60, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (358, (128, false)), (392, (12, false)), (435, (114, true)), (279, (87, false)), (438, (23, false)), (442, (52, false)), (371, (120, false)), (348, (77, false)), (352, (76, false)), (45, (75, true)), (237, (63, false)), (255, (90, false)), (28, (92, true)), (261, (126, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (241, (142, false)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (145, (88, false)), (22, (89, true)), (191, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (92, (95, false)), (136, (19, false)), (443, (31, true)), (172, (94, false)), (8, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (81, true))], 267)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(40, false), (94, true), (83, true)], [(85, (13, false)), (136, (19, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (42, (14, true)), (92, (95, false)), (8, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (81, true))], 267),
  ([(31, false), (104, true), (39, true), (7, true), (11, true), (83, true)], [(169, (52, false)), (172, (94, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (358, (128, false)), (432, (33, false)), (423, (120, false)), (352, (76, false)), (435, (114, true)), (279, (87, false)), (438, (23, false)), (445, (40, false)), (35, (41, true)), (191, (89, false)), (22, (88, true)), (145, (22, false)), (29, (21, true)), (150, (141, false)), (194, (125, false)), (283, (139, false)), (346, (64, false)), (347, (91, false)), (351, (75, false)), (45, (77, true)), (257, (92, false)), (28, (90, true)), (213, (48, false)), (260, (122, false)), (10, (121, true)), (285, (108, false)), (307, (109, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(89, true), (120, true), (39, true), (7, true), (128, true)], [(327, (15, true)), (48, (0, false)), (99, (36, false)), (102, (54, false)), (129, (129, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (424, (22, true)), (52, (1, false)), (14, (2, true)), (53, (23, false)), (145, (88, false)), (22, (87, true)), (148, (130, false)), (37, (131, true)), (279, (114, false)), (314, (116, false)), (23, (115, true)), (94, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (136, (19, false)), (399, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (171, (30, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (272, (98, false)), (419, (6, false)), (34, (8, true)), (68, (11, false)), (43, (9, true)), (71, (35, false)), (74, (122, false)), (10, (121, true)), (81, (96, false)), (36, (97, true)), (175, (31, false)), (4, (32, true)), (170, (53, false)), (181, (34, false)), (6, (33, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true))], 301),
  ([(53, false), (44, true), (31, true)], [(170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (224, (74, false)), (19, (72, true)), (114, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(104, true), (110, true), (7, true), (83, true), (11, true), (39, true)], [(358, (128, false)), (392, (12, false)), (444, (91, true)), (286, (109, false)), (9, (108, true)), (306, (120, false)), (446, (31, false)), (447, (89, true)), (191, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (89, (44, false)), (445, (94, true)), (268, (82, false)), (32, (81, true)), (267, (93, false)), (448, (53, false)), (344, (33, true)), (69, (6, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (183, (102, false)), (41, (103, true))], 301),
  ([(110, true), (11, true), (39, true), (7, true), (83, true)], [(327, (15, true)), (111, (66, false)), (114, (72, false)), (358, (128, false)), (392, (12, false)), (449, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (306, (120, false)), (447, (89, true)), (191, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (89, (44, false)), (445, (94, true)), (172, (31, false)), (268, (82, false)), (32, (81, true)), (267, (93, false)), (397, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224),
  ([(89, true), (110, false), (39, true), (7, true), (128, true)], [(164, (29, false)), (287, (92, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (46, (28, true)), (108, (60, false)), (160, (49, false)), (435, (114, true)), (279, (87, false)), (22, (88, true)), (145, (22, false)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (283, (139, false)), (362, (90, false)), (28, (91, true)), (256, (76, false)), (347, (141, true)), (150, (21, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (240, (63, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (11, (126, true)), (239, (77, false)), (45, (75, true))], 261),
  ([(11, true), (83, true), (7, true), (39, true)], [(327, (15, true)), (102, (54, false)), (111, (66, false)), (358, (128, false)), (392, (12, false)), (450, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (451, (89, true)), (191, (41, false)), (35, (40, true)), (85, (13, false)), (42, (14, true)), (89, (44, false)), (445, (94, true)), (172, (31, false)), (268, (82, false)), (32, (81, true)), (267, (93, false)), (448, (53, false)), (344, (33, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (41, (104, true)), (220, (55, false)), (24, (56, true))], 227)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(88, true), (6, false), (39, true), (10, true)], [(66, (9, false)), (43, (11, true)), (59, (5, false)), (69, (33, false)), (72, (120, false)), (75, (126, false)), (80, (38, false)), (327, (15, true)), (60, (3, false)), (25, (4, true)), (64, (127, false)), (11, (128, true)), (99, (36, false)), (17, (37, true)), (108, (60, false)), (129, (129, false)), (187, (82, false)), (236, (62, false)), (47, (61, true)), (232, (64, false)), (263, (77, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (343, (23, true)), (146, (89, false)), (22, (87, true)), (149, (131, false)), (37, (130, true)), (279, (114, false)), (313, (115, false)), (23, (116, true)), (95, (14, false)), (392, (12, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (137, (20, false)), (403, (93, true)), (138, (18, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (155, (83, false)), (32, (81, true))], 267),
  ([(83, true), (7, true), (39, true)], [(327, (15, true)), (60, (3, false)), (99, (36, false)), (114, (72, false)), (392, (12, false)), (452, (11, true)), (59, (5, false)), (25, (4, true)), (58, (10, false)), (68, (8, false)), (34, (6, true)), (69, (33, false)), (80, (38, false)), (17, (37, true)), (83, (98, false)), (187, (82, false)), (32, (81, true)), (267, (93, false)), (270, (96, false)), (36, (97, true)), (175, (31, false)), (181, (34, false)), (6, (35, true)), (179, (53, false)), (453, (88, true)), (190, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (88, (43, false)), (91, (94, false)), (8, (95, true)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (27, (52, true)), (200, (74, false)), (19, (73, true))], 223),
  ([(13, false), (19, true), (95, true), (39, true)], [(85, (40, false)), (35, (41, true)), (91, (94, false)), (8, (93, true)), (137, (20, false)), (40, (18, true))], 138),
  ([(7, true), (39, true)], [(327, (15, true)), (48, (0, false)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (435, (114, true)), (279, (87, false)), (454, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (269, (95, false)), (272, (98, false)), (455, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (89, (44, false)), (190, (88, false)), (22, (89, true)), (146, (23, false)), (193, (124, false)), (284, (140, false)), (419, (6, false)), (34, (8, true)), (68, (11, false)), (43, (9, true)), (71, (35, false)), (74, (122, false)), (81, (96, false)), (36, (97, true)), (175, (31, false)), (181, (34, false)), (6, (33, true)), (177, (51, false)), (183, (102, false)), (448, (53, false)), (27, (52, true)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (301, (121, false)), (10, (120, true)), (258, (75, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (257, (77, false)), (45, (76, true)), (238, (64, false)), (290, (143, false)), (325, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(104, true), (124, true), (88, true), (39, true)], [(327, (15, true)), (48, (0, false)), (96, (27, false)), (111, (66, false)), (435, (114, true)), (279, (87, false)), (22, (89, true)), (146, (23, false)), (284, (140, false)), (456, (7, true)), (335, (120, true)), (258, (75, false)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (286, (91, false)), (334, (138, false)), (5, (139, true)), (217, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true)), (257, (77, false)), (45, (76, true)), (238, (64, false)), (290, (143, false)), (325, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (63, true))], 240),
  ([(40, false), (39, true)], [(85, (13, false)), (136, (19, false)), (190, (88, false)), (193, (124, false)), (327, (15, true)), (102, (54, false)), (114, (72, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (42, (14, true)), (89, (44, false)), (92, (95, false)), (456, (7, true)), (70, (34, false)), (457, (104, true)), (185, (35, false)), (6, (33, true)), (177, (51, false)), (180, (96, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (53, true)), (170, (32, false)), (224, (74, false)), (19, (73, true)), (199, (43, false)), (2, (42, true)), (165, (30, false)), (4, (31, true)), (172, (94, false)), (8, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (175, (97, false)), (36, (98, true)), (267, (81, false)), (32, (83, true))], 272),
  ([(83, false), (39, true)], [(155, (26, false)), (269, (95, false)), (272, (98, false)), (327, (15, true)), (102, (54, false)), (114, (72, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (13, (25, true)), (133, (19, false)), (392, (12, false)), (455, (13, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (89, (44, false)), (190, (88, false)), (193, (124, false)), (456, (7, true)), (70, (34, false)), (457, (104, true)), (185, (35, false)), (6, (33, true)), (177, (51, false)), (180, (96, false)), (36, (97, true)), (175, (31, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224),
  ([(104, false), (39, true)], [(245, (68, false)), (302, (122, false)), (327, (15, true)), (48, (0, false)), (96, (27, false)), (111, (66, false)), (15, (67, true)), (247, (109, false)), (430, (114, true)), (279, (87, false)), (456, (7, true)), (73, (121, false)), (10, (120, true)), (258, (75, false)), (306, (108, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (458, (40, false)), (35, (41, true)), (191, (89, false)), (22, (88, true)), (145, (22, false)), (194, (125, false)), (283, (139, false)), (362, (90, false)), (28, (91, true)), (256, (76, false)), (45, (77, true)), (239, (65, false)), (347, (141, true)), (150, (21, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : prefixOK db32 steps32 = true := by decide +kernel

private def db33 : List Clause := extend db32 steps32

private def steps33 : List Step := [
  ([(31, false), (30, true), (39, true), (120, false)], [(169, (52, false)), (175, (97, false)), (258, (75, false)), (300, (102, false)), (306, (108, false)), (327, (15, true)), (96, (27, false)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (117, (78, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (433, (114, true)), (279, (87, false)), (456, (7, true)), (67, (10, false)), (70, (34, false)), (73, (121, false)), (458, (40, false)), (35, (41, true)), (137, (20, false)), (191, (89, false)), (22, (88, true)), (145, (22, false)), (194, (125, false)), (283, (139, false)), (436, (91, false)), (408, (93, true)), (138, (18, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (155, (83, false)), (267, (81, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (43, (9, true)), (81, (96, false)), (36, (98, true)), (182, (35, false)), (6, (33, true)), (177, (51, false)), (27, (53, true)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (218, (140, false)), (5, (138, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(44, true), (120, false), (39, true)], [(327, (15, true)), (99, (36, false)), (392, (12, false)), (456, (7, true)), (67, (10, false)), (458, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (88, (43, false)), (2, (42, true)), (91, (94, false)), (165, (30, false)), (459, (83, false)), (461, (31, false)), (4, (32, true)), (173, (95, false)), (8, (93, true)), (176, (98, false)), (267, (81, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (43, (9, true)), (81, (96, false)), (36, (97, true))], 271),
  ([(120, false), (39, true)], [(258, (75, false)), (300, (102, false)), (306, (108, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (114, (72, false)), (433, (114, true)), (279, (87, false)), (456, (7, true)), (67, (10, false)), (70, (34, false)), (458, (40, false)), (35, (41, true)), (191, (89, false)), (22, (88, true)), (145, (22, false)), (436, (91, false)), (437, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (459, (83, false)), (462, (44, true)), (167, (32, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (51, true)), (168, (30, false)), (4, (31, true)), (175, (97, false)), (177, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 270),
  ([(93, false), (31, true), (83, true), (10, true)], [(171, (30, false)), (4, (32, true)), (176, (98, false)), (267, (81, false)), (32, (82, true)), (187, (37, false)), (271, (97, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (36, true)), (99, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass33 : prefixOK db33 steps33 = true := by decide +kernel

private def db34 : List Clause := extend db33 steps33

private def steps34 : List Step := [
  ([(31, true), (34, true), (104, true), (13, false), (83, true), (10, true)], [(88, (43, false)), (91, (94, false)), (327, (15, true)), (102, (54, false)), (114, (72, false)), (464, (93, false)), (8, (95, true)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (6, (33, true)), (183, (102, false)), (41, (103, true)), (221, (56, false)), (24, (55, true))], 226),
  ([(39, true)], [(327, (15, true)), (99, (36, false)), (392, (12, false)), (456, (7, true)), (67, (10, false)), (70, (34, false)), (458, (40, false)), (35, (41, true)), (86, (14, false)), (42, (13, true)), (459, (83, false)), (460, (104, false)), (465, (31, true)), (169, (52, false)), (175, (97, false)), (432, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 270),
  ([(110, true), (91, true), (22, true), (7, true), (52, true), (93, true), (32, true), (109, true), (120, true)], [(9, (108, true)), (285, (90, false)), (28, (92, true)), (257, (77, false)), (290, (143, false)), (327, (15, true)), (48, (0, false)), (373, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (21, true)), (150, (141, false)), (21, (142, true))], 241),
  ([(91, true), (22, true), (50, true), (7, true), (52, true), (93, true), (32, true), (109, true), (120, true)], [(327, (15, true)), (96, (27, false)), (467, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true))], 287)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass34 : prefixOK db34 steps34 = true := by decide +kernel

private def db35 : List Clause := extend db34 steps34

private def steps35 : List Step := [
  ([(65, false), (120, true), (7, true), (128, true)], [(233, (62, false)), (239, (77, false)), (327, (15, true)), (108, (60, false)), (47, (61, true)), (235, (127, false)), (11, (126, true)), (75, (6, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (259, (76, false)), (45, (75, true))], 261),
  ([(141, false), (139, true), (65, true)], [(150, (21, false)), (240, (63, false)), (20, (64, true)), (55, (1, false)), (232, (61, false)), (238, (76, false)), (288, (90, false)), (324, (138, false)), (5, (140, true)), (284, (89, false)), (327, (15, true)), (48, (0, false)), (14, (2, true)), (53, (23, false)), (29, (22, true)), (60, (3, false)), (99, (36, false)), (108, (60, false)), (47, (62, true)), (111, (66, false)), (129, (129, false)), (145, (88, false)), (22, (87, true)), (148, (130, false)), (37, (131, true)), (189, (39, false)), (236, (128, false)), (279, (114, false)), (314, (116, false)), (23, (115, true)), (94, (13, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (136, (19, false)), (399, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (272, (98, false)), (419, (6, false)), (422, (31, true)), (175, (97, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true)), (68, (8, false)), (34, (7, true)), (70, (34, false)), (73, (121, false)), (180, (33, false)), (6, (35, true)), (185, (104, false)), (261, (75, false)), (45, (77, true)), (257, (92, false)), (28, (91, true)), (260, (122, false)), (10, (120, true)), (286, (109, false)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (9, (108, true))], 306),
  ([(93, true), (32, true), (52, true), (104, true), (10, true), (94, true)], [(8, (95, true)), (140, (20, false)), (269, (83, false)), (327, (15, true)), (96, (27, false)), (117, (78, false)), (126, (117, false)), (432, (33, false)), (350, (11, false)), (43, (9, true)), (66, (6, false)), (357, (7, false)), (34, (8, true)), (71, (35, false)), (6, (34, true)), (74, (122, false)), (77, (128, false)), (184, (103, false)), (41, (102, true)), (300, (120, false)), (10, (121, true)), (307, (109, false)), (452, (39, true)), (135, (18, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (189, (87, false)), (192, (123, false)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (319, (139, false)), (469, (65, false)), (470, (141, false)), (347, (91, false)), (468, (22, true)), (145, (88, false)), (22, (89, true)), (151, (142, false)), (21, (143, true)), (284, (140, false)), (5, (138, true)), (216, (48, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (108, true)), (285, (90, false)), (28, (92, true))], 290),
  ([(110, true), (141, true), (91, true), (120, true), (7, true), (128, true), (109, true)], [(9, (108, true)), (285, (90, false)), (28, (92, true)), (257, (77, false)), (290, (143, false)), (21, (142, true)), (241, (64, false)), (351, (75, false)), (45, (76, true)), (259, (121, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true))], 262)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass35 : prefixOK db35 steps35 = true := by decide +kernel

private def db36 : List Clause := extend db35 steps35

private def steps36 : List Step := [
  ([(32, true), (10, true), (52, true), (104, true), (83, true), (94, true)], [(327, (15, true)), (96, (27, false)), (99, (36, false)), (117, (78, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (432, (33, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (471, (93, true)), (171, (30, false)), (4, (31, true)), (175, (97, false)), (267, (81, false)), (32, (82, true)), (154, (25, false)), (13, (26, true)), (134, (20, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (43, (9, true)), (66, (6, false)), (81, (96, false)), (36, (98, true)), (182, (35, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (74, (122, false)), (77, (128, false)), (184, (103, false)), (41, (102, true)), (300, (120, false)), (10, (121, true)), (307, (109, false)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (319, (139, false)), (469, (65, false)), (470, (141, false)), (347, (91, false)), (472, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (7, (48, true)), (213, (90, false)), (28, (92, true))], 287),
  ([(10, true), (104, true), (97, true), (94, true), (52, true), (83, true)], [(327, (15, true)), (99, (36, false)), (473, (32, true)), (173, (95, false)), (8, (93, true)), (176, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 267),
  ([(20, false), (83, true), (94, true)], [(134, (26, false)), (140, (95, false)), (8, (93, true)), (267, (81, false)), (32, (82, true)), (154, (25, false)), (13, (24, true)), (156, (99, false)), (327, (15, true)), (120, (84, false)), (328, (106, true)), (205, (46, false)), (292, (100, false)), (1, (101, true)), (251, (71, false)), (275, (86, false)), (12, (85, true)), (277, (136, false)), (296, (113, false)), (299, (134, false)), (304, (133, false)), (30, (132, true)), (309, (111, false)), (38, (112, true)), (253, (70, false)), (39, (69, true)), (201, (45, false)), (3, (47, true)), (209, (137, false)), (18, (135, true))], 321),
  ([(110, false), (91, true), (50, true)], [(164, (29, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (7, (49, true)), (160, (28, false)), (46, (27, true)), (96, (15, false))], 327)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass36 : prefixOK db36 steps36 = true := by decide +kernel

private def db37 : List Clause := extend db36 steps36

private def steps37 : List Step := [
  ([(90, false), (91, true), (11, true), (97, true), (94, true), (52, true), (83, true)], [(213, (48, false)), (255, (75, false)), (285, (108, false)), (327, (15, true)), (60, (3, false)), (96, (27, false)), (111, (66, false)), (117, (78, false)), (126, (117, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (475, (20, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (49, true)), (160, (28, false)), (46, (29, true)), (164, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (307, (121, false)), (474, (10, true)), (58, (4, false)), (25, (5, true)), (65, (128, false)), (67, (7, false)), (371, (120, false)), (10, (122, true)), (74, (8, false)), (34, (6, true)), (75, (126, false)), (11, (127, true)), (260, (77, false)), (45, (76, true))], 262),
  ([(7, false), (110, true), (97, true), (94, true), (52, true), (83, true)], [(67, (10, false)), (70, (34, false)), (73, (121, false)), (327, (15, true)), (99, (36, false)), (374, (104, false)), (432, (33, false)), (6, (35, true)), (182, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (81, true))], 270),
  ([(91, true), (11, true), (52, true), (97, true), (94, true), (83, true)], [(327, (15, true)), (48, (0, false)), (108, (60, false)), (117, (78, false)), (126, (117, false)), (466, (39, true)), (135, (18, false)), (189, (87, false)), (192, (123, false)), (475, (20, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (319, (139, false)), (476, (110, false)), (477, (90, false)), (28, (92, true)), (257, (77, false)), (290, (143, false)), (478, (7, false)), (358, (128, false)), (371, (120, false)), (352, (76, false)), (45, (75, true)), (237, (63, false)), (261, (126, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (241, (142, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (145, (88, false)), (22, (89, true)), (284, (140, false)), (5, (138, true))], 324),
  ([(11, true), (83, true), (94, true), (52, true), (97, true)], [(327, (15, true)), (48, (0, false)), (60, (3, false)), (102, (54, false)), (108, (60, false)), (117, (78, false)), (126, (117, false)), (466, (39, true)), (135, (18, false)), (189, (87, false)), (192, (123, false)), (475, (20, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (319, (139, false)), (479, (91, true)), (214, (49, false)), (7, (48, true)), (216, (138, false)), (5, (140, true)), (256, (76, false)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (289, (142, false)), (326, (143, false)), (21, (141, true)), (150, (21, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (240, (63, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (239, (77, false)), (45, (75, true)), (258, (120, false)), (261, (126, false)), (11, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (43, (9, true)), (66, (6, false)), (77, (8, false)), (34, (7, true)), (70, (34, false)), (73, (121, false)), (10, (122, true)), (81, (96, false)), (36, (98, true)), (182, (35, false)), (6, (33, true)), (177, (51, false)), (27, (53, true)), (183, (102, false)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (41, (104, true))], 302)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass37 : prefixOK db37 steps37 = true := by decide +kernel

private def db38 : List Clause := extend db37 steps37

private def steps38 : List Step := [
  ([(83, true), (97, true), (94, true), (52, true)], [(327, (15, true)), (99, (36, false)), (480, (11, true)), (80, (38, false)), (17, (37, true)), (83, (98, false)), (36, (96, true)), (187, (82, false)), (32, (81, true))], 270),
  ([(141, false), (64, true), (140, true)], [(150, (21, false)), (240, (63, false)), (20, (65, true)), (56, (2, false)), (239, (77, false)), (324, (138, false)), (5, (139, true)), (283, (88, false)), (327, (15, true)), (48, (0, false)), (14, (1, true)), (52, (22, false)), (29, (23, true)), (99, (36, false)), (102, (54, false)), (129, (129, false)), (146, (89, false)), (22, (87, true)), (149, (131, false)), (37, (130, true)), (189, (39, false)), (279, (114, false)), (313, (115, false)), (23, (116, true)), (95, (14, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (42, (13, true)), (85, (40, false)), (35, (41, true)), (137, (20, false)), (409, (93, true)), (138, (18, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (155, (83, false)), (267, (81, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (271, (97, false)), (425, (31, true)), (169, (52, false)), (430, (104, false)), (431, (7, true)), (67, (10, false)), (43, (9, true)), (70, (34, false)), (81, (96, false)), (36, (98, true)), (182, (35, false)), (6, (33, true)), (177, (51, false)), (27, (53, true)), (183, (102, false)), (41, (103, true)), (221, (56, false)), (24, (55, true))], 226),
  ([(110, true), (141, true), (91, true), (124, true)], [(327, (15, true)), (96, (27, false)), (117, (78, false)), (334, (138, false)), (466, (39, true)), (192, (123, false)), (44, (125, true)), (266, (80, false)), (31, (79, true)), (211, (49, false)), (320, (140, false)), (5, (139, true)), (325, (142, false)), (21, (143, true)), (290, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (161, (29, false)), (46, (28, true)), (163, (109, false)), (9, (108, true))], 285),
  ([(77, true), (33, true), (8, true), (124, true), (127, true)], [(327, (15, true)), (111, (66, false)), (331, (64, false)), (466, (39, true)), (192, (123, false)), (44, (125, true)), (320, (140, false)), (482, (141, false)), (388, (91, false)), (483, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (287, (92, false)), (28, (90, true)), (255, (75, false)), (45, (76, true)), (259, (121, false)), (308, (122, false)), (10, (120, true)), (72, (6, false)), (34, (7, true)), (70, (34, false)), (6, (35, true)), (185, (104, false)), (41, (102, true))], 300)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass38 : prefixOK db38 steps38 = true := by decide +kernel

private def db39 : List Clause := extend db38 steps38

private def steps39 : List Step := [
  ([(31, false)], [(169, (52, false)), (172, (94, false)), (175, (97, false)), (327, (15, true)), (60, (3, false)), (96, (27, false)), (99, (36, false)), (111, (66, false)), (117, (78, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (481, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (40, (20, true)), (143, (119, false)), (0, (118, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (272, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (68, (8, false)), (180, (33, false)), (316, (124, false)), (44, (125, true)), (266, (80, false)), (31, (79, true)), (211, (49, false)), (484, (77, true)), (257, (92, false)), (260, (122, false)), (263, (128, false)), (11, (126, true)), (75, (6, false)), (34, (7, true)), (70, (34, false)), (6, (35, true)), (73, (121, false)), (10, (120, true)), (185, (104, false)), (300, (102, false)), (41, (103, true)), (244, (67, false)), (15, (68, true)), (248, (110, false)), (306, (108, false)), (9, (109, true)), (163, (28, false)), (46, (29, true)), (161, (50, false)), (7, (48, true)), (213, (90, false)), (28, (91, true))], 286),
  ([(110, false), (6, true), (102, true), (91, true)], [(164, (29, false)), (248, (68, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (327, (15, true)), (96, (27, false)), (46, (28, true)), (111, (66, false)), (15, (67, true)), (114, (72, false)), (117, (78, false)), (126, (117, false)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (244, (103, false)), (41, (104, true)), (265, (124, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (460, (39, true)), (135, (18, false)), (192, (123, false)), (44, (125, true)), (317, (119, false)), (0, (118, true)), (142, (19, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (140, (95, false)), (154, (82, false)), (485, (31, false)), (421, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (171, (93, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (89, (44, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224),
  ([(10, true), (94, true), (104, true), (34, true), (83, true)], [(327, (15, true)), (102, (54, false)), (114, (72, false)), (392, (12, false)), (485, (31, false)), (464, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (6, (33, true)), (183, (102, false)), (41, (103, true)), (221, (56, false)), (24, (55, true))], 226),
  ([(120, false), (141, true), (91, true)], [(72, (6, false)), (300, (102, false)), (306, (108, false)), (327, (15, true)), (102, (54, false)), (111, (66, false)), (114, (72, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (463, (39, true)), (135, (18, false)), (485, (31, false)), (486, (110, false)), (9, (109, true)), (247, (67, false)), (15, (68, true)), (245, (104, false)), (41, (103, true)), (184, (34, false)), (226, (55, false)), (24, (56, true)), (221, (53, false)), (483, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (487, (10, true)), (67, (7, false)), (34, (8, true)), (71, (35, false)), (6, (33, true)), (82, (97, false)), (177, (51, false)), (27, (52, true)), (180, (96, false)), (36, (98, true)), (176, (32, false)), (4, (30, true)), (165, (42, false)), (171, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (2, (44, true)), (200, (74, false)), (19, (73, true))], 223)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass39 : prefixOK db39 steps39 = true := by decide +kernel

private def db40 : List Clause := extend db39 steps39

private def steps40 : List Step := [
  ([(10, false), (77, true), (91, true), (120, true), (139, true)], [(58, (4, false)), (67, (7, false)), (79, (37, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (25, (5, true)), (65, (128, false)), (99, (36, false)), (17, (38, true)), (108, (60, false)), (129, (129, false)), (188, (83, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (352, (76, false)), (45, (75, true)), (237, (63, false)), (255, (90, false)), (28, (92, true)), (261, (126, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (241, (142, false)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (145, (88, false)), (148, (130, false)), (37, (131, true)), (314, (116, false)), (324, (138, false)), (5, (140, true)), (284, (89, false)), (22, (87, true)), (189, (39, false)), (279, (114, false)), (23, (115, true)), (94, (13, false)), (392, (12, false)), (42, (14, true)), (86, (41, false)), (35, (40, true)), (136, (19, false)), (399, (93, true)), (138, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (81, true))], 267),
  ([(124, false), (104, true), (91, true), (120, true)], [(265, (79, false)), (316, (118, false)), (319, (139, false)), (327, (15, true)), (48, (0, false)), (102, (54, false)), (108, (60, false)), (114, (72, false)), (117, (78, false)), (31, (80, true)), (126, (117, false)), (0, (119, true)), (143, (20, false)), (212, (50, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (189, (87, false)), (476, (110, false)), (348, (77, false)), (485, (31, false)), (489, (10, false)), (464, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (174, (96, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (41, (102, true)), (183, (33, false)), (6, (34, true)), (70, (7, false)), (181, (97, false)), (36, (98, true)), (83, (11, false)), (43, (9, true)), (66, (6, false)), (34, (8, true)), (74, (122, false)), (10, (121, true)), (77, (128, false)), (259, (76, false)), (45, (75, true)), (237, (63, false)), (255, (90, false)), (28, (92, true)), (261, (126, false)), (11, (127, true)), (235, (61, false)), (47, (62, true)), (233, (65, false)), (20, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (241, (142, false)), (290, (143, false)), (21, (141, true)), (150, (21, false)), (29, (22, true)), (145, (88, false)), (22, (89, true)), (284, (140, false)), (5, (138, true))], 324),
  ([(93, true), (33, true), (7, true), (128, true), (95, true)], [(8, (94, true)), (91, (13, false)), (172, (31, false)), (327, (15, true)), (48, (0, false)), (105, (57, false)), (114, (72, false)), (117, (78, false)), (129, (129, false)), (344, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (224, (74, false)), (19, (73, true)), (199, (43, false)), (2, (44, true)), (89, (14, false)), (42, (12, true)), (84, (39, false)), (93, (114, false)), (197, (59, false)), (16, (58, true)), (229, (115, false)), (23, (116, true)), (281, (89, false)), (314, (131, false)), (37, (130, true)), (148, (22, false)), (381, (49, false)), (390, (64, true)), (55, (1, false)), (14, (2, true)), (53, (23, false)), (29, (21, true)), (144, (87, false)), (22, (88, true)), (150, (141, false)), (190, (40, false)), (35, (41, true)), (194, (125, false)), (241, (142, false)), (21, (143, true)), (283, (139, false)), (326, (140, false)), (5, (138, true)), (216, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (265, (124, false)), (44, (123, true))], 318),
  ([(104, true), (141, true), (91, true)], [(327, (15, true)), (60, (3, false)), (99, (36, false)), (111, (66, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (485, (31, false)), (488, (120, false)), (490, (124, false)), (44, (125, true)), (317, (119, false)), (0, (118, true)), (142, (19, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (140, (95, false)), (154, (82, false)), (483, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (41, (102, true)), (183, (33, false)), (287, (92, false)), (28, (90, true)), (255, (75, false)), (308, (122, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (45, (77, true)), (263, (128, false)), (491, (93, true)), (171, (30, false)), (4, (32, true)), (170, (53, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (337, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true))], 75)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass40 : prefixOK db40 steps40 = true := by decide +kernel

private def db41 : List Clause := extend db40 steps40

private def steps41 : List Step := [
  ([(110, false), (53, true), (104, false), (81, true), (91, true), (120, true)], [(164, (29, false)), (185, (35, false)), (227, (56, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (255, (75, false)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (45, (77, true)), (263, (128, false)), (327, (15, true)), (60, (3, false)), (96, (27, false)), (46, (28, true)), (99, (36, false)), (102, (54, false)), (24, (55, true)), (117, (78, false)), (126, (117, false)), (160, (49, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (220, (52, false)), (27, (51, true)), (177, (33, false)), (6, (34, true)), (181, (97, false)), (265, (124, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (456, (39, true)), (135, (18, false)), (192, (123, false)), (44, (125, true)), (317, (119, false)), (0, (118, true)), (142, (19, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (272, (98, false)), (36, (96, true)), (81, (9, false)), (43, (11, true)), (59, (5, false)), (25, (4, true)), (64, (127, false)), (11, (126, true)), (68, (8, false)), (34, (6, true))], 75),
  ([(93, false), (141, true), (91, true)], [(138, (18, false)), (171, (30, false)), (267, (81, false)), (327, (15, true)), (60, (3, false)), (99, (36, false)), (102, (54, false)), (108, (60, false)), (111, (66, false)), (117, (78, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (192, (123, false)), (485, (31, false)), (4, (32, true)), (170, (53, false)), (176, (98, false)), (488, (120, false)), (492, (104, true)), (185, (35, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (177, (33, false)), (6, (34, true)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (302, (122, false)), (10, (121, true)), (259, (76, false)), (493, (110, false)), (9, (108, true)), (285, (90, false)), (28, (92, true)), (215, (50, false)), (257, (77, false)), (45, (75, true)), (237, (63, false)), (261, (126, false)), (290, (143, false)), (21, (142, true)), (241, (64, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (11, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (43, (11, true)), (80, (38, false)), (17, (37, true)), (187, (82, false)), (32, (83, true)), (155, (26, false)), (13, (25, true)), (133, (19, false)), (40, (20, true)), (143, (119, false)), (0, (118, true)), (316, (124, false)), (44, (125, true)), (266, (80, false)), (31, (79, true)), (211, (49, false)), (7, (48, true)), (216, (138, false)), (320, (140, false)), (5, (139, true))], 325),
  ([(110, true), (141, true), (91, true)], [(327, (15, true)), (108, (60, false)), (111, (66, false)), (114, (72, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (483, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (319, (139, false)), (485, (31, false)), (488, (120, false)), (348, (77, false)), (489, (10, false)), (464, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (174, (96, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (471, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (285, (90, false)), (28, (92, true)), (290, (143, false)), (21, (142, true)), (241, (64, false)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (45, (75, true)), (237, (63, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (261, (126, false)), (11, (128, true)), (77, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (6, (34, true)), (83, (98, false)), (36, (97, true))], 181),
  ([(141, true), (91, true)], [(327, (15, true)), (96, (27, false)), (114, (72, false)), (117, (78, false)), (126, (117, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (485, (31, false)), (488, (120, false)), (492, (104, true)), (302, (122, false)), (10, (121, true)), (259, (76, false)), (494, (93, false)), (495, (110, true)), (164, (29, false)), (46, (28, true)), (160, (49, false)), (287, (92, false)), (28, (90, true)), (213, (48, false)), (7, (50, true)), (212, (80, false)), (31, (79, true)), (255, (75, false)), (45, (77, true)), (263, (128, false)), (265, (124, false)), (44, (125, true)), (317, (119, false)), (0, (118, true)), (142, (19, false)), (40, (20, true)), (140, (95, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (89, (44, false)), (397, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass41 : prefixOK db41 steps41 = true := by decide +kernel

private def db42 : List Clause := extend db41 steps41

private def steps42 : List Step := [
  ([(93, true), (95, true), (64, false), (77, true)], [(8, (94, true)), (91, (13, false)), (172, (31, false)), (327, (15, true)), (114, (72, false)), (392, (12, false)), (42, (14, true)), (89, (44, false)), (394, (53, true)), (170, (32, false)), (4, (30, true)), (165, (42, false)), (2, (43, true)), (199, (73, false)), (19, (74, true))], 224),
  ([(125, false), (77, true), (141, false)], [(150, (21, false)), (240, (63, false)), (317, (119, false)), (320, (140, false)), (324, (138, false)), (5, (139, true)), (283, (88, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (99, (36, false)), (102, (54, false)), (108, (60, false)), (126, (117, false)), (0, (118, true)), (142, (19, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (135, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (140, (95, false)), (154, (82, false)), (189, (87, false)), (22, (89, true)), (146, (23, false)), (29, (22, true)), (52, (1, false)), (14, (2, true)), (56, (65, false)), (20, (64, true)), (232, (61, false)), (47, (62, true)), (236, (128, false)), (238, (76, false)), (45, (75, true)), (258, (120, false)), (261, (126, false)), (11, (127, true)), (64, (4, false)), (25, (5, true)), (59, (11, false)), (76, (7, false)), (485, (31, false)), (497, (93, true)), (171, (30, false)), (4, (32, true)), (170, (53, false)), (176, (98, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (43, (9, true)), (66, (6, false)), (34, (8, true)), (71, (35, false)), (74, (122, false)), (10, (121, true)), (81, (96, false)), (36, (97, true)), (181, (34, false)), (6, (33, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true))], 301),
  ([(93, false), (91, true)], [(138, (18, false)), (171, (30, false)), (267, (81, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (99, (36, false)), (108, (60, false)), (111, (66, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (189, (87, false)), (192, (123, false)), (485, (31, false)), (4, (32, true)), (176, (98, false)), (494, (141, true)), (150, (21, false)), (240, (63, false)), (288, (90, false)), (28, (92, true)), (257, (77, false)), (287, (110, false)), (324, (138, false)), (498, (125, false)), (44, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (155, (83, false)), (32, (82, true)), (187, (37, false)), (17, (38, true)), (80, (11, false)), (271, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (58, (4, false)), (25, (5, true)), (65, (128, false)), (67, (7, false)), (180, (33, false)), (319, (139, false)), (5, (140, true)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (11, (126, true)), (75, (6, false)), (34, (8, true)), (71, (35, false)), (6, (34, true)), (74, (122, false)), (184, (103, false)), (261, (75, false)), (45, (76, true)), (259, (121, false)), (10, (120, true)), (300, (102, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true))], 306),
  ([(91, true)], [(327, (15, true)), (48, (0, false)), (102, (54, false)), (111, (66, false)), (114, (72, false)), (126, (117, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (189, (87, false)), (192, (123, false)), (485, (31, false)), (496, (141, true)), (150, (21, false)), (288, (90, false)), (28, (92, true)), (257, (77, false)), (287, (110, false)), (324, (138, false)), (498, (125, false)), (44, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (139, (94, false)), (319, (139, false)), (5, (140, true)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (499, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (221, (56, false)), (24, (55, true)), (226, (103, false)), (373, (7, true)), (70, (34, false)), (6, (33, true)), (73, (121, false)), (183, (102, false)), (41, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (302, (122, false)), (10, (120, true))], 306)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass42 : prefixOK db42 steps42 = true := by decide +kernel

private def db43 : List Clause := extend db42 steps42

private def steps43 : List Step := [
  ([(94, false), (93, true), (77, true)], [(91, (13, false)), (139, (19, false)), (172, (31, false)), (268, (82, false)), (327, (15, true)), (99, (36, false)), (102, (54, false)), (111, (66, false)), (126, (117, false)), (392, (12, false)), (42, (14, true)), (89, (44, false)), (448, (53, false)), (394, (64, false)), (466, (39, true)), (135, (18, false)), (40, (20, true)), (143, (119, false)), (0, (118, true)), (192, (123, false)), (316, (124, false)), (44, (125, true)), (320, (140, false)), (482, (141, false)), (388, (91, false)), (483, (110, true)), (248, (68, false)), (15, (67, true)), (244, (103, false)), (287, (92, false)), (28, (90, true)), (255, (75, false)), (45, (76, true)), (259, (121, false)), (308, (122, false)), (10, (120, true)), (72, (6, false)), (300, (102, false)), (41, (104, true)), (185, (35, false)), (227, (56, false)), (24, (55, true)), (220, (52, false)), (27, (51, true)), (168, (30, false)), (4, (32, true)), (176, (98, false)), (177, (33, false)), (6, (34, true)), (70, (7, false)), (34, (8, true)), (68, (11, false)), (181, (97, false)), (36, (96, true)), (81, (9, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (188, (83, false)), (32, (81, true))], 270),
  ([(93, true), (77, true)], [(327, (15, true)), (48, (0, false)), (60, (3, false)), (108, (60, false)), (114, (72, false)), (117, (78, false)), (126, (117, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (189, (87, false)), (192, (123, false)), (485, (31, false)), (500, (91, true)), (214, (49, false)), (256, (76, false)), (45, (75, true)), (237, (63, false)), (258, (120, false)), (261, (126, false)), (289, (142, false)), (501, (94, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (140, (20, false)), (40, (19, true)), (142, (118, false)), (0, (119, true)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (174, (96, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (317, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (48, true)), (216, (138, false)), (319, (139, false)), (5, (140, true)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (326, (143, false)), (21, (141, true)), (150, (21, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (11, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (77, (8, false)), (471, (104, true)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (6, (34, true)), (83, (98, false)), (36, (97, true))], 181),
  ([(141, false), (77, true)], [(150, (21, false)), (240, (63, false)), (324, (138, false)), (327, (15, true)), (48, (0, false)), (60, (3, false)), (108, (60, false)), (114, (72, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (189, (87, false)), (192, (123, false)), (485, (31, false)), (498, (125, false)), (44, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (319, (139, false)), (5, (140, true)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (500, (91, true)), (256, (76, false)), (45, (75, true)), (258, (120, false)), (261, (126, false)), (11, (128, true)), (65, (5, false)), (25, (4, true)), (58, (10, false)), (77, (8, false)), (464, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (174, (96, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (471, (104, true)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (6, (34, true)), (83, (98, false)), (36, (97, true))], 181),
  ([(125, true), (141, true)], [(327, (15, true)), (108, (60, false)), (111, (66, false)), (114, (72, false)), (117, (78, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (192, (123, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (319, (139, false)), (347, (91, false)), (476, (110, false)), (485, (31, false)), (488, (120, false)), (348, (77, false)), (489, (10, false)), (464, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (174, (96, false)), (200, (74, false)), (19, (73, true)), (223, (52, false)), (27, (53, true)), (179, (35, false)), (471, (104, true)), (245, (68, false)), (15, (67, true)), (247, (109, false)), (9, (108, true)), (285, (90, false)), (28, (92, true)), (290, (143, false)), (21, (142, true)), (241, (64, false)), (302, (122, false)), (10, (121, true)), (73, (7, false)), (259, (76, false)), (45, (75, true)), (237, (63, false)), (20, (65, true)), (233, (62, false)), (47, (61, true)), (235, (127, false)), (261, (126, false)), (11, (128, true)), (77, (8, false)), (34, (6, true)), (66, (9, false)), (43, (11, true)), (69, (33, false)), (6, (34, true)), (83, (98, false)), (36, (97, true))], 181)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass43 : prefixOK db43 steps43 = true := by decide +kernel

private def db44 : List Clause := extend db43 steps43

private def steps44 : List Step := [
  ([(77, true)], [(327, (15, true)), (60, (3, false)), (99, (36, false)), (102, (54, false)), (108, (60, false)), (126, (117, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (466, (39, true)), (135, (18, false)), (485, (31, false)), (500, (91, true)), (256, (76, false)), (45, (75, true)), (237, (63, false)), (258, (120, false)), (261, (126, false)), (289, (142, false)), (502, (93, true)), (171, (30, false)), (4, (32, true)), (170, (53, false)), (176, (98, false)), (267, (81, false)), (503, (141, false)), (21, (143, true)), (242, (65, false)), (20, (64, true)), (232, (61, false)), (47, (62, true)), (236, (128, false)), (11, (127, true)), (64, (4, false)), (25, (5, true)), (59, (11, false)), (76, (7, false)), (504, (125, true)), (317, (119, false)), (0, (118, true)), (142, (19, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (154, (82, false)), (32, (83, true)), (188, (38, false)), (17, (37, true)), (79, (10, false)), (43, (9, true)), (66, (6, false)), (34, (8, true)), (71, (35, false)), (74, (122, false)), (10, (121, true)), (81, (96, false)), (36, (97, true)), (181, (34, false)), (6, (33, true)), (177, (51, false)), (27, (52, true)), (183, (102, false)), (220, (55, false)), (24, (56, true)), (227, (104, false)), (41, (103, true))], 301),
  ([(6, false), (10, true)], [(66, (9, false)), (43, (11, true)), (59, (5, false)), (68, (8, false)), (69, (33, false)), (75, (126, false)), (80, (38, false)), (83, (98, false)), (327, (15, true)), (60, (3, false)), (25, (4, true)), (64, (127, false)), (11, (128, true)), (99, (36, false)), (17, (37, true)), (114, (72, false)), (126, (117, false)), (187, (82, false)), (263, (77, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (484, (124, true)), (316, (118, false)), (0, (119, true)), (143, (20, false)), (40, (19, true)), (133, (25, false)), (13, (26, true)), (139, (94, false)), (155, (83, false)), (32, (81, true)), (267, (93, false)), (8, (95, true)), (92, (14, false)), (42, (13, true)), (88, (43, false)), (173, (32, false)), (270, (96, false)), (36, (97, true)), (175, (31, false)), (4, (30, true)), (165, (42, false)), (2, (44, true)), (168, (51, false)), (181, (34, false)), (6, (35, true)), (179, (53, false)), (27, (52, true)), (200, (74, false)), (19, (73, true))], 223),
  ([(93, false), (82, true), (124, true)], [(171, (30, false)), (267, (81, false)), (32, (83, true)), (188, (38, false)), (272, (98, false)), (327, (15, true)), (99, (36, false)), (17, (37, true)), (79, (10, false)), (485, (31, false)), (4, (32, true)), (170, (53, false)), (499, (91, true)), (289, (142, false)), (505, (77, true)), (257, (92, false)), (260, (122, false)), (506, (6, false)), (421, (104, false)), (398, (120, false)), (10, (121, true)), (73, (7, false)), (34, (8, true)), (68, (11, false)), (43, (9, true)), (71, (35, false)), (81, (96, false)), (36, (97, true)), (181, (34, false)), (6, (33, true)), (183, (102, false)), (41, (103, true))], 301),
  ([(125, false)], [(266, (80, false)), (317, (119, false)), (327, (15, true)), (60, (3, false)), (99, (36, false)), (117, (78, false)), (31, (79, true)), (126, (117, false)), (0, (118, true)), (142, (19, false)), (265, (124, false)), (328, (106, true)), (292, (100, false)), (304, (133, false)), (329, (132, false)), (30, (134, true)), (299, (101, false)), (1, (99, true)), (156, (24, false)), (392, (12, false)), (466, (39, true)), (135, (18, false)), (40, (20, true)), (134, (26, false)), (13, (25, true)), (140, (95, false)), (154, (82, false)), (485, (31, false)), (500, (91, true)), (289, (142, false)), (505, (77, true)), (257, (92, false)), (260, (122, false)), (263, (128, false)), (507, (93, false)), (8, (94, true)), (91, (13, false)), (42, (14, true)), (89, (44, false)), (448, (53, false)), (397, (104, false)), (398, (120, false)), (10, (121, true)), (73, (7, false)), (301, (103, false)), (41, (102, true)), (183, (33, false)), (337, (8, false)), (34, (6, true)), (66, (9, false)), (75, (126, false)), (11, (127, true)), (64, (4, false)), (25, (5, true)), (59, (11, false)), (43, (10, true)), (79, (37, false)), (17, (38, true)), (82, (97, false)), (188, (83, false)), (32, (81, true)), (270, (96, false)), (36, (98, true)), (176, (32, false)), (4, (30, true)), (168, (51, false)), (27, (52, true)), (178, (34, false)), (6, (35, true))], 182)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass44 : prefixOK db44 steps44 = true := by decide +kernel

private def db45 : List Clause := extend db44 steps44

private def steps45 : List Step := [
  ([], [(327, (15, true)), (48, (0, false)), (117, (78, false)), (466, (39, true)), (189, (87, false)), (192, (123, false)), (500, (91, true)), (214, (49, false)), (289, (142, false)), (505, (77, true)), (239, (65, false)), (508, (125, false)), (44, (124, true)), (265, (79, false)), (31, (80, true)), (212, (50, false)), (7, (48, true)), (216, (138, false)), (319, (139, false)), (5, (140, true)), (284, (89, false)), (22, (88, true)), (145, (22, false)), (326, (143, false)), (21, (141, true)), (150, (21, false)), (29, (23, true)), (53, (2, false)), (14, (1, true)), (55, (64, false)), (20, (63, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass45 : check db45 steps45 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27582

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27582 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 7), (0, 21), (1, 3), (1, 5), (1, 42), (2, 3), (2, 11), (2, 40), (2, 42), (3, 12), (3, 32), (4, 13), (4, 14), (4, 31), (4, 38), (5, 9), (5, 12), (5, 18), (5, 19), (5, 20), (5, 22), (5, 24), (5, 26), (5, 28), (5, 35), (5, 39), (5, 43), (6, 8), (6, 13), (6, 31), (6, 39), (7, 29), (7, 43), (7, 47), (8, 27), (8, 33), (9, 16), (9, 36), (10, 14), (10, 17), (10, 31), (10, 32), (11, 17), (11, 32), (11, 34), (12, 27), (13, 29), (13, 41), (14, 19), (14, 24), (15, 23), (15, 35), (15, 45), (16, 26), (16, 30), (16, 46), (17, 18), (17, 24), (18, 34), (19, 38), (20, 21), (20, 42), (21, 25), (21, 47), (22, 34), (22, 36), (23, 33), (23, 37), (25, 30), (25, 40), (25, 42), (26, 41), (27, 31), (27, 32), (28, 33), (28, 45), (29, 38), (29, 46), (30, 36), (30, 47), (33, 35), (33, 37), (33, 44), (34, 40), (35, 44), (36, 40), (37, 44), (38, 43), (39, 41), (41, 46), (44, 45), (46, 47)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27582.not_colorable [39, 33, 14, 15, 10, 46, 11, 16, 31, 36, 40, 42, 28, 8, 0, 22, 19, 12, 45, 24, 21, 47, 29, 38, 18, 1, 35, 17, 30, 7, 44, 26, 27, 5, 2, 13, 32, 43, 37, 23, 6, 34, 4, 3, 41, 25, 9, 20] _ (5, 35) (by decide) PEqualNP.Outside.L_lib_27582.db0 (PEqualNP.Outside.L_lib_27582.steps0 ++ (PEqualNP.Outside.L_lib_27582.steps1 ++ (PEqualNP.Outside.L_lib_27582.steps2 ++ (PEqualNP.Outside.L_lib_27582.steps3 ++ (PEqualNP.Outside.L_lib_27582.steps4 ++ (PEqualNP.Outside.L_lib_27582.steps5 ++ (PEqualNP.Outside.L_lib_27582.steps6 ++ (PEqualNP.Outside.L_lib_27582.steps7 ++ (PEqualNP.Outside.L_lib_27582.steps8 ++ (PEqualNP.Outside.L_lib_27582.steps9 ++ (PEqualNP.Outside.L_lib_27582.steps10 ++ (PEqualNP.Outside.L_lib_27582.steps11 ++ (PEqualNP.Outside.L_lib_27582.steps12 ++ (PEqualNP.Outside.L_lib_27582.steps13 ++ (PEqualNP.Outside.L_lib_27582.steps14 ++ (PEqualNP.Outside.L_lib_27582.steps15 ++ (PEqualNP.Outside.L_lib_27582.steps16 ++ (PEqualNP.Outside.L_lib_27582.steps17 ++ (PEqualNP.Outside.L_lib_27582.steps18 ++ (PEqualNP.Outside.L_lib_27582.steps19 ++ (PEqualNP.Outside.L_lib_27582.steps20 ++ (PEqualNP.Outside.L_lib_27582.steps21 ++ (PEqualNP.Outside.L_lib_27582.steps22 ++ (PEqualNP.Outside.L_lib_27582.steps23 ++ (PEqualNP.Outside.L_lib_27582.steps24 ++ (PEqualNP.Outside.L_lib_27582.steps25 ++ (PEqualNP.Outside.L_lib_27582.steps26 ++ (PEqualNP.Outside.L_lib_27582.steps27 ++ (PEqualNP.Outside.L_lib_27582.steps28 ++ (PEqualNP.Outside.L_lib_27582.steps29 ++ (PEqualNP.Outside.L_lib_27582.steps30 ++ (PEqualNP.Outside.L_lib_27582.steps31 ++ (PEqualNP.Outside.L_lib_27582.steps32 ++ (PEqualNP.Outside.L_lib_27582.steps33 ++ (PEqualNP.Outside.L_lib_27582.steps34 ++ (PEqualNP.Outside.L_lib_27582.steps35 ++ (PEqualNP.Outside.L_lib_27582.steps36 ++ (PEqualNP.Outside.L_lib_27582.steps37 ++ (PEqualNP.Outside.L_lib_27582.steps38 ++ (PEqualNP.Outside.L_lib_27582.steps39 ++ (PEqualNP.Outside.L_lib_27582.steps40 ++ (PEqualNP.Outside.L_lib_27582.steps41 ++ (PEqualNP.Outside.L_lib_27582.steps42 ++ (PEqualNP.Outside.L_lib_27582.steps43 ++ (PEqualNP.Outside.L_lib_27582.steps44 ++ PEqualNP.Outside.L_lib_27582.steps45))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass0 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass1 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass2 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass3 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass4 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass5 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass6 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass7 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass8 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass9 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass10 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass11 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass12 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass13 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass14 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass15 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass16 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass17 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass18 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass19 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass20 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass21 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass22 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass23 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass24 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass25 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass26 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass27 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass28 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass29 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass30 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass31 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass32 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass33 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass34 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass35 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass36 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass37 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass38 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass39 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass40 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass41 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass42 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass43 ?_
  refine PEqualNP.Outside.L_lib_27582.append_checked _ _ _ PEqualNP.Outside.L_lib_27582.pass44 ?_
  exact PEqualNP.Outside.L_lib_27582.pass45
