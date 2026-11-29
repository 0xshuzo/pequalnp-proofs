import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_25454.Fiber

private theorem wires_append (gs hs : List Gate) (out : ℕ) (x : List Bool) :
    (⟨gs ++ hs, out⟩ : Circuit).wires x =
      hs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        ((⟨gs, 0⟩ : Circuit).wires x) := by
  simp [Circuit.wires, List.foldl_append]

private theorem wires_length (gs : List Gate) (out : ℕ) (x : List Bool) :
    ((⟨gs, out⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires, List.foldl_append] at ih ⊢
    omega

private theorem wires_getD_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    ((⟨gs ++ hs, 0⟩ : Circuit).wires x).getD i false =
      ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    have hlen : i < ((⟨gs ++ hs, 0⟩ : Circuit).wires x).length := by
      rw [wires_length, List.length_append]; omega
    rw [← List.append_assoc, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private theorem oneEach_length {r c : ℕ} (u : Fin r) (v : Fin c) :
    (oneEach u v).length = r + c := by
  simp [oneEach]

private theorem oneEach_getD_left {r c : ℕ} (u : Fin r) (v : Fin c) (i : ℕ) (hi : i < r) :
    (oneEach u v).getD i false = decide (u.val = i) := by
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, Fin.ext_iff, eq_comm]

private theorem oneEach_getD_right {r c : ℕ} (u : Fin r) (v : Fin c) (j : ℕ) (hj : j < c) :
    (oneEach u v).getD (r + j) false = decide (v.val = j) := by
  simp [oneEach, List.getD_eq_getElem?_getD, hj, Fin.ext_iff, eq_comm]

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem map_gates_sim (L1 M : ℕ) (ρ : ℕ → ℕ) (gs : List Gate) (x W2 : List Bool)
    (hxlen : x.length = L1)
    (hM : W2.length + gs.length ≤ M)
    (hρ_in : ∀ i < L1, (ρ i < W2.length ∧ W2.getD (ρ i) false = x.getD i false) ∨
                       (M ≤ ρ i ∧ x.getD i false = false))
    (hρ_ge : ∀ i, L1 ≤ i → ρ i = i - L1 + W2.length) :
    ∀ (i : ℕ),
      ((⟨gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩), 0⟩ : Circuit).wires W2).getD (ρ i) false =
        ((⟨gs, 0⟩ : Circuit).wires x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    simp only [List.map_nil, Circuit.wires, List.foldl_nil]
    by_cases hi : i < L1
    · rcases hρ_in i hi with ⟨_, heq⟩ | ⟨hge, hfalse⟩
      · exact heq
      · have : W2.length ≤ ρ i := by simp at hM; omega
        rw [hfalse, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl
    · have h1 : L1 ≤ i := by omega
      have h2 : W2.length ≤ ρ i := by rw [hρ_ge i h1]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem?_eq_none h2]
  | append_singleton gs g ih =>
    intro i
    have hM' : W2.length + gs.length ≤ M := by simp at hM; omega
    have ih' := ih hM'
    set gs' : List Gate := gs.map (fun g => ⟨g.op, g.inputs.map ρ⟩)
    set g' : Gate := ⟨g.op, g.inputs.map ρ⟩
    have hmap : (gs ++ [g]).map (fun g => ⟨g.op, g.inputs.map ρ⟩) = gs' ++ [g'] := by
      simp [gs', g']
    rw [hmap, wires_append, wires_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set W1 := (⟨gs, 0⟩ : Circuit).wires x
    set W2' := (⟨gs', 0⟩ : Circuit).wires W2
    have hW1len : W1.length = L1 + gs.length := by rw [wires_length, hxlen]
    have hW2'len : W2'.length = W2.length + gs.length := by
      rw [wires_length]; simp [gs']
    have hval_eq : g'.op.eval (g'.inputs.map fun k => W2'.getD k false) =
        g.op.eval (g.inputs.map fun k => W1.getD k false) := by
      simp only [g', List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact ih' k
    rw [hval_eq]
    by_cases hi_lt : i < L1 + gs.length
    · by_cases h1 : i < L1
      · rcases hρ_in i h1 with ⟨hρlt, _⟩ | ⟨hρge, hfalse⟩
        · have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
              (l ++ [a]).getD k false = l.getD k false := by
            intro l a k hk
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
          rw [hL W2' _ (ρ i) (by omega), hL W1 _ i (by omega)]
          exact ih' i
        · have hW2_ge : (W2' ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).length ≤ ρ i := by
            simp only [List.length_append, List.length_singleton, hW2'len]
            simp at hM; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hW2_ge]
          simp only [Option.getD_none]
          have hW1_get : (W1 ++ [g.op.eval (g.inputs.map fun k => W1.getD k false)]).getD i false = x.getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < W1.length),
              ← List.getD_eq_getElem?_getD]
            have hpre := wires_getD_prefix [] gs x i (by simpa [hxlen] using h1)
            simpa [W1, Circuit.wires] using hpre
          rw [hW1_get, hfalse]
      · have hρi_lt : ρ i < W2'.length := by rw [hρ_ge i (by omega)]; omega
        have hL : ∀ (l : List Bool) (a : Bool) (k : ℕ), k < l.length →
            (l ++ [a]).getD k false = l.getD k false := by
          intro l a k hk
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
        rw [hL W2' _ (ρ i) hρi_lt, hL W1 _ i (by omega)]
        exact ih' i
    · by_cases hi_eq : i = L1 + gs.length
      · subst hi_eq
        have hρi_eq : ρ (L1 + gs.length) = W2'.length := by
          rw [hρ_ge _ (by omega)]; omega
        rw [hρi_eq, ← hW1len]
        simp [List.getD_eq_getElem?_getD]
      · have hρi_gt : W2'.length + 1 ≤ ρ i := by
          rw [hρ_ge i (by omega)]; omega
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hW1len]; omega : (W1 ++ [_]).length ≤ i),
          List.getElem?_eq_none (by simp [hW2'len]; omega : (W2' ++ [_]).length ≤ ρ i)]

private def orFold (base : ℕ) : ℕ → List Gate → List ℕ → List Gate × ℕ
  | acc, gs, [] => (gs, acc)
  | acc, gs, w :: ws => orFold base (base + gs.length) (gs ++ [⟨.or, [acc, w]⟩]) ws

private theorem orFold_spec (base : ℕ) (ws : List ℕ) :
    ∀ (acc : ℕ) (gs : List Gate),
      acc < base + gs.length →
      (∀ w ∈ ws, w < base + gs.length) →
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) →
      let (gs', out) := orFold base acc gs ws
      gs'.length = gs.length + ws.length ∧
      (∀ g ∈ gs', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      out < base + gs'.length ∧
      ∀ (W : List Bool), W.length = base →
        ((⟨gs', 0⟩ : Circuit).wires W).getD out false =
          (((⟨gs, 0⟩ : Circuit).wires W).getD acc false ||
            ws.any (fun i => ((⟨gs, 0⟩ : Circuit).wires W).getD i false)) := by
  induction ws with
  | nil =>
    intro acc gs hacc _ hmono
    simp only [orFold, List.length_nil, add_zero, List.any_nil, Bool.or_false]
    exact ⟨trivial, hmono, hacc, fun _ _ => trivial⟩
  | cons w ws ih =>
    intro acc gs hacc hws hmono
    have hw : w < base + gs.length := hws w (List.mem_cons_self)
    let gNew : Gate := ⟨.or, [acc, w]⟩
    let gs1 := gs ++ [gNew]
    have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
    have hmono1 : ∀ g ∈ gs1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hmono g hg
      · simp only [List.mem_singleton] at hg; subst hg; simp [gNew]
    have hrec := ih (base + gs.length) gs1 (by omega)
      (fun w' hw' => by have := hws w' (List.mem_cons_of_mem _ hw'); omega) hmono1
    simp only [orFold]
    rcases hor : orFold base (base + gs.length) gs1 ws with ⟨gs', out⟩
    rw [hor] at hrec
    rcases hrec with ⟨hlen', hmono', hout', heval'⟩
    refine ⟨by simp only [List.length_cons]; omega, hmono', hout', ?_⟩
    intro W hWlen
    rw [heval' W hWlen]
    have hstep_val : ((⟨gs1, 0⟩ : Circuit).wires W).getD (base + gs.length) false =
        (((⟨gs, 0⟩ : Circuit).wires W).getD acc false || ((⟨gs, 0⟩ : Circuit).wires W).getD w false) := by
      have hlen_gs : ((⟨gs, 0⟩ : Circuit).wires W).length = base + gs.length := by
        rw [wires_length, hWlen]
      simp only [gs1, gNew, wires_append, List.foldl_cons, List.foldl_nil, GateOp.eval,
        List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [← hlen_gs, List.getD_eq_getElem?_getD]
      simp
    have hany_eq : ws.any (fun i => ((⟨gs1, 0⟩ : Circuit).wires W).getD i false) =
        ws.any (fun i => ((⟨gs, 0⟩ : Circuit).wires W).getD i false) := by
      apply list_any_congr
      intro i hi
      exact wires_getD_prefix gs [gNew] W i (by rw [hWlen]; exact hws i (List.mem_cons_of_mem _ hi))
    rw [hstep_val, hany_eq]
    simp only [List.any_cons, Bool.or_assoc]

private def orChain (base : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], 0)
  | w :: ws => orFold base w [] ws

private theorem orChain_spec (base : ℕ) (l : List ℕ) (hne : l ≠ [])
    (hlt : ∀ w ∈ l, w < base) :
    let (gs, out) := orChain base l
    gs.length = l.length - 1 ∧
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
    out < base + gs.length ∧
    ∀ (W : List Bool), W.length = base →
      ((⟨gs, 0⟩ : Circuit).wires W).getD out false = l.any (fun i => W.getD i false) := by
  cases l with
  | nil => contradiction
  | cons w ws =>
    simp only [orChain]
    have h := orFold_spec base ws w [] (by simpa using hlt w (List.mem_cons_self))
      (fun w' hw' => by simpa using hlt w' (List.mem_cons_of_mem _ hw')) (by simp)
    rcases hor : orFold base w [] ws with ⟨gs, out⟩
    rw [hor] at h
    rcases h with ⟨hlen, hmono, hout, heval⟩
    refine ⟨by simp [hlen], hmono, hout, fun W hWlen => ?_⟩
    simpa [Circuit.wires, List.any_cons] using heval W hWlen

private def fiberList (off : ℕ) {a b : ℕ} (f : Fin a → Fin b) (k : ℕ) : List ℕ :=
  (List.finRange a).filterMap (fun u => if (f u).val = k then some (off + u.val) else none)

private theorem fiberList_sum {a b : ℕ} (off : ℕ) (f : Fin a → Fin b) (l : List (Fin a)) :
    ∑ k ∈ Finset.range b, (l.filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length = l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hsplit : ∀ k, ((x :: t).filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length =
        (if (f x).val = k then 1 else 0) +
        (t.filterMap (fun u => if (f u).val = k then some (off + u.val) else none)).length := by
      intro k; by_cases h : (f x).val = k <;> simp [h, Nat.add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    have hmem : (f x).val ∈ Finset.range b := Finset.mem_range.mpr (f x).isLt
    simp [Finset.sum_ite_eq, hmem, Nat.add_comm]

private def buildFibers (base0 off : ℕ) {a b : ℕ} (f : Fin a → Fin b) : ℕ → List Gate × List ℕ
  | 0 => ([], [])
  | k + 1 =>
    let (gs, ws) := buildFibers base0 off f k
    let (gsK, wK) := orChain (base0 + gs.length) (fiberList off f k)
    (gs ++ gsK, ws ++ [wK])

private theorem buildFibers_spec (base0 off : ℕ) {a b : ℕ} (f : Fin a → Fin b)
    (hf : Function.Surjective f) (hoff : off + a ≤ base0) (k : ℕ) (hk : k ≤ b) :
    let (gs, ws) := buildFibers base0 off f k
    gs.length + k = ∑ i ∈ Finset.range k, (fiberList off f i).length ∧
    ws.length = k ∧
    (∀ w ∈ ws, w < base0 + gs.length) ∧
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
    ∀ (W : List Bool), W.length = base0 →
      ∀ (i : ℕ), i < k →
        ((⟨gs, 0⟩ : Circuit).wires W).getD (ws.getD i 0) false =
          (fiberList off f i).any (fun idx => W.getD idx false) := by
  induction k with
  | zero => simp [buildFibers]
  | succ k ih =>
    have ih' := ih (by omega)
    rcases hbf : buildFibers base0 off f k with ⟨gs, ws⟩
    rw [hbf] at ih'
    rcases ih' with ⟨hlen_gs, hlen_ws, hws_lt, hmono_gs, heval_gs⟩
    obtain ⟨u0, hu0⟩ := hf ⟨k, by omega⟩
    have hne : fiberList off f k ≠ [] := by
      intro hemp
      have hmem : off + u0.val ∈ fiberList off f k := by
        simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨u0, by simp [hu0]⟩
      rw [hemp] at hmem; simp at hmem
    have hlt : ∀ w ∈ fiberList off f k, w < base0 + gs.length := by
      intro w hw
      simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and] at hw
      rcases hw with ⟨u, hu⟩
      split_ifs at hu with h
      · simp at hu; omega
    have hpos : 1 ≤ (fiberList off f k).length := List.length_pos_of_ne_nil hne
    have hor := orChain_spec (base0 + gs.length) (fiberList off f k) hne hlt
    rcases hoc : orChain (base0 + gs.length) (fiberList off f k) with ⟨gsK, wK⟩
    rw [hoc] at hor
    rcases hor with ⟨hlen_K, hmono_K, hwK_lt, heval_K⟩
    simp only [buildFibers, hbf, hoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, Finset.sum_range_succ]; omega
    · simp [hlen_ws]
    · intro w hw
      rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := hws_lt w hw; rw [List.length_append]; omega
      · rw [List.length_append]; omega
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hmono_gs g hg
      · exact hmono_K g hg
    · intro W hWlen i hi
      by_cases hik : i < k
      · have hget_w : (ws ++ [wK]).getD i 0 = ws.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < ws.length)]
        rw [hget_w]
        have hw_lt : ws.getD i 0 < W.length + gs.length := by
          rw [hWlen]
          have hmem : ws.getD i 0 ∈ ws := by
            rw [show ws.getD i 0 = ws[i] by simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]]
            exact List.getElem_mem _
          exact hws_lt _ hmem
        rw [wires_getD_prefix gs gsK W _ hw_lt]
        exact heval_gs W hWlen i hik
      · have hieq : i = k := by omega
        subst hieq
        have hget_w : (ws ++ [wK]).getD i 0 = wK := by
          rw [← hlen_ws, List.getD_eq_getElem?_getD]; simp
        rw [hget_w]
        set W1 := (⟨gs, 0⟩ : Circuit).wires W
        have hW1len : W1.length = base0 + gs.length := by rw [wires_length, hWlen]
        have hwa : (⟨gs ++ gsK, 0⟩ : Circuit).wires W = (⟨gsK, 0⟩ : Circuit).wires W1 := by
          simp [W1, Circuit.wires, List.foldl_append]
        rw [hwa, heval_K W1 hW1len]
        apply list_any_congr
        intro idx hidx
        have hidx_lt : idx < base0 := by
          simp only [fiberList, List.mem_filterMap, List.mem_finRange, true_and] at hidx
          rcases hidx with ⟨u, hu⟩
          split_ifs at hu with h
          · simp at hu; omega
        have h1 := wires_getD_prefix [] gs W idx (by simpa [hWlen] using hidx_lt)
        simpa [W1, Circuit.wires] using h1

end PEqualNP.Outside.L_meta_25454.Fiber

open PEqualNP.Outside.L_meta_25454.Fiber

theorem PEqualNP.Outside.L_meta_25454.Fiber.maps : (∀ (n m n0 m0 s t : ℕ) (Q : Fin n0 → Fin m0 → Bool) (f : Fin n → Fin n0) (g : Fin m → Fin m0), Function.Surjective f → Function.Surjective g → (PEqualNP.Represents.RepSizeAtMost Q s → PEqualNP.Represents.RepSizeAtMost (fun (u : Fin n) (v : Fin m) => Q (f u) (g v)) (s + (n - n0) + (m - m0))) ∧ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ t ∧ PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => Q (f u) (g v)) C) → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C' ∧ C'.size ≤ t ∧ PEqualNP.Represents.Represents Q C')) := by
  intro n m n0 m0 s t Q f g hf hg
  constructor
  ·
    rintro ⟨C, hmonoC, hsizeC, hrepC⟩
    have hbfL := buildFibers_spec (n + m) 0 f hf (by omega) n0 le_rfl
    rcases hL : buildFibers (n + m) 0 f n0 with ⟨gsL, wsL⟩
    rw [hL] at hbfL
    rcases hbfL with ⟨hlen_gsL, hlen_wsL, hwsL_lt, hmono_gsL, heval_gsL⟩
    have hsumL : ∑ i ∈ Finset.range n0, (fiberList 0 f i).length = n := by
      simpa [fiberList] using fiberList_sum 0 f (List.finRange n)
    have hgsL_len : gsL.length = n - n0 := by omega
    have hbfR := buildFibers_spec (n + m + gsL.length) n g hg (by omega) m0 le_rfl
    rcases hR : buildFibers (n + m + gsL.length) n g m0 with ⟨gsR, wsR⟩
    rw [hR] at hbfR
    rcases hbfR with ⟨hlen_gsR, hlen_wsR, hwsR_lt, hmono_gsR, heval_gsR⟩
    have hsumR : ∑ i ∈ Finset.range m0, (fiberList n g i).length = m := by
      simpa [fiberList] using fiberList_sum n g (List.finRange m)
    have hgsR_len : gsR.length = m - m0 := by omega
    let base2 := n + m + gsL.length + gsR.length
    let ρ : ℕ → ℕ := fun i =>
      if i < n0 then wsL.getD i 0
      else if i < n0 + m0 then wsR.getD (i - n0) 0
      else i - (n0 + m0) + base2
    let gsC : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map ρ⟩)
    refine ⟨(⟨gsL ++ gsR ++ gsC, ρ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [List.mem_append, gsC, List.mem_map] at hgt
      rcases hgt with (h | h) | ⟨gt0, hgt0, rfl⟩
      · exact hmono_gsL gt h
      · exact hmono_gsR gt h
      · have ⟨hop, hlen⟩ := hmonoC gt0 hgt0
        exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, List.length_append, gsC, List.length_map]
      simp only [Circuit.size] at hsizeC
      omega
    · intro u v
      simp only [Circuit.eval]
      set W1 := (⟨gsL, 0⟩ : Circuit).wires (oneEach u v)
      have hW1len : W1.length = n + m + gsL.length := by rw [wires_length, oneEach_length]
      set W2 := (⟨gsL ++ gsR, 0⟩ : Circuit).wires (oneEach u v)
      have hW2eq : W2 = (⟨gsR, 0⟩ : Circuit).wires W1 := by
        simp [W2, W1, Circuit.wires, List.foldl_append]
      have hW2len : W2.length = base2 := by rw [wires_length, oneEach_length, List.length_append]; omega
      have hwa : (⟨gsL ++ gsR ++ gsC, ρ C.output⟩ : Circuit).wires (oneEach u v) =
          (⟨gsC, 0⟩ : Circuit).wires W2 := by
        simp [W2, Circuit.wires, List.foldl_append]
      rw [hwa]
      have hsim := map_gates_sim (n0 + m0) (base2 + C.gates.length) ρ C.gates
        (oneEach (f u) (g v)) W2 (oneEach_length (f u) (g v)) (by rw [hW2len])
        (fun i hi => by
          left
          by_cases hi1 : i < n0
          · have hρ : ρ i = wsL.getD i 0 := by simp [ρ, hi1]
            rw [hρ]
            have hmem : wsL.getD i 0 ∈ wsL := by
              rw [show wsL.getD i 0 = wsL[i] by simp [List.getD_eq_getElem?_getD, show i < wsL.length by omega]]
              exact List.getElem_mem _
            have hlt : wsL.getD i 0 < n + m + gsL.length := hwsL_lt _ hmem
            refine ⟨by rw [hW2len]; omega, ?_⟩
            rw [show W2.getD (wsL.getD i 0) false = W1.getD (wsL.getD i 0) false from
              wires_getD_prefix gsL gsR (oneEach u v) _ (by rw [oneEach_length]; exact hlt)]
            rw [heval_gsL (oneEach u v) (oneEach_length u v) i hi1]
            rw [oneEach_getD_left (f u) (g v) i hi1]
            apply Bool.eq_iff_iff.mpr
            simp only [fiberList, List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and,
              decide_eq_true_eq, zero_add]
            constructor
            · rintro ⟨w, ⟨u', hu'⟩, hw⟩
              split_ifs at hu' with h
              · simp at hu'; subst hu'
                rw [oneEach_getD_left u v u'.val u'.isLt] at hw
                simp at hw
                have huu : u = u' := Fin.ext hw
                subst huu; exact h
            · intro hfu
              exact ⟨u.val, ⟨u, by simp [hfu]⟩, by rw [oneEach_getD_left u v u.val u.isLt]; simp⟩
          · have hi2 : i < n0 + m0 := hi
            have hρ : ρ i = wsR.getD (i - n0) 0 := by simp [ρ, hi1, hi2]
            rw [hρ]
            have hmem : wsR.getD (i - n0) 0 ∈ wsR := by
              rw [show wsR.getD (i - n0) 0 = wsR[i - n0] by simp [List.getD_eq_getElem?_getD, show i - n0 < wsR.length by omega]]
              exact List.getElem_mem _
            have hlt : wsR.getD (i - n0) 0 < base2 := hwsR_lt _ hmem
            refine ⟨by rw [hW2len]; exact hlt, ?_⟩
            rw [hW2eq, heval_gsR W1 hW1len (i - n0) (by omega)]
            have hsub : n0 + (i - n0) = i := by omega
            rw [← hsub, oneEach_getD_right (f u) (g v) (i - n0) (by omega)]
            apply Bool.eq_iff_iff.mpr
            simp only [fiberList, List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and,
              decide_eq_true_eq]
            constructor
            · rintro ⟨w, ⟨v', hv'⟩, hw⟩
              split_ifs at hv' with h
              · simp at hv'; subst hv'
                have hw1 : W1.getD (n + v'.val) false = (oneEach u v).getD (n + v'.val) false := by
                  have hpre := wires_getD_prefix [] gsL (oneEach u v) (n + v'.val) (by rw [oneEach_length]; omega)
                  simpa [W1, Circuit.wires] using hpre
                rw [hw1, oneEach_getD_right u v v'.val v'.isLt] at hw
                simp at hw
                have hvv : v = v' := Fin.ext hw
                subst hvv; simp at h; exact h
            · intro hgv
              refine ⟨n + v.val, ⟨v, by simp [hgv]⟩, ?_⟩
              have hw1 : W1.getD (n + v.val) false = (oneEach u v).getD (n + v.val) false := by
                have hpre := wires_getD_prefix [] gsL (oneEach u v) (n + v.val) (by rw [oneEach_length]; omega)
                simpa [W1, Circuit.wires] using hpre
              rw [hw1, oneEach_getD_right u v v.val v.isLt]; simp)
        (fun i hi => by
          have h1 : ¬ i < n0 := by omega
          have h2 : ¬ i < n0 + m0 := by omega
          simp [ρ, h1, h2, hW2len])
      rw [hsim C.output]
      exact hrepC (f u) (g v)
  ·
    rintro ⟨C, hfanC, hsizeC, hrepC⟩
    classical
    let fi : Fin n0 → Fin n := fun u0 => Classical.choose (hf u0)
    let gi : Fin m0 → Fin m := fun v0 => Classical.choose (hg v0)
    have hfi : ∀ u0, f (fi u0) = u0 := fun u0 => Classical.choose_spec (hf u0)
    have hgi : ∀ v0, g (gi v0) = v0 := fun v0 => Classical.choose_spec (hg v0)
    let bad := n0 + m0 + C.gates.length
    let σ : ℕ → ℕ := fun i =>
      if h1 : i < n then
        if h2 : ∃ u0 : Fin n0, (fi u0).val = i then (Classical.choose h2).val else bad
      else if h3 : i < n + m then
        if h4 : ∃ v0 : Fin m0, (gi v0).val = i - n then n0 + (Classical.choose h4).val else bad
      else i - (n + m) + (n0 + m0)
    let gs' : List Gate := C.gates.map (fun gt => ⟨gt.op, gt.inputs.map σ⟩)
    refine ⟨(⟨gs', σ C.output⟩ : Circuit), ?_, ?_, ?_⟩
    · intro gt hgt
      simp only [gs', List.mem_map] at hgt
      rcases hgt with ⟨gt0, hgt0, rfl⟩
      have ⟨hop, hlen⟩ := hfanC gt0 hgt0
      exact ⟨hop, by simpa using hlen⟩
    · simp only [Circuit.size, gs', List.length_map]
      exact hsizeC
    · intro u0 v0
      simp only [Circuit.eval]
      have hsim := map_gates_sim (n + m) bad σ C.gates (oneEach (fi u0) (gi v0)) (oneEach u0 v0)
        (oneEach_length (fi u0) (gi v0)) (by rw [oneEach_length])
        (fun i hi => by
          by_cases h1 : i < n
          · by_cases h2 : ∃ u' : Fin n0, (fi u').val = i
            · left
              have hσ : σ i = (Classical.choose h2).val := by simp [σ, h1, h2]
              rw [hσ]
              set u' := Classical.choose h2
              have hu' : (fi u').val = i := Classical.choose_spec h2
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              rw [oneEach_getD_left u0 v0 u'.val u'.isLt, oneEach_getD_left (fi u0) (gi v0) i h1]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : u0 = u' := Fin.ext heq; subst h0; exact hu'
              · intro heq
                have hfi_eq : fi u0 = fi u' := Fin.ext (heq.trans hu'.symm)
                have := congrArg f hfi_eq
                rw [hfi, hfi] at this
                exact congrArg Fin.val this
            · right
              have hσ : σ i = bad := by simp [σ, h1, h2]
              rw [hσ, oneEach_getD_left (fi u0) (gi v0) i h1]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h2 ⟨u0, heq⟩
          · have h3 : i < n + m := hi
            by_cases h4 : ∃ v' : Fin m0, (gi v').val = i - n
            · left
              have hσ : σ i = n0 + (Classical.choose h4).val := by simp [σ, h1, h3, h4]
              rw [hσ]
              set v' := Classical.choose h4
              have hv' : (gi v').val = i - n := Classical.choose_spec h4
              refine ⟨by rw [oneEach_length]; omega, ?_⟩
              have hsub : n + (i - n) = i := by omega
              rw [oneEach_getD_right u0 v0 v'.val v'.isLt, ← hsub,
                  oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro heq; have h0 : v0 = v' := Fin.ext heq; subst h0; exact hv'
              · intro heq
                have hgi_eq : gi v0 = gi v' := Fin.ext (heq.trans hv'.symm)
                have := congrArg g hgi_eq
                rw [hgi, hgi] at this
                exact congrArg Fin.val this
            · right
              have hσ : σ i = bad := by simp [σ, h1, h3, h4]
              have hsub : n + (i - n) = i := by omega
              rw [hσ, ← hsub, oneEach_getD_right (fi u0) (gi v0) (i - n) (by omega)]
              refine ⟨le_rfl, ?_⟩
              simp only [decide_eq_false_iff_not]
              intro heq; exact h4 ⟨v0, heq⟩)
        (fun i hi => by
          have h1 : ¬ i < n := by omega
          have h3 : ¬ i < n + m := by omega
          simp [σ, h1, h3, oneEach_length])
      have hres := hsim C.output
      change ((⟨gs', σ C.output⟩ : Circuit).wires (oneEach u0 v0)).getD (σ C.output) false =
        C.eval (oneEach (fi u0) (gi v0)) at hres
      rw [hres, hrepC (fi u0) (gi v0)]; dsimp only; rw [hfi, hgi]

namespace PEqualNP.Outside.L_meta_25454
def Good {n : Nat} (A : Fin n → Fin n → Bool) :=
  ∀ s, RepSizeAtMost (fun u v => !A u v) s → RepSizeAtMost A (s+(2*n-4))
theorem fiberLift {n k : Nat} (hk : 3≤k) (hr : k≤n) (Q : Fin k → Fin k → Bool)
    (r c : Fin n → Fin k) (h1 : Function.Surjective r) (h2 : Function.Surjective c)
    (hq : Good Q) : Good (fun i j => Q (r i) (c j)) := by
  intro s hs
  have base : RepSizeAtMost (fun i j => !Q i j) s :=
    (Fiber.maps n n k k 0 s (fun i j => !Q i j) r c h1 h2).2 hs
  have lift := (Fiber.maps n n k k (s+(2*k-4)) 0 Q r c h1 h2).1 (hq s base)
  have he : s+(2*k-4)+(n-k)+(n-k)=s+(2*n-4) := by omega
  rwa [he] at lift
end PEqualNP.Outside.L_meta_25454

namespace PEqualNP.Outside.L_meta_25454

-- FRAGMENT fold    DEPENDS: (none)
-- Wire list as a fold over the gate list. C.wires x = W C.gates x (rfl), C.eval x = (W C.gates x).getD C.output false.
-- Exports:
--   def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
--   def W (gs : List Gate) (w : List Bool) := gs.foldl step w
--   wires_W C x : C.wires x = W C.gates x
--   eval_W C x : C.eval x = (W C.gates x).getD C.output false
--   circuitFun_W n C x : circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false
--   W_nil, W_cons : W (g :: gs) w = W gs (step w g), W_single : W [g] w = step w g
--   W_append : W (a ++ b) w = W b (W a w),  W_snoc : W (gs ++ [g]) w = step (W gs w) g
--   W_split j : W gs w = W (gs.drop j) (W (gs.take j) w)
--   step_len : (step w g).length = w.length + 1,  W_length : (W gs w).length = w.length + gs.length
--   getD_app_lt (i < l.length) : (l ++ l2).getD i false = l.getD i false
--   getD_app_len : (l ++ [v]).getD l.length false = v
--   getD_ge (l.length <= i) : l.getD i false = false
--   step_lt (i < w.length) : (step w g).getD i false = w.getD i false
--   step_last (k = w.length) : (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false)
--   W_prefix (i < w.length) : (W gs w).getD i false = w.getD i false
--   W_ge (w.length + gs.length <= i) : (W gs w).getD i false = false
--   W_snoc_getD : (W (gs ++ [g]) w).getD t false = if t = w.length + gs.length then (eval of g on W gs w) else (W gs w).getD t false
--   W_gate (j < gs.length) : (W gs w).getD (w.length + j) false
--        = gs[j].op.eval (gs[j].inputs.map fun i => if i < w.length + j then (W gs w).getD i false else false)
--   W_gate_pre (gs = pre ++ g :: post) : (W gs w).getD (w.length + pre.length) false = g.op.eval (g.inputs.map fun i => (W pre w).getD i false)
--   ofFn_getD (u < n) : (List.ofFn x).getD u false = x u
--   ofFn_getD_ge (n <= u) : (List.ofFn x).getD u false = false
--   split_gates (j < gs.length) : exists pre post, gs = pre ++ gs[j] :: post and pre.length = j
--   split2 (gs[j]? = some g) : exists pre post, pre.length = j, gs = pre ++ g :: post, and for all g2, gs.set j g2 = pre ++ g2 :: post
--   step_congr : same gate value on P gives same step
--   gateAt_eq (j < C.gates.length) : gateAt C j = C.gates[j],  gateAt_mem : gateAt C j in C.gates
--   gateAt_ge (C.gates.length <= j) : gateAt C j = (OR of nothing)
--   getElem?_gateAt : C.gates[j]? = some g -> gateAt C j = g and j < C.gates.length
--   eval_and_iff : GateOp.and.eval (l.map f) = true iff all i in l, f i = true
--   eval_or_iff : GateOp.or.eval (l.map f) = true iff exists i in l, f i = true
--   eval_and2 / eval_or2 : GateOp.and.eval [a, b] = (a and b) / GateOp.or.eval [a, b] = (a or b);  eval_or1 / eval_and1 : one operand copies it
-- Use: rewrite C.wires/eval/circuitFun into W, split the gate list at the changed gate with split2,
-- then compare W post (step P g1) with W post (step P g2) (W_prefix for wires below, W_gate for gate wires).

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl

-- FRAGMENT mono    DEPENDS: fold
-- Wire values val, gate-by-gate value equations, monotonicity of AND/OR circuits, Monotone2 / IsAO2 facts,
-- minimal true points.
-- Exports:
--   def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false     (val C x u = (W C.gates x).getD u false by rfl)
--   eval_eq_val : C.eval x = val C x C.output ;  circuitFun_val : circuitFun n C x = val C (List.ofFn x) C.output
--   val_input (hx : x.length = n) (hu : u < n) : val C x u = x.getD u false
--   val_ofFn (u : Fin n) : val C (List.ofFn x) u.val = x u ;  val_ofFn_lt (hu : u < n) : val C (List.ofFn x) u = x (u, hu)
--   val_ge (hx : x.length = n) (hu : n + C.gates.length <= u) : val C x u = false
--   val_gate (hx : x.length = n) (hj : j < C.gates.length) :
--       val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => if i < n + j then val C x i else false)
--   val_gate_rb : same, without the if, when every input i of gate j has i < n + j (ReadsBack)
--   val_or  (op = or)  : val C x (n + r) = true iff exists i in inputs, i < n + r and val C x i = true
--   val_and (op = and) : val C x (n + r) = true iff all i in inputs, i < n + r and val C x i = true
--   and_val (IsAO2, op = and) : val C x (n + j) = (val of input 0 && val of input 1)  (inputs.getD 0 0 / getD 1 0)
--   or_val  (IsAO2, op = or)  : val C x (n + j) = (val of input 0 || val of input 1)
--   def OpMono R : AND and OR are monotone for relation R on Bool ;  opMono_eq : OpMono Eq ;  opMono_imp : OpMono (a = true -> b = true)
--   andOrOnly_of_monotone2 : Monotone2 C -> AndOrOnly C ;  andOrOnly_of_isAO2 : IsAO2 n C -> AndOrOnly C
--   mono (AndOrOnly C) (x <= y pointwise) : for all w, val C (ofFn x) w = true -> val C (ofFn y) w = true
--   circuitFun_mono (AndOrOnly C) (x <= y) : circuitFun n C x = true -> circuitFun n C y = true
--   monotone2_len : Monotone2 C -> g in C.gates -> g.inputs.length <= 2 ;  isAO2_len : IsAO2 n C -> g in C.gates -> g.inputs.length = 2
--   isAO2_rb : IsAO2 n C -> j < C.gates.length -> i in (gateAt C j).inputs -> i < n + j
--   def tr y : Finset of true coordinates ;  tr_lt : z < y strictly -> (tr z).card < (tr y).card
--   exists_min F x (F x = true) : exists y <= x, F y = true and every z < y (z <= y, z ne y) has F z = false
-- Use: induction on the wire index w (Nat.strong_induction_on) with val_input / val_ge / val_gate to compare two runs.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

theorem opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

theorem opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

theorem val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

theorem val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

theorem andOrOnly_of_monotone2 {C : Circuit} (h : Monotone2 C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := by
  intro g hg
  have h1 := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact h1

theorem andOrOnly_of_isAO2 {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := h.1

theorem monotone2_len {C : Circuit} (h : Monotone2 C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length ≤ 2 := (h g hg).2

theorem isAO2_len {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length = 2 := h.2.2 g hg

theorem isAO2_rb {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) {i : ℕ} (hi : i ∈ (gateAt C j).inputs) : i < n + j :=
  h.2.1 j hj i hi

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

theorem circuitFun_mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (h : circuitFun n C x = true) : circuitFun n C y = true :=
  mono n C hAO x y hxy C.output h

theorem and_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) &&
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

theorem or_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) ||
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

def tr {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)

theorem tr_lt {n : ℕ} (z y : Fin n → Bool) (hzy : ∀ i, z i = true → y i = true) (hne : z ≠ y) :
    (tr z).card < (tr y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hzy i hi
  · intro heq
    apply hne
    funext i
    have h : i ∈ tr z ↔ i ∈ tr y := by rw [heq]
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem exists_min {n : ℕ} (F : (Fin n → Bool) → Bool) (x : Fin n → Bool) (hx : F x = true) :
    ∃ y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧ F y = true ∧
      ∀ z : Fin n → Bool, (∀ i, z i = true → y i = true) → z ≠ y → F z = false := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun y => F y = true ∧ ∀ i, y i = true → x i = true)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S (fun y => (tr y).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  refine ⟨y, hyS.2, hyS.1, ?_⟩
  intro z hzy hne
  cases hz : F z
  · rfl
  · exfalso
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, fun i hi => hyS.2 i (hzy i hi)⟩
    have h1 := hmin z hzS
    have h2 := tr_lt z y hzy hne
    omega

-- FRAGMENT agree    DEPENDS: fold mono
-- Two runs (two gate lists, two inputs) agree on every wire outside a set P of changed wires, provided each
-- unchanged gate computes the same value whenever its earlier wires agree outside P; cone versions.
-- Exports:
--   def ag_gat gs k := gs.getD k (OR of nothing)   (gateAt C k = ag_gat C.gates k by rfl)
--   def ag_val g w := g.op.eval (g.inputs.map fun q => w.getD q false)   (step w g = w ++ [ag_val g w] by rfl)
--   ag_gat_eq (k < gs.length) : ag_gat gs k = gs[k] ;  ag_gat_of (gs[k]? = some g) : ag_gat gs k = g
--   ag_gat_set_eq (i < gs.length) : ag_gat (gs.set i g) i = g ;  ag_gat_set_ne (k ne i) : ag_gat (gs.set i g) k = ag_gat gs k
--   ag_W_take (k <= gs.length) (q < x.length + k) : (W (gs.take k) x) at q = (W gs x) at q
--   ag_W_fix (k < gs.length) (inputs of gate k below x.length + k) : (W gs x) at (x.length + k) = ag_val (ag_gat gs k) (W gs x)
--   agree_stepP : one step keeps agreement outside P if the new wire is in P or the two new values agree
--   agreeP2 x x2 gs gs2 P (x2.length = x.length) (gs2.length = gs.length) (x2, x agree outside P)
--       (hstep: for k < gs.length with not P (x.length + k), agreement outside P of the runs of gs2.take k, gs.take k
--        implies ag_val (ag_gat gs2 k) on run2 = ag_val (ag_gat gs k) on run1) :
--       for all k <= gs.length, q not in P : (W (gs2.take k) x2) at q = (W (gs.take k) x) at q
--   agreeP2_full : same, conclusion for the full runs: (W gs2 x2) at q = (W gs x) at q for q not in P
--   agreeP_full x gs gs2 P (same input x) : as agreeP2_full (the 2920 form)
--   agree_full x gs gs2 i m p (p = x.length + i) (gates equal except i, m) (only gate m reads p)
--       (gate m values agree when runs agree off p) : for all q ne p, (W gs2 x) at q = (W gs x) at q
--   agree_closed x x2 gs gs2 B (lengths) (inputs agree off B) (gate k with wire not in B is unchanged)
--       (gate k with wire not in B reads only wires not in B) : (W gs2 x2) at q = (W gs x) at q for q not in B
--   def ag_rd L gs z w : exists k < gs.length, w = L + k and z is an input of ag_gat gs k   (z is read by wire w)
--   agree_cone x x2 gs y (x2.length = x.length) (x2, x agree on every input q < x.length that reaches y
--       by Relation.ReflTransGen (ag_rd x.length gs)) : (W gs x2) at y = (W gs x) at y
--   agree_cone_val n C x x2 y (x2 t = x t for every t : Fin n reaching y) : val C (ofFn x2) y = val C (ofFn x) y
--   agree_except_one n C x x2 u y (x2 t = x t for t ne u) (u does not reach y) : val C (ofFn x2) y = val C (ofFn x) y
--   agree_ofFn x y k (agree off k) (i ne k) : (List.ofFn x) at i = (List.ofFn y) at i
--   ag_rb_core : read-back bound of a gate list survives changing gates i and m if the new gates i, m read back
-- Use: for a local rewrite (gs2 = gs with a few gates set), apply agreeP_full or agree_closed with P = the changed
-- wires, prove the changed gate values by hand (ag_W_take / ag_W_fix), and evaluate the output (not in P).

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def ag_gat (gs : List Gate) (k : ℕ) : Gate := gs.getD k ⟨GateOp.or, []⟩

def ag_val (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map fun q => w.getD q false)

theorem ag_gat_eq (gs : List Gate) (k : ℕ) (hk : k < gs.length) : ag_gat gs k = gs[k] :=
  List.getD_eq_getElem _ _ hk

theorem ag_gat_set_eq (gs : List Gate) (i : ℕ) (g : Gate) (hi : i < gs.length) :
    ag_gat (gs.set i g) i = g := by
  unfold ag_gat
  rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi)]
  simp

theorem ag_gat_set_ne (gs : List Gate) (i k : ℕ) (g : Gate) (h : k ≠ i) :
    ag_gat (gs.set i g) k = ag_gat gs k := by
  unfold ag_gat
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem ag_gat_of (gs : List Gate) (k : ℕ) (g : Gate) (h : gs[k]? = some g) : ag_gat gs k = g := by
  unfold ag_gat
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem ag_W_take (gs : List Gate) (x : List Bool) (k q : ℕ) (hk : k ≤ gs.length)
    (hq : q < x.length + k) :
    (W (gs.take k) x).getD q false = (W gs x).getD q false := by
  have e : W gs x = W (gs.drop k) (W (gs.take k) x) := by
    rw [← W_append, List.take_append_drop]
  rw [e, W_prefix (gs.drop k) (W (gs.take k) x) q
    (by rw [W_length, List.length_take]; omega)]

theorem ag_W_fix (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k < gs.length)
    (hr : ∀ q ∈ (ag_gat gs k).inputs, q < x.length + k) :
    (W gs x).getD (x.length + k) false = ag_val (ag_gat gs k) (W gs x) := by
  have e : W gs x = W (gs.drop (k + 1)) (step (W (gs.take k) x) (ag_gat gs k)) := by
    rw [ag_gat_eq gs k hk, ← W_cons, ← List.drop_eq_getElem_cons hk, ← W_append,
      List.take_append_drop]
  have hl : (W (gs.take k) x).length = x.length + k := by
    rw [W_length, List.length_take]; omega
  have h2 : (step (W (gs.take k) x) (ag_gat gs k)).getD (x.length + k) false
      = ag_val (ag_gat gs k) (W (gs.take k) x) := by
    show ((W (gs.take k) x) ++ [ag_val (ag_gat gs k) (W (gs.take k) x)]).getD (x.length + k) false = _
    rw [← hl]
    exact getD_app_len _ _
  conv_lhs => rw [e]
  rw [W_prefix _ _ _ (by rw [step_len]; omega), h2]
  unfold ag_val
  congr 1
  apply List.map_congr_left
  intro q hq
  exact ag_W_take gs x k q (le_of_lt hk) (hr q hq)

theorem agree_stepP (w w' : List Bool) (g g' : Gate) (P : ℕ → Prop) (hl : w'.length = w.length)
    (h : ∀ q, ¬ P q → w'.getD q false = w.getD q false)
    (hv : P w.length ∨ ag_val g' w' = ag_val g w) :
    ∀ q, ¬ P q → (step w' g').getD q false = (step w g).getD q false := by
  intro q hq
  show (w' ++ [ag_val g' w']).getD q false = (w ++ [ag_val g w]).getD q false
  by_cases h1 : q < w.length
  · rw [getD_app_lt w' _ q (by omega), getD_app_lt w _ q h1]
    exact h q hq
  · by_cases h2 : q = w.length
    · have e1 : (w ++ [ag_val g w]).getD q false = ag_val g w := by
        rw [h2]; exact getD_app_len w _
      have e2 : (w' ++ [ag_val g' w']).getD q false = ag_val g' w' := by
        rw [h2, ← hl]; exact getD_app_len w' _
      rw [e1, e2]
      rcases hv with hv | hv
      · rw [h2] at hq
        exact absurd hv hq
      · exact hv
    · have e1 : (w ++ [ag_val g w]).length ≤ q := by
        rw [List.length_append, List.length_singleton]; omega
      have e2 : (w' ++ [ag_val g' w']).length ≤ q := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none e1, List.getElem?_eq_none e2]

theorem agreeP2 (x x' : List Bool) (gs gs' : List Gate) (P : ℕ → Prop)
    (hx : x'.length = x.length) (hlen : gs'.length = gs.length)
    (hin : ∀ q, ¬ P q → x'.getD q false = x.getD q false)
    (hstep : ∀ k < gs.length, ¬ P (x.length + k) →
      (∀ q, ¬ P q → (W (gs'.take k) x').getD q false = (W (gs.take k) x).getD q false) →
      ag_val (ag_gat gs' k) (W (gs'.take k) x') = ag_val (ag_gat gs k) (W (gs.take k) x)) :
    ∀ k, k ≤ gs.length → ∀ q, ¬ P q →
      (W (gs'.take k) x').getD q false = (W (gs.take k) x).getD q false := by
  intro k
  induction k with
  | zero =>
    intro _ q hq
    simp only [List.take_zero]
    exact hin q hq
  | succ k ih =>
    intro hk
    have hk1 : k < gs.length := by omega
    have hk2 : k < gs'.length := by omega
    have IH := ih (by omega)
    rw [List.take_succ_eq_append_getElem hk1, List.take_succ_eq_append_getElem hk2,
      W_append, W_append, W_single, W_single, ← ag_gat_eq gs k hk1, ← ag_gat_eq gs' k hk2]
    have l1 : (W (gs.take k) x).length = x.length + k := by
      rw [W_length, List.length_take]; omega
    have l2 : (W (gs'.take k) x').length = x.length + k := by
      rw [W_length, List.length_take, hx]; omega
    refine agree_stepP _ _ _ _ P (by omega) IH ?_
    by_cases hP : P (x.length + k)
    · left
      rw [l1]
      exact hP
    · right
      exact hstep k hk1 hP IH

theorem agreeP2_full (x x' : List Bool) (gs gs' : List Gate) (P : ℕ → Prop)
    (hx : x'.length = x.length) (hlen : gs'.length = gs.length)
    (hin : ∀ q, ¬ P q → x'.getD q false = x.getD q false)
    (hstep : ∀ k < gs.length, ¬ P (x.length + k) →
      (∀ q, ¬ P q → (W (gs'.take k) x').getD q false = (W (gs.take k) x).getD q false) →
      ag_val (ag_gat gs' k) (W (gs'.take k) x') = ag_val (ag_gat gs k) (W (gs.take k) x)) :
    ∀ q, ¬ P q → (W gs' x').getD q false = (W gs x).getD q false := by
  intro q hq
  have h := agreeP2 x x' gs gs' P hx hlen hin hstep gs.length le_rfl q hq
  rwa [List.take_of_length_le (le_of_eq hlen), List.take_of_length_le le_rfl] at h

theorem agreeP_full (x : List Bool) (gs gs' : List Gate) (P : ℕ → Prop)
    (hlen : gs'.length = gs.length)
    (hstep : ∀ k < gs.length, ¬ P (x.length + k) →
      (∀ q, ¬ P q → (W (gs'.take k) x).getD q false = (W (gs.take k) x).getD q false) →
      ag_val (ag_gat gs' k) (W (gs'.take k) x) = ag_val (ag_gat gs k) (W (gs.take k) x)) :
    ∀ q, ¬ P q → (W gs' x).getD q false = (W gs x).getD q false :=
  agreeP2_full x x gs gs' P rfl hlen (fun _ _ => rfl) hstep

theorem agree_full (x : List Bool) (gs gs' : List Gate) (i m p : ℕ) (hp : p = x.length + i)
    (hlen : gs'.length = gs.length)
    (hsame : ∀ k, k ≠ i → k ≠ m → ag_gat gs' k = ag_gat gs k)
    (hread : ∀ k < gs.length, k ≠ m → p ∉ (ag_gat gs k).inputs)
    (hval : (∀ q, q ≠ p → (W (gs'.take m) x).getD q false = (W (gs.take m) x).getD q false) →
      ag_val (ag_gat gs' m) (W (gs'.take m) x) = ag_val (ag_gat gs m) (W (gs.take m) x)) :
    ∀ q, q ≠ p → (W gs' x).getD q false = (W gs x).getD q false := by
  refine agreeP_full x gs gs' (fun q => q = p) hlen ?_
  intro k hk hP IH
  have hP' : x.length + k ≠ p := hP
  have hki : k ≠ i := fun h => hP' (by omega)
  by_cases hkm : k = m
  · subst hkm
    exact hval IH
  · rw [hsame k hki hkm]
    unfold ag_val
    congr 1
    apply List.map_congr_left
    intro r hr
    apply IH
    intro hre
    have hre' : r = p := hre
    rw [hre'] at hr
    exact hread k hk hkm hr

theorem agree_closed (x x' : List Bool) (gs gs' : List Gate) (B : ℕ → Prop)
    (hx : x'.length = x.length) (hlen : gs'.length = gs.length)
    (hin : ∀ q, ¬ B q → x'.getD q false = x.getD q false)
    (hch : ∀ k < gs.length, ¬ B (x.length + k) → ag_gat gs' k = ag_gat gs k)
    (hrd : ∀ k < gs.length, ¬ B (x.length + k) → ∀ i ∈ (ag_gat gs k).inputs, ¬ B i) :
    ∀ q, ¬ B q → (W gs' x').getD q false = (W gs x).getD q false := by
  refine agreeP2_full x x' gs gs' B hx hlen hin ?_
  intro k hk hB IH
  rw [hch k hk hB]
  unfold ag_val
  congr 1
  apply List.map_congr_left
  intro i hi
  exact IH i (hrd k hk hB i hi)

def ag_rd (L : ℕ) (gs : List Gate) (z w : ℕ) : Prop :=
  ∃ k < gs.length, w = L + k ∧ z ∈ (ag_gat gs k).inputs

theorem agree_cone (x x' : List Bool) (gs : List Gate) (y : ℕ) (hx : x'.length = x.length)
    (h : ∀ q < x.length, Relation.ReflTransGen (ag_rd x.length gs) q y →
      x'.getD q false = x.getD q false) :
    (W gs x').getD y false = (W gs x).getD y false := by
  refine agree_closed x x' gs gs (fun q => ¬ Relation.ReflTransGen (ag_rd x.length gs) q y) hx rfl
    ?_ (fun _ _ _ => rfl) ?_ y (fun hn => hn Relation.ReflTransGen.refl)
  · intro q hq
    by_cases hql : q < x.length
    · exact h q hql (by by_contra hc; exact hq hc)
    · rw [getD_ge x' q (by omega), getD_ge x q (by omega)]
  · intro k hk hB i hi hn
    exact hB (fun hr => hn (Relation.ReflTransGen.head ⟨k, hk, rfl, hi⟩ hr))

theorem agree_cone_val (n : ℕ) (C : Circuit) (x x' : Fin n → Bool) (y : ℕ)
    (h : ∀ t : Fin n, Relation.ReflTransGen (ag_rd n C.gates) t.val y → x' t = x t) :
    val C (List.ofFn x') y = val C (List.ofFn x) y := by
  have hl : (List.ofFn x).length = n := List.length_ofFn
  have e := agree_cone (List.ofFn x) (List.ofFn x') C.gates y (by simp) (by
    intro q hq hr
    rw [hl] at hq hr
    rw [ofFn_getD x' q hq, ofFn_getD x q hq]
    exact h ⟨q, hq⟩ hr)
  exact e

theorem agree_except_one (n : ℕ) (C : Circuit) (x x' : Fin n → Bool) (u : Fin n)
    (hxu : ∀ t, t ≠ u → x' t = x t) (y : ℕ)
    (hu : ¬ Relation.ReflTransGen (ag_rd n C.gates) u.val y) :
    val C (List.ofFn x') y = val C (List.ofFn x) y :=
  agree_cone_val n C x x' y (fun t ht => hxu t (fun e => hu (by rw [← e]; exact ht)))

theorem agree_ofFn {m : ℕ} (x y : Fin m → Bool) (k : Fin m)
    (h : ∀ k1 : Fin m, k1 ≠ k → x k1 = y k1) (i : ℕ) (hi : i ≠ k.val) :
    (List.ofFn x).getD i false = (List.ofFn y).getD i false := by
  by_cases hlt : i < m
  · rw [ofFn_getD x i hlt, ofFn_getD y i hlt]
    exact h ⟨i, hlt⟩ (fun he => hi (congrArg Fin.val he))
  · rw [ofFn_getD_ge x i (by omega), ofFn_getD_ge y i (by omega)]

theorem ag_rb_core (n : ℕ) (gs G : List Gate) (i m : ℕ) (hlen : G.length = gs.length)
    (hRB : ∀ k < gs.length, ∀ q ∈ (ag_gat gs k).inputs, q < n + k)
    (hsame : ∀ k, k ≠ i → k ≠ m → ag_gat G k = ag_gat gs k)
    (hi : ∀ q ∈ (ag_gat G i).inputs, q < n + i)
    (hm : ∀ q ∈ (ag_gat G m).inputs, q < n + m) :
    ∀ k < G.length, ∀ q ∈ (ag_gat G k).inputs, q < n + k := by
  intro k hk q hq
  by_cases h1 : k = i
  · subst h1; exact hi q hq
  · by_cases h2 : k = m
    · subst h2; exact hm q hq
    · rw [hsame k h1 h2] at hq
      exact hRB k (by omega) q hq

-- FRAGMENT depcount    DEPENDS: fold mono agree
-- Dependency count: a circuit whose gates have fan-in at most k + 1 and whose output depends on m inputs
-- has at least (m - 1) / k gates (fan-in 2: m <= size + 1). Plus castAdd / natAdd facts for two input blocks.
-- Exports:
--   dc_dep_k n pre k (all g in pre, g.inputs.length <= k + 1) S : exists T, T.card <= k * pre.length + S.card and
--       for x y of length n agreeing on T, (W pre x).getD w false = (W pre y).getD w false for every w in S
--   dc_dep n pre (fan-in <= 2) S : same with T.card <= pre.length + S.card
--   dc_ne_of (a = true) (b = false) : a ne b
--   dc_sens_card (fan-in <= k + 1) (K : Finset (Fin n)) (each i in K sensitive: exists x y, circuitFun n C x ne
--       circuitFun n C y and x j = y j for all j ne i) : K.card <= k * C.size + 1
--   dc_sens_univ (fan-in <= k + 1) (every i : Fin n sensitive) : n <= k * C.size + 1
--   dc_sens2 (fan-in <= 2) K (sensitive) : K.card <= C.size + 1 ;  dc_sens2_univ : n <= C.size + 1
--   dc_sens_mono2 (Monotone2 C) (every i sensitive) : n <= C.size + 1 ;  dc_sens_ao2 (IsAO2 n C) : same
--   dc_cast_inj : Fin.castAdd L a = Fin.castAdd L b -> a = b ;  dc_nat_inj : Fin.natAdd P a = Fin.natAdd P b -> a = b
--   dc_nat_ne_cast a b : Fin.natAdd N a ne Fin.castAdd M b  (as Fin (N + M) with a : Fin M, b : Fin N)
--   dc_cast_ne_nat : Fin.castAdd M b ne Fin.natAdd N a
-- Use: for each input i build two inputs differing only at i with different circuitFun values (one accepted,
-- one rejected; dc_ne_of), then dc_sens2_univ / dc_sens_mono2 gives n <= C.size + 1.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem dc_dep_k (n : ℕ) (pre : List Gate) (k : ℕ) : (∀ g ∈ pre, g.inputs.length ≤ k + 1) →
    ∀ S : Finset ℕ, ∃ T : Finset ℕ, T.card ≤ k * pre.length + S.card ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i ∈ T, x.getD i false = y.getD i false) →
      ∀ w ∈ S, (W pre x).getD w false = (W pre y).getD w false := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro _ S
    exact ⟨S, by simp, fun x y _ _ h w hw => h w hw⟩
  | append_singleton pre g ih =>
    intro h2 S
    have h2p : ∀ g1 ∈ pre, g1.inputs.length ≤ k + 1 := fun g1 hg1 => h2 g1 (by simp [hg1])
    have hg : g.inputs.length ≤ k + 1 := h2 g (by simp)
    have key : ∀ (T : Finset ℕ) (S1 : Finset ℕ), (∀ w ∈ S, w ≠ n + pre.length → w ∈ S1) →
        (n + pre.length ∈ S → ∀ i ∈ g.inputs, i ∈ S1) →
        (∀ x y : List Bool, x.length = n → y.length = n →
          (∀ i ∈ T, x.getD i false = y.getD i false) →
          ∀ w ∈ S1, (W pre x).getD w false = (W pre y).getD w false) →
        ∀ x y : List Bool, x.length = n → y.length = n →
          (∀ i ∈ T, x.getD i false = y.getD i false) →
          ∀ w ∈ S, (W (pre ++ [g]) x).getD w false = (W (pre ++ [g]) y).getD w false := by
      intro T S1 hS1 hin hI x y hx hy hag w hw
      have hI2 := hI x y hx hy hag
      rw [W_snoc, W_snoc]
      have hlx : (W pre x).length = n + pre.length := by rw [W_length, hx]
      have hly : (W pre y).length = n + pre.length := by rw [W_length, hy]
      rcases lt_trichotomy w (n + pre.length) with hlt | heq | hgt
      · rw [step_lt _ _ _ (by omega), step_lt _ _ _ (by omega)]
        exact hI2 w (hS1 w hw (by omega))
      · rw [step_last _ _ _ (by omega), step_last _ _ _ (by omega)]
        have hmap : (g.inputs.map fun i => (W pre x).getD i false)
            = (g.inputs.map fun i => (W pre y).getD i false) :=
          List.map_congr_left (fun i hi => hI2 i (hin (heq ▸ hw) i hi))
        rw [hmap]
      · rw [getD_ge _ _ (by rw [step_len]; omega), getD_ge _ _ (by rw [step_len]; omega)]
    by_cases hm : (n + pre.length) ∈ S
    · obtain ⟨T, hT, hTv⟩ := ih h2p (S.erase (n + pre.length) ∪ g.inputs.toFinset)
      refine ⟨T, ?_, key T _ ?_ ?_ hTv⟩
      · have h1 := Finset.card_union_le (S.erase (n + pre.length)) g.inputs.toFinset
        have h3 := List.toFinset_card_le g.inputs
        have h4 := Finset.card_erase_of_mem hm
        have h5 : 0 < S.card := Finset.card_pos.mpr ⟨_, hm⟩
        rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
        omega
      · intro w hw hne
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hw⟩)
      · intro _ i hi
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
    · obtain ⟨T, hT, hTv⟩ := ih h2p S
      refine ⟨T, ?_, key T S (fun w hw _ => hw) (fun h => absurd h hm) hTv⟩
      rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
      omega

theorem dc_dep (n : ℕ) (pre : List Gate) (h2 : ∀ g ∈ pre, g.inputs.length ≤ 2) (S : Finset ℕ) :
    ∃ T : Finset ℕ, T.card ≤ pre.length + S.card ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i ∈ T, x.getD i false = y.getD i false) →
      ∀ w ∈ S, (W pre x).getD w false = (W pre y).getD w false := by
  obtain ⟨T, hT, hv⟩ := dc_dep_k n pre 1 h2 S
  exact ⟨T, by rw [Nat.one_mul] at hT; exact hT, hv⟩

theorem dc_ne_of {a b : Bool} (ha : a = true) (hb : b = false) : a ≠ b := by
  rw [ha, hb]; decide

theorem dc_sens_card {n : ℕ} (C : Circuit) (k : ℕ) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ k + 1)
    (K : Finset (Fin n))
    (hK : ∀ i ∈ K, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    K.card ≤ k * C.size + 1 := by
  obtain ⟨T, hT, hTv⟩ := dc_dep_k n C.gates k hfan {C.output}
  have hall : ∀ i ∈ K, i.val ∈ T := by
    intro i hi
    by_contra hk
    obtain ⟨x, y, hne, hxy⟩ := hK i hi
    have he := hTv (List.ofFn x) (List.ofFn y) (by simp) (by simp)
      (fun j hj => agree_ofFn x y i hxy j (fun h => hk (h ▸ hj))) C.output
      (Finset.mem_singleton_self _)
    exact hne he
  have hcard : K.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun i => i.val) (fun i hi => hall i hi)
      (fun a _ b _ h => Fin.ext h)
  rw [Finset.card_singleton] at hT
  show K.card ≤ k * C.gates.length + 1
  omega

theorem dc_sens_univ {n : ℕ} (C : Circuit) (k : ℕ) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ k + 1)
    (hK : ∀ i : Fin n, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    n ≤ k * C.size + 1 := by
  have h := dc_sens_card C k hfan Finset.univ (fun i _ => hK i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem dc_sens2 {n : ℕ} (C : Circuit) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (K : Finset (Fin n))
    (hK : ∀ i ∈ K, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    K.card ≤ C.size + 1 := by
  have h := dc_sens_card C 1 hfan K hK
  rw [Nat.one_mul] at h
  exact h

theorem dc_sens2_univ {n : ℕ} (C : Circuit) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hK : ∀ i : Fin n, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    n ≤ C.size + 1 := by
  have h := dc_sens_univ C 1 hfan hK
  rw [Nat.one_mul] at h
  exact h

theorem dc_sens_mono2 {n : ℕ} (C : Circuit) (hC : Monotone2 C)
    (hK : ∀ i : Fin n, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    n ≤ C.size + 1 :=
  dc_sens2_univ C (fun _ hg => monotone2_len hC hg) hK

theorem dc_sens_ao2 {n : ℕ} (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C)
    (hK : ∀ i : Fin n, ∃ x y : Fin n → Bool, circuitFun n C x ≠ circuitFun n C y ∧
      ∀ j : Fin n, j ≠ i → x j = y j) :
    n ≤ C.size + 1 :=
  dc_sens2_univ C (fun _ hg => le_of_eq (isAO2_len hC hg)) hK

theorem dc_cast_inj {P L : ℕ} {a b : Fin P} (h : Fin.castAdd L a = Fin.castAdd L b) : a = b := by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)

theorem dc_nat_inj {P L : ℕ} {a b : Fin L} (h : Fin.natAdd P a = Fin.natAdd P b) : a = b := by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)

theorem dc_nat_ne_cast {N M : ℕ} (a : Fin M) (b : Fin N) : Fin.natAdd N a ≠ Fin.castAdd M b := by
  intro h
  have h1 : N + a.val = b.val := congrArg Fin.val h
  have h2 := b.isLt
  omega

theorem dc_cast_ne_nat {N M : ℕ} (a : Fin M) (b : Fin N) : Fin.castAdd M b ≠ Fin.natAdd N a :=
  fun h => dc_nat_ne_cast a b h.symm

def pt (n m a b : ℕ) : Fin (n + m) → Bool := fun k => decide (k.val = a) || decide (k.val = b)

theorem oneEach_pt (n m : ℕ) (u : Fin n) (v : Fin m) :
    PEqualNP.Represents.oneEach u v = List.ofFn (pt n m u.val (n + v.val)) := by
  rw [List.ofFn_add]
  unfold PEqualNP.Represents.oneEach
  have hu := u.isLt
  have hv := v.isLt
  congr 1
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.val_castAdd, Fin.coe_castLE]
    omega
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.coe_natAdd]
    omega

theorem rep_pt {n m : ℕ} {A : Fin n → Fin m → Bool} {C : Circuit}
    (h : PEqualNP.Represents.Represents A C) (u : Fin n) (v : Fin m) :
    circuitFun (n + m) C (pt n m u.val (n + v.val)) = A u v := by
  rw [← h u v, oneEach_pt]
  rfl

theorem sens_off {N : ℕ} (C : Circuit) (hC : Monotone2 C) (x z : Fin N → Bool) (k : Fin N)
    (hx : circuitFun N C x = true) (hz : circuitFun N C z = false)
    (hle : ∀ m : Fin N, m ≠ k → x m = true → z m = true) :
    ∃ x y : Fin N → Bool, circuitFun N C x ≠ circuitFun N C y ∧ ∀ m : Fin N, m ≠ k → x m = y m := by
  refine ⟨x, fun m => x m && decide (m ≠ k), ?_, ?_⟩
  · have hy : circuitFun N C (fun m => x m && decide (m ≠ k)) = false := by
      cases hc : circuitFun N C (fun m => x m && decide (m ≠ k)) with
      | false => rfl
      | true =>
        have h2 := circuitFun_mono N C (andOrOnly_of_monotone2 hC) _ z (fun m hm => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          exact hle m hm.2 hm.1) hc
        rw [hz] at h2
        exact absurd h2 (by simp)
    rw [hx, hy]
    simp
  · intro m hm
    simp [hm]

def needed {n m : Nat} (A : Fin n → Fin m → Bool) (k : Fin (n+m)) : Prop :=
  if hk : k.val < n then ∃ b : Fin n, b ≠ ⟨k.val,hk⟩ ∧ ∃ v : Fin m, A ⟨k.val,hk⟩ v=true ∧ A b v=false
  else ∃ w : Fin m, w ≠ ⟨k.val-n,by have := k.isLt; omega⟩ ∧ ∃ a : Fin n, A a ⟨k.val-n,by have := k.isLt; omega⟩=true ∧ A a w=false
instance {n m : Nat} (A : Fin n → Fin m → Bool) (k : Fin (n+m)) : Decidable (needed A k) := by
  unfold needed
  split <;> infer_instance
def directions {n m : Nat} (A : Fin n → Fin m → Bool) := Finset.univ.filter (needed A)
theorem directionBound {n m s : Nat} (A : Fin n → Fin m → Bool) (hsz : PEqualNP.Represents.RepSizeAtMost A s) :
    (directions A).card ≤ s+1 := by
  obtain ⟨C,hC,hs,hrep⟩ := hsz
  have hK : ∀ k ∈ directions A, ∃ x y : Fin (n + m) → Bool,
      circuitFun (n + m) C x ≠ circuitFun (n + m) C y ∧ ∀ i : Fin (n + m), i ≠ k → x i = y i := by
    intro k hk
    have hneed := (Finset.mem_filter.mp hk).2
    have hkl := k.isLt
    by_cases hkn : k.val < n
    · obtain ⟨b, hba, v, hav, hbv⟩  := (show ∃ b : Fin n, b ≠ ⟨k.val,hkn⟩ ∧ ∃ v : Fin m, A ⟨k.val,hkn⟩ v = true ∧ A b v = false from by simpa [needed,hkn] using hneed)
      have hb := b.isLt
      have hbk : b.val ≠ k.val := fun e => hba (Fin.ext e)
      refine sens_off C hC _ _ k ((rep_pt hrep _ v).trans hav) ((rep_pt hrep b v).trans hbv) ?_
      intro i hi hxi
      have hi' : i.val ≠ k.val := fun e => hi (Fin.ext e)
      simp only [pt, Bool.or_eq_true, decide_eq_true_eq] at hxi ⊢
      omega
    · obtain ⟨w, hwv, a, hav, haw⟩  := (show ∃ w : Fin m, w ≠ ⟨k.val-n,by omega⟩ ∧ ∃ a : Fin n, A a ⟨k.val-n,by omega⟩ = true ∧ A a w = false from by simpa [needed,hkn] using hneed)
      have ha := a.isLt
      have hw := w.isLt
      have hwk : w.val ≠ k.val - n := fun e => hwv (Fin.ext e)
      refine sens_off C hC _ _ k ((rep_pt hrep a _).trans hav) ((rep_pt hrep a w).trans haw) ?_
      intro i hi hxi
      have hi' : i.val ≠ k.val := fun e => hi (Fin.ext e)
      simp only [pt, Bool.or_eq_true, decide_eq_true_eq] at hxi ⊢
      omega
  have hc := dc_sens2 C (fun _ hg => monotone2_len hC hg) (directions A) hK
  omega
def legalTest (g : Gate) : Bool := (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length≤2)
theorem certifiedM (C : Circuit) (hc : C.gates.all legalTest=true) : Monotone2 C := by
  intro g hg
  have h := List.all_eq_true.mp hc g hg
  cases he : g.op <;> simp [legalTest, he] at h ⊢ <;> exact h
open PEqualNP.Represents
abbrev V4 := Fin 4
abbrev R4 := Fin 16
def board4 (a b c d : R4) (u v : V4) : Bool := (![a,b,c,d] u).val.testBit v.val
def rowCode (x : V4 → Bool) : R4 := Fin.ofNat 16 ((x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat)
theorem rowCode_ok (x : V4 → Bool) (i : V4) : (rowCode x).val.testBit i.val = x i := by
  have h : ∀ (a b c d : Bool) (i : V4), (rowCode ![a,b,c,d]).val.testBit i.val = (![a,b,c,d] i) := by decide +kernel
  have eq : x = ![x 0,x 1,x 2,x 3] := by funext j; fin_cases j <;> rfl
  conv_lhs => rw [eq]
  rw [h]
  exact congrFun eq.symm i
theorem completeRows (A : V4 → V4 → Bool) :
    board4 (rowCode (A 0)) (rowCode (A 1)) (rowCode (A 2)) (rowCode (A 3)) = A := by
  funext u v
  fin_cases u <;> apply rowCode_ok
def decodeNet (xs : List Nat) : Circuit :=
  ⟨xs.tail.map (fun t => if t=1024 then ⟨.and,[]⟩ else
    ⟨if t%2=1 then .or else .and, [(t/2)%32,t/64]⟩),xs.headD 31⟩
def acceptable (a b c d : R4) (C : Circuit) : Bool := C.gates.all legalTest &&
    decide (C.size≤((directions (fun u v => !(board4 a b c d u v))).card-1)+4) &&
    decide (PEqualNP.Represents.Represents (board4 a b c d) C)
theorem acceptable_good (a b c d : R4) (C : Circuit) (h : acceptable a b c d C=true) : Good (board4 a b c d) := by
  intro s hs
  have hd := directionBound _ hs
  simp only [acceptable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨C, certifiedM _ h.1.1,by have := h.1.2; omega,h.2⟩
def bankD0C0 : Array (List Nat) := #[[31]]
def bankD1C0 : Array (List Nat) := #[[8,200]]
def bankD1C1 : Array (List Nat) := #[[9,135,520],[10,69,519,584],[4]]
def bankD2C0 : Array (List Nat) := #[[8,202]]
def bankD2C1 : Array (List Nat) := #[[10,201,139,592],[11,201,69,587,656],[12,201,3,581,651,720]]
def bankD2C2 : Array (List Nat) := #[[9,135,522],[11,75,135,585,656],[12,135,521,3,651,722],[10,69,519,586],[12,11,69,583,649,720],[5]]
def bankD3C0 : Array (List Nat) := #[[9,267,518]]
def bankD3C1 : Array (List Nat) := #[[11,329,136,583,656],[12,329,69,584,647,720],[9,326,521]]
def bankD3C2 : Array (List Nat) := #[[11,267,138,583,656],[12,71,520,135,650,723],[13,135,522,3,647,712,787],[12,267,69,586,647,720],[13,7,520,69,647,714,787],[9,262,523]]
def bankD3C3 : Array (List Nat) := #[[10,267,135,592],[12,329,72,581,647,720],[10,135,522,585],[12,267,74,581,647,720],[14,329,73,11,658,709,775,848],[10,135,520,587],[11,267,69,583,656],[11,69,519,586,649],[11,69,519,584,651],[8,267]]
def bankD4C0 : Array (List Nat) := #[[8,204]]
def bankD4C1 : Array (List Nat) := #[[10,201,141,592],[11,201,69,589,656],[12,201,3,581,653,720]]
def bankD4C2 : Array (List Nat) := #[[10,203,141,592],[12,72,327,389,658,721],[13,390,137,3,651,722,785],[11,203,69,589,656],[13,390,11,69,649,722,785],[12,203,3,581,653,720]]
def bankD4C3 : Array (List Nat) := #[[11,389,267,583,656],[13,72,389,327,649,722,785],[14,324,201,3,653,709,786,849],[13,74,389,263,651,722,785],[14,390,5,584,69,714,789,849],[14,260,203,3,653,709,786,849],[12,390,267,69,658,721],[14,8,390,329,69,724,787,849],[14,10,390,267,69,724,787,849],[13,390,267,3,645,722,785]]
def bankD4C4 : Array (List Nat) := #[[9,135,524],[11,77,135,585,656],[12,135,521,3,653,722],[11,77,135,587,656],[13,322,13,135,649,722,785],[12,135,523,3,653,722],[12,77,137,583,651,720],[14,322,3,589,135,713,788,849],[14,258,3,589,135,715,788,849],[13,3,525,135,649,715,786],[10,69,519,588],[12,13,69,583,649,720],[12,13,69,583,651,720],[13,13,69,585,647,715,784],[6]]
def bankD5C0 : Array (List Nat) := #[[9,269,518]]
def bankD5C1 : Array (List Nat) := #[[11,393,136,583,656],[12,393,69,584,647,720],[9,390,521]]
def bankD5C2 : Array (List Nat) := #[[11,327,269,581,656],[13,72,327,389,649,722,785],[14,390,137,3,651,711,786,849],[12,203,73,581,653,720],[14,390,7,587,69,713,788,849],[13,203,3,585,645,717,784]]
def bankD5C3 : Array (List Nat) := #[[12,393,518,329,644,723],[14,72,393,582,329,708,789,849],[11,327,389,592,649],[14,74,393,582,267,708,789,849],[15,390,69,586,5,711,776,853,913],[15,390,135,584,3,709,778,853,913],[13,393,518,329,69,724,787],[12,327,77,581,656,713],[15,10,393,582,267,69,790,853,913],[13,327,3,589,645,720,777]]
def bankD5C4 : Array (List Nat) := #[[11,269,140,583,656],[12,71,520,135,652,723],[13,135,524,3,647,712,787],[13,140,327,259,653,722,785],[14,322,7,584,135,716,789,849],[14,262,135,587,3,717,788,849],[14,140,329,578,269,710,789,849],[15,322,135,588,7,707,776,853,913],[15,3,522,135,652,71,776,855,915],[15,140,269,582,3,329,790,853,913],[12,269,69,588,647,720],[13,7,520,69,647,716,787],[14,262,13,69,651,711,786,849],[15,320,193,584,69,711,780,853,913],[9,262,525]]
def bankD5C5 : Array (List Nat) := #[[10,269,135,592],[12,393,72,581,647,720],[10,135,524,585],[12,74,135,269,658,721],[14,8,322,393,135,724,787,849],[13,135,523,3,649,717,786],[13,329,514,393,135,724,787],[12,387,139,583,656,713],[15,10,267,578,135,393,790,853,913],[13,139,519,3,653,722,777],[12,269,76,581,647,720],[14,393,73,13,658,709,775,848],[14,76,320,269,135,724,787,849],[15,76,329,576,269,135,790,853,913],[10,135,520,589],[11,269,69,583,656],[11,69,519,588,649],[13,320,269,69,647,722,785],[13,385,69,587,647,720,777],[11,69,519,584,653],[8,269]]
def bankD6C0 : Array (List Nat) := #[[9,333,518]]
def bankD6C1 : Array (List Nat) := #[[11,263,333,581,656],[12,201,75,581,653,720],[13,201,3,587,645,717,784]]
def bankD6C2 : Array (List Nat) := #[[11,395,138,583,656],[13,138,263,387,651,722,785],[14,390,135,585,3,715,788,849],[12,395,69,586,647,720],[14,390,11,69,649,711,786,849],[9,390,523]]
def bankD6C3 : Array (List Nat) := #[[12,395,518,267,644,723],[14,72,395,582,329,708,789,849],[15,390,135,586,3,709,776,853,913],[14,74,395,582,267,708,789,849],[15,390,5,584,69,711,778,853,913],[11,263,389,592,651],[13,395,518,267,69,724,787],[15,8,395,582,329,69,790,853,913],[12,263,77,581,656,715],[13,263,3,589,645,720,779]]
def bankD6C4 : Array (List Nat) := #[[11,333,140,583,656],[13,140,263,323,653,722,785],[14,326,135,585,3,717,788,849],[12,71,522,135,652,723],[14,256,71,586,135,716,789,849],[13,135,524,3,647,714,787],[14,140,267,578,333,710,789,849],[15,3,520,135,652,71,778,855,915],[15,258,135,588,7,707,778,853,913],[15,140,333,582,3,267,790,853,913],[12,333,69,588,647,720],[14,326,13,69,649,711,786,849],[13,7,522,69,647,716,787],[15,256,193,586,69,711,780,853,913],[9,326,525]]
def bankD6C5 : Array (List Nat) := #[[12,333,518,269,644,723],[14,72,333,582,393,708,789,849],[15,326,135,588,3,709,776,853,913],[14,74,269,580,395,710,789,849],[15,5,520,71,650,135,780,855,915],[15,260,197,588,3,711,778,853,913],[15,69,520,71,650,135,780,855,915],[16,71,522,135,652,3,773,840,919,979],[16,69,520,197,652,3,775,842,919,979],[16,395,518,393,644,329,3,856,919,979],[14,76,333,582,269,708,789,849],[15,326,5,584,69,711,780,853,913],[15,260,7,586,71,709,780,853,913],[16,129,520,193,650,69,775,844,919,979],[11,263,325,592,653],[13,333,518,269,69,724,787],[15,8,333,582,393,69,790,853,913],[15,10,395,582,69,269,790,853,913],[16,333,518,329,640,393,69,856,919,979],[12,263,75,581,656,717],[13,263,3,587,645,720,781]]
def bankD6C6 : Array (List Nat) := #[[10,333,135,592],[12,72,135,333,658,721],[13,135,521,3,651,717,786],[12,395,74,581,647,720],[14,74,256,395,135,724,787,849],[10,135,524,587],[13,267,514,395,135,724,787],[15,8,329,578,135,395,790,853,913],[12,387,137,583,656,715],[13,137,519,3,653,722,779],[12,333,76,581,647,720],[14,76,256,333,135,724,787,849],[14,395,75,13,658,709,775,848],[15,76,267,576,333,135,790,853,913],[10,135,522,589],[13,269,514,333,135,724,787],[15,8,393,578,135,333,790,853,913],[15,10,269,578,395,135,790,853,913],[16,269,514,267,640,395,135,856,919,979],[12,323,137,583,656,717],[13,137,519,3,651,722,781],[11,333,69,583,656],[13,256,333,69,647,722,785],[11,69,519,588,651],[13,385,69,585,647,720,779],[11,69,519,586,653],[13,321,69,585,647,720,781],[8,333]]
def bankD7C0 : Array (List Nat) := #[[10,267,525,582]]
def bankD7C1 : Array (List Nat) := #[[12,135,333,582,649,720],[13,333,521,69,648,711,786],[10,333,518,585]]
def bankD7C2 : Array (List Nat) := #[[12,135,269,582,651,720],[14,390,71,584,135,714,789,849],[15,390,135,586,3,711,776,853,913],[13,269,523,69,650,711,786],[15,390,7,584,69,711,778,853,913],[10,269,518,587]]
def bankD7C3 : Array (List Nat) := #[[12,135,390,585,651,720],[14,72,135,390,651,713,786,849],[12,135,390,587,656,713],[14,74,135,390,649,715,786,849],[16,8,390,329,74,709,775,852,915,977],[12,135,390,585,656,715],[13,390,267,69,647,722,785],[13,390,69,583,650,721,777],[13,390,69,583,648,721,779],[10,390,521,587]]
def bankD7C4 : Array (List Nat) := #[[12,135,267,582,653,720],[14,326,71,584,135,716,789,849],[15,326,135,588,3,711,776,853,913],[14,262,71,586,135,716,789,849],[15,7,520,71,650,135,780,855,915],[15,262,135,588,3,711,778,853,913],[13,135,524,71,267,724,787],[15,8,135,588,329,71,790,853,913],[15,10,135,588,267,71,790,853,913],[14,135,524,267,3,711,788,851],[13,267,525,69,652,711,786],[15,326,7,584,69,711,780,853,913],[15,262,7,586,69,711,780,853,913],[14,69,519,588,7,267,790,853],[10,267,518,589]]
def bankD7C5 : Array (List Nat) := #[[12,135,326,585,653,720],[14,72,135,326,653,713,786,849],[12,135,326,589,656,713],[13,71,522,135,269,724,787],[15,8,71,586,393,135,790,853,913],[14,3,519,586,135,269,790,853],[14,329,71,592,393,135,790,853],[13,71,522,135,652,723,777],[16,10,267,71,658,135,393,856,919,977],[14,135,524,3,647,714,787,841],[14,76,135,326,649,717,786,849],[16,8,326,393,76,709,775,852,915,977],[15,76,7,586,269,135,790,853,913],[16,76,269,135,658,7,329,856,919,977],[12,135,326,585,656,717],[13,326,269,69,647,722,785],[13,326,69,583,652,721,777],[14,7,522,269,69,711,788,851],[14,7,522,69,647,716,787,841],[13,326,69,583,648,721,781],[10,326,521,589]]
def bankD7C6 : Array (List Nat) := #[[12,135,262,587,653,720],[13,71,520,135,333,724,787],[14,3,519,584,135,333,790,853],[14,74,135,262,653,715,786,849],[15,74,7,584,395,135,790,853,913],[12,135,262,589,656,715],[14,267,71,592,395,135,790,853],[16,8,329,71,658,135,395,856,919,977],[13,71,520,135,652,723,779],[14,135,524,3,647,712,787,843],[14,76,135,262,651,717,786,849],[15,76,7,584,333,135,790,853,913],[16,10,262,395,76,709,775,852,915,977],[16,76,333,135,658,7,267,856,919,977],[12,135,262,587,656,717],[14,269,71,592,333,135,790,853],[16,8,393,71,658,135,333,856,919,977],[16,10,395,135,658,71,269,856,919,977],[17,395,516,329,7,724,393,71,922,985,1043],[13,71,520,135,650,723,781],[14,135,522,3,647,712,787,845],[13,262,333,69,647,722,785],[14,7,520,333,69,711,788,851],[13,262,69,583,652,721,779],[14,7,520,69,647,716,787,843],[13,262,69,583,650,721,781],[14,7,520,69,647,714,787,845],[10,262,523,589]]
def bankD7C7 : Array (List Nat) := #[[11,135,267,589,656],[13,72,135,333,649,722,785],[11,135,333,592,649],[13,74,135,269,651,722,785],[15,8,74,135,395,713,788,851,913],[11,135,269,592,651],[13,267,525,514,645,711,786],[13,395,74,581,647,720,777],[13,393,72,581,647,720,779],[11,135,524,585,651],[13,76,135,267,653,722,785],[15,8,76,135,333,713,788,851,913],[15,10,76,135,269,715,788,851,913],[14,135,515,588,267,513,790,853],[11,135,267,592,653],[13,269,523,514,645,711,786],[13,333,76,581,647,720,777],[14,135,513,586,269,515,790,853],[15,395,75,13,658,709,775,848,905],[13,329,72,581,647,720,781],[11,135,522,585,653],[13,333,521,514,645,711,786],[14,135,513,584,333,515,790,853],[13,269,76,581,647,720,779],[15,393,73,13,658,709,775,848,907],[13,267,74,581,647,720,781],[15,329,73,11,658,709,775,848,909],[11,135,520,587,653],[12,267,525,69,647,722],[12,333,69,583,656,713],[12,269,69,583,656,715],[12,69,519,588,649,715],[12,267,69,583,656,717],[12,69,519,586,649,717],[12,69,519,584,651,717],[9,267,525]]
def bankD8C0 : Array (List Nat) := #[[8,206]]
def bankD8C1 : Array (List Nat) := #[[10,201,143,592],[11,201,69,591,656],[12,201,3,581,655,720]]
def bankD8C2 : Array (List Nat) := #[[10,203,143,592],[12,72,327,453,658,721],[13,454,137,3,651,722,785],[11,203,69,591,656],[13,454,11,69,649,722,785],[12,203,3,581,655,720]]
def bankD8C3 : Array (List Nat) := #[[11,453,267,583,656],[13,72,453,327,649,722,785],[14,324,201,3,655,709,786,849],[13,74,453,263,651,722,785],[14,454,5,584,69,714,789,849],[14,260,203,3,655,709,786,849],[12,454,267,69,658,721],[14,8,454,329,69,724,787,849],[14,10,454,267,69,724,787,849],[13,454,267,3,645,722,785]]
def bankD8C4 : Array (List Nat) := #[[10,205,143,592],[12,72,391,453,658,721],[13,454,137,3,653,722,785],[12,74,391,453,658,721],[14,8,454,139,77,724,787,849],[13,454,139,3,653,722,785],[13,140,451,267,647,722,785],[15,8,140,451,327,713,788,851,913],[15,10,140,451,263,715,788,851,913],[14,454,388,267,3,724,787,849],[11,205,69,591,656],[13,454,13,69,649,722,785],[13,454,13,69,651,722,785],[14,206,13,73,645,715,786,849],[12,205,3,581,655,720]]
def bankD8C5 : Array (List Nat) := #[[11,453,269,583,656],[13,72,453,391,649,722,785],[14,388,201,3,655,709,786,849],[13,74,453,269,647,722,785],[15,8,74,453,391,713,788,851,913],[14,206,139,9,643,717,786,849],[14,206,393,580,329,706,789,849],[16,8,206,393,644,329,770,855,915,977],[16,10,454,393,644,267,770,855,915,977],[15,454,393,580,329,3,790,853,913],[13,76,453,263,653,722,785],[14,454,5,584,69,716,789,849],[15,76,10,453,263,717,788,851,913],[16,76,454,329,640,269,772,855,915,977],[14,260,205,3,655,709,786,849],[12,454,269,69,658,721],[14,8,454,393,69,724,787,849],[14,10,206,69,269,724,787,849],[15,454,329,576,393,69,790,853,913],[14,12,454,269,69,724,787,849],[13,454,269,3,645,722,785]]
def bankD8C6 : Array (List Nat) := #[[11,453,333,583,656],[13,72,453,333,647,722,785],[14,206,137,11,643,717,786,849],[13,74,453,391,651,722,785],[15,74,8,453,391,715,788,851,913],[14,388,203,3,655,709,786,849],[14,206,395,580,267,706,789,849],[16,8,454,395,644,329,770,855,915,977],[16,10,206,395,644,267,770,855,915,977],[15,454,395,580,267,3,790,853,913],[13,76,453,327,653,722,785],[15,76,8,453,327,717,788,851,913],[14,454,5,586,69,716,789,849],[16,76,454,267,640,333,772,855,915,977],[14,324,205,3,655,709,786,849],[14,206,333,580,269,706,789,849],[16,8,454,333,644,393,770,855,915,977],[16,10,454,269,642,395,772,855,915,977],[17,454,3,584,5,714,69,844,921,981,1041],[16,12,206,333,644,269,770,855,915,977],[15,454,333,580,269,3,790,853,913],[12,454,333,69,658,721],[14,8,206,69,333,724,787,849],[14,10,454,395,69,724,787,849],[15,454,267,576,395,69,790,853,913],[14,12,454,333,69,724,787,849],[15,454,269,576,333,69,790,853,913],[13,454,333,3,645,722,785]]
def bankD8C7 : Array (List Nat) := #[[12,453,267,589,647,720],[14,72,453,333,647,713,786,849],[15,206,333,585,3,712,773,852,913],[14,74,453,269,647,715,786,849],[16,388,454,5,648,69,778,855,915,977],[15,206,269,587,3,714,773,852,913],[14,388,206,69,267,724,787,849],[16,8,388,454,329,69,790,853,915,977],[16,10,388,454,267,69,790,853,915,977],[15,388,454,267,3,709,788,851,913],[14,76,453,267,647,717,786,849],[16,324,454,5,648,69,780,855,915,977],[16,260,454,5,650,69,780,855,915,977],[15,206,69,588,5,267,790,853,913],[15,206,267,589,3,716,773,852,913],[14,324,206,69,269,724,787,849],[16,8,324,454,393,69,790,853,915,977],[15,206,5,586,69,269,790,853,913],[16,454,329,5,658,393,69,856,919,977],[16,12,324,454,269,69,790,853,915,977],[15,324,454,269,3,709,788,851,913],[14,260,206,69,333,724,787,849],[15,206,5,584,69,333,790,853,913],[16,10,260,454,395,69,790,853,915,977],[16,454,267,5,658,395,69,856,919,977],[16,12,260,454,333,69,790,853,915,977],[16,454,269,5,658,333,69,856,919,977],[15,260,454,333,3,709,788,851,913],[13,206,69,267,653,722,785],[15,8,206,69,333,713,788,851,913],[15,10,206,69,269,715,788,851,913],[15,454,267,589,576,707,773,852,913],[15,12,206,69,267,717,788,851,913],[15,454,269,587,576,707,773,852,913],[15,454,333,585,576,707,773,852,913],[14,454,267,589,3,709,788,849]]
def bankD8C8 : Array (List Nat) := #[[9,135,526],[11,79,135,585,656],[12,135,521,3,655,722],[11,79,135,587,656],[13,322,15,135,649,722,785],[12,135,523,3,655,722],[12,79,137,583,651,720],[14,322,3,591,135,713,788,849],[14,258,3,591,135,715,788,849],[13,3,527,135,649,715,786],[11,79,135,589,656],[13,386,15,135,649,722,785],[13,386,15,135,651,722,785],[14,76,15,137,647,715,786,849],[12,135,525,3,655,722],[12,79,137,583,653,720],[14,386,3,591,135,713,788,849],[14,10,79,137,647,717,786,849],[15,393,514,15,139,711,777,852,915],[14,258,3,591,135,717,788,849],[13,3,527,135,649,717,786],[12,79,139,583,653,720],[14,8,79,139,647,717,786,849],[14,386,3,591,135,715,788,849],[15,395,514,15,137,711,779,852,915],[14,322,3,591,135,717,788,849],[15,333,514,15,137,711,781,852,915],[13,3,527,135,651,717,786],[13,451,267,581,653,711,784],[15,256,451,325,653,711,777,850,913],[15,320,451,261,653,711,779,850,913],[15,386,15,579,137,711,779,852,913],[15,384,451,261,651,711,781,850,913],[15,322,15,579,137,711,781,852,913],[15,258,15,579,139,711,781,852,913],[14,15,515,261,651,711,781,850],[10,69,519,590],[12,15,69,583,649,720],[12,15,69,583,651,720],[13,15,69,585,647,715,784],[12,15,69,583,653,720],[13,15,69,585,647,717,784],[13,15,69,587,647,717,784],[14,15,73,581,651,711,781,848],[7]]
def bankD9C0 : Array (List Nat) := #[[9,271,518]]
def bankD9C1 : Array (List Nat) := #[[11,457,136,583,656],[12,457,69,584,647,720],[9,454,521]]
def bankD9C2 : Array (List Nat) := #[[11,327,271,581,656],[13,72,327,453,649,722,785],[14,454,137,3,651,711,786,849],[12,203,73,581,655,720],[14,454,7,587,69,713,788,849],[13,203,3,585,645,719,784]]
def bankD9C3 : Array (List Nat) := #[[12,457,518,329,644,723],[14,72,457,582,329,708,789,849],[11,327,453,592,649],[14,74,457,582,267,708,789,849],[15,454,69,586,5,711,776,853,913],[15,454,135,584,3,709,778,853,913],[13,457,518,329,69,724,787],[12,327,79,581,656,713],[15,10,457,582,267,69,790,853,913],[13,327,3,591,645,720,777]]
def bankD9C4 : Array (List Nat) := #[[11,391,271,581,656],[13,72,391,453,649,722,785],[14,454,137,3,653,711,786,849],[13,74,391,271,645,722,785],[15,8,74,391,453,713,788,851,913],[14,140,203,9,643,719,786,849],[14,140,457,582,329,706,789,849],[16,8,140,457,646,329,770,855,915,977],[16,10,388,457,646,267,770,855,915,977],[15,388,457,582,329,3,790,853,913],[12,205,73,581,655,720],[14,454,7,589,69,713,788,849],[14,10,205,73,645,719,786,849],[15,457,518,13,75,709,777,852,915],[13,205,3,585,645,719,784]]
def bankD9C5 : Array (List Nat) := #[[12,457,518,393,644,723],[14,72,457,582,393,708,789,849],[11,391,453,592,649],[14,74,457,582,393,708,789,849],[16,8,74,457,646,393,772,855,915,977],[15,457,518,139,13,707,777,852,915],[15,457,518,393,644,329,770,855,915],[13,454,139,77,658,721,777],[17,10,457,582,393,708,267,834,921,981,1041],[14,454,139,3,653,722,785,841],[14,76,457,582,269,708,789,849],[15,454,69,588,5,711,776,853,913],[16,454,10,69,652,135,776,855,915,977],[17,76,457,582,329,704,269,836,921,981,1041],[15,454,135,584,3,709,780,853,913],[13,457,518,393,69,724,787],[12,391,79,581,656,713],[15,320,457,582,393,69,790,853,913],[14,454,13,69,651,722,785,841],[15,12,457,582,269,69,790,853,913],[13,391,3,591,645,720,777]]
def bankD9C6 : Array (List Nat) := #[[12,333,519,271,645,722],[14,72,457,581,333,711,788,849],[15,206,137,11,643,717,775,850,913],[14,74,395,583,271,709,788,849],[16,8,388,203,79,709,777,852,915,977],[15,140,203,9,643,719,773,850,913],[15,457,518,395,644,267,770,855,915],[17,8,395,580,457,710,329,834,921,981,1041],[17,10,457,582,395,708,267,834,921,981,1041],[16,457,518,395,644,267,3,856,919,979],[14,76,333,583,271,709,788,849],[16,8,324,205,79,709,777,852,915,977],[15,5,522,391,259,719,773,852,915],[17,76,457,582,267,704,333,836,921,981,1041],[15,138,205,9,643,719,773,850,913],[15,457,518,333,644,269,770,855,915],[17,8,333,580,457,710,393,834,921,981,1041],[17,10,457,582,269,706,395,836,921,981,1041],[18,454,5,586,69,716,3,839,904,985,1045,1105],[17,12,457,582,333,708,269,834,921,981,1041],[16,457,518,333,644,269,3,856,919,979],[13,333,519,271,643,709,786],[15,8,457,582,69,333,790,853,913],[15,10,391,587,259,719,773,852,913],[16,457,518,267,640,395,69,856,919,979],[15,12,327,589,259,719,773,852,913],[16,457,518,269,640,333,69,856,919,979],[14,327,525,9,643,719,773,850]]
def bankD9C7 : Array (List Nat) := #[[13,457,518,333,649,708,787],[15,72,457,582,333,713,772,853,913],[12,453,333,583,656,713],[15,74,457,582,393,715,772,853,913],[16,79,517,585,393,5,790,839,907,980],[16,393,516,203,15,707,777,837,916,979],[15,388,457,582,69,329,790,853,913],[14,388,203,79,645,722,785,841],[17,10,388,457,646,267,69,856,919,979,1041],[15,388,203,3,655,709,786,849,905],[15,76,457,582,329,717,772,853,913],[16,79,517,585,329,5,790,839,909,980],[17,454,5,586,69,716,135,840,921,981,1041],[16,69,524,457,646,329,5,856,919,979],[16,329,516,205,15,707,777,837,916,979],[15,324,457,582,69,393,790,853,913],[14,324,205,79,645,722,785,841],[16,5,522,457,646,393,69,856,919,979],[15,454,5,586,69,716,789,849,905],[17,12,324,457,646,269,69,856,919,979,1041],[15,324,205,3,655,709,786,849,905],[15,454,135,584,333,69,790,853,913],[16,206,7,581,648,69,333,856,919,977],[17,10,454,135,648,395,69,856,919,979,1041],[17,457,518,267,5,724,395,69,922,985,1043],[17,12,454,135,648,333,69,856,919,979,1041],[17,457,518,269,5,724,333,69,922,985,1043],[16,454,135,584,333,3,773,854,917,977],[14,457,518,69,333,713,788,851],[13,206,69,333,658,721,777],[16,10,457,582,69,393,779,854,917,977],[15,454,395,10,643,709,786,849,905],[16,12,457,582,69,329,781,854,917,977],[15,454,333,12,643,709,786,849,905],[16,454,69,583,648,333,577,856,919,977],[14,454,333,3,645,722,785,841]]
def bankD9C8 : Array (List Nat) := #[[11,271,142,583,656],[12,71,520,135,654,723],[13,135,526,3,647,712,787],[13,142,327,259,655,722,785],[14,322,7,584,135,718,789,849],[14,262,135,587,3,719,788,849],[14,142,329,578,271,710,789,849],[15,322,135,590,7,707,776,853,913],[15,3,522,135,654,71,776,855,915],[15,142,271,582,3,329,790,853,913],[13,142,391,259,655,722,785],[14,386,7,584,135,718,789,849],[15,142,10,391,259,719,788,851,913],[16,320,76,135,654,193,776,855,915,977],[14,262,135,589,3,719,788,849],[14,142,393,578,271,710,789,849],[15,386,135,590,7,707,776,853,913],[16,386,10,135,654,195,776,855,915,977],[17,142,393,578,329,704,271,838,921,981,1041],[15,3,524,135,654,71,776,855,915],[15,142,271,582,3,393,790,853,913],[14,142,271,579,333,711,788,849],[15,7,520,451,325,717,775,852,915],[16,10,262,79,141,711,779,852,915,977],[17,142,395,578,329,704,271,838,921,981,1041],[16,12,262,79,139,711,781,852,915,977],[17,142,333,578,393,704,271,838,921,981,1041],[15,262,135,590,333,3,790,853,913],[15,142,271,582,333,713,770,853,913],[16,7,520,451,325,717,775,841,916,979],[17,386,135,590,3,714,195,840,921,981,1041],[17,386,142,271,646,3,329,856,919,979,1041],[17,322,135,590,3,716,195,840,921,981,1041],[17,322,142,271,646,3,393,856,919,979,1041],[16,135,526,195,648,3,333,856,919,979],[16,142,271,582,3,333,777,854,917,977],[12,271,69,590,647,720],[13,7,520,69,647,718,787],[14,262,15,69,651,711,786,849],[15,320,193,584,69,711,782,853,913],[14,262,15,69,653,711,786,849],[15,384,193,584,69,711,782,853,913],[15,200,15,75,645,717,775,850,913],[16,200,15,75,645,717,775,841,914,977],[9,262,527]]
def bankD9C9 : Array (List Nat) := #[[10,271,135,592],[12,457,72,581,647,720],[10,135,526,585],[12,74,135,271,658,721],[14,8,322,457,135,724,787,849],[13,135,523,3,649,719,786],[13,329,514,457,135,724,787],[12,451,139,583,656,713],[15,10,267,578,135,457,790,853,913],[13,139,519,3,655,722,777],[12,76,135,271,658,721],[14,8,386,457,135,724,787,849],[14,10,76,135,271,724,787,849],[15,386,329,576,457,135,790,853,913],[13,135,525,3,649,719,786],[13,393,514,457,135,724,787],[12,451,141,583,656,713],[15,320,393,578,457,135,790,853,913],[14,386,15,135,651,722,785,841],[15,12,269,578,135,457,790,853,913],[13,141,519,3,655,722,777],[13,271,515,333,645,711,786],[15,8,451,585,325,717,775,852,913],[15,10,395,578,135,271,790,853,913],[16,395,514,329,640,457,135,856,919,979],[15,12,333,578,135,271,790,853,913],[16,333,514,393,640,457,135,856,919,979],[14,139,519,589,9,707,783,852],[14,333,521,578,457,135,790,853],[13,451,325,589,647,720,777],[16,320,395,585,642,457,135,856,919,977],[15,386,15,579,135,715,788,849,905],[16,384,333,585,642,457,135,856,919,977],[15,322,15,579,135,717,788,849,905],[16,72,15,579,649,139,775,845,918,977],[14,15,515,139,647,717,786,841],[12,271,78,581,647,720],[14,457,73,15,658,709,775,848],[14,78,320,271,135,724,787,849],[15,78,329,576,271,135,790,853,913],[14,78,384,271,135,724,787,849],[15,78,393,576,271,135,790,853,913],[15,78,257,591,325,717,775,852,913],[16,78,333,585,640,271,135,856,919,977],[10,135,520,591],[11,271,69,583,656],[11,69,519,590,649],[13,320,271,69,647,722,785],[13,449,69,587,647,720,777],[13,384,271,69,647,722,785],[13,449,69,589,647,720,777],[14,257,527,75,645,717,775,850],[14,449,75,581,653,711,784,841],[11,69,519,584,655],[8,271]]
def bankD10C0 : Array (List Nat) := #[[9,335,518]]
def bankD10C1 : Array (List Nat) := #[[11,263,335,581,656],[12,201,75,581,655,720],[13,201,3,587,645,719,784]]
def bankD10C2 : Array (List Nat) := #[[11,459,138,583,656],[13,138,263,451,651,722,785],[14,454,135,585,3,715,788,849],[12,459,69,586,647,720],[14,454,11,69,649,711,786,849],[9,454,523]]
def bankD10C3 : Array (List Nat) := #[[12,459,518,267,644,723],[14,72,459,582,329,708,789,849],[15,454,135,586,3,709,776,853,913],[14,74,459,582,267,708,789,849],[15,454,5,584,69,711,778,853,913],[11,263,453,592,651],[13,459,518,267,69,724,787],[15,8,459,582,329,69,790,853,913],[12,263,79,581,656,715],[13,263,3,591,645,720,779]]
def bankD10C4 : Array (List Nat) := #[[11,391,335,581,656],[13,72,391,335,645,722,785],[14,140,201,11,643,719,786,849],[13,74,391,453,651,722,785],[15,74,8,391,453,715,788,851,913],[14,454,139,3,653,711,786,849],[14,140,459,582,267,706,789,849],[16,8,388,459,646,329,770,855,915,977],[16,10,140,459,646,267,770,855,915,977],[15,388,459,582,267,3,790,853,913],[12,205,75,581,655,720],[14,8,205,75,645,719,786,849],[14,454,7,589,69,715,788,849],[15,459,518,13,73,709,779,852,915],[13,205,3,587,645,719,784]]
def bankD10C5 : Array (List Nat) := #[[12,269,519,335,645,722],[14,72,393,583,335,709,788,849],[15,140,201,11,643,719,773,850,913],[14,74,459,581,269,711,788,849],[16,8,454,139,77,711,777,852,915,977],[15,206,139,9,643,717,775,850,913],[15,459,518,393,644,329,770,855,915],[17,8,459,582,393,708,329,834,921,981,1041],[17,10,393,580,459,710,267,834,921,981,1041],[16,459,518,393,644,329,3,856,919,979],[14,76,269,583,335,709,788,849],[15,5,520,391,323,719,773,852,915],[16,10,260,205,79,709,779,852,915,977],[17,76,459,582,329,704,269,836,921,981,1041],[15,136,205,11,643,719,773,850,913],[13,269,519,335,643,709,786],[15,8,391,585,323,719,773,852,913],[15,10,459,582,69,269,790,853,913],[16,459,518,329,640,393,69,856,919,979],[15,12,263,589,323,719,773,852,913],[14,263,525,11,643,719,773,850]]
def bankD10C6 : Array (List Nat) := #[[12,459,518,395,644,723],[14,72,459,582,395,708,789,849],[15,459,518,137,13,707,779,852,915],[14,74,459,582,395,708,789,849],[16,74,8,459,646,395,772,855,915,977],[11,391,453,592,651],[15,459,518,395,644,267,770,855,915],[17,8,459,582,395,708,329,834,921,981,1041],[13,454,137,77,658,721,779],[14,454,137,3,653,722,785,843],[14,76,459,582,333,708,789,849],[16,454,8,69,652,135,778,855,915,977],[15,454,69,588,5,711,778,853,913],[17,76,459,582,267,704,333,836,921,981,1041],[15,454,135,586,3,709,780,853,913],[15,459,518,269,642,333,772,855,915],[17,8,459,582,333,708,393,834,921,981,1041],[17,10,269,578,459,710,395,836,921,981,1041],[18,454,3,584,131,716,5,839,906,985,1045,1105],[17,12,459,582,269,706,333,836,921,981,1041],[16,459,518,333,644,269,3,856,919,979],[13,459,518,395,69,724,787],[15,256,459,582,395,69,790,853,913],[12,391,79,581,656,715],[14,454,13,69,649,722,785,843],[15,12,459,582,333,69,790,853,913],[16,459,518,269,640,333,69,856,919,979],[13,391,3,591,645,720,779]]
def bankD10C7 : Array (List Nat) := #[[13,459,518,269,651,708,787],[15,72,459,582,395,713,772,853,913],[16,395,516,201,15,707,779,837,916,979],[15,74,459,582,269,715,772,853,913],[16,15,517,587,395,69,790,839,905,980],[12,453,269,583,656,715],[15,388,459,582,69,267,790,853,913],[17,8,388,459,646,329,69,856,919,979,1041],[14,388,201,79,645,722,785,843],[15,388,201,3,655,709,786,849,907],[15,76,459,582,267,717,772,853,913],[17,454,5,584,69,716,135,842,921,981,1041],[16,79,517,587,267,5,790,839,909,980],[16,69,524,459,646,267,5,856,919,979],[16,267,516,205,15,707,779,837,916,979],[15,454,135,586,269,69,790,853,913],[17,8,454,135,650,393,69,856,919,979,1041],[16,206,7,581,650,69,269,856,919,977],[17,459,518,329,5,724,393,69,922,985,1043],[17,12,454,135,650,269,69,856,919,979,1041],[16,454,135,586,269,3,773,854,917,977],[15,260,459,582,69,395,790,853,913],[16,5,520,459,646,395,69,856,919,979],[14,260,205,79,645,722,785,843],[15,454,5,584,69,716,789,849,907],[17,12,260,459,646,333,69,856,919,979,1041],[17,459,518,333,69,724,269,5,922,985,1043],[15,260,205,3,655,709,786,849,907],[14,459,518,69,269,715,788,851],[16,8,459,582,69,395,777,854,917,977],[13,206,69,269,658,721,779],[15,454,393,8,643,709,786,849,907],[16,12,459,582,69,267,781,854,917,977],[16,454,69,583,650,269,577,856,919,977],[15,454,269,12,643,709,786,849,907],[14,454,269,3,645,722,785,843]]
def bankD10C8 : Array (List Nat) := #[[11,335,142,583,656],[13,142,263,323,655,722,785],[14,326,135,585,3,719,788,849],[12,71,522,135,654,723],[14,256,71,586,135,718,789,849],[13,135,526,3,647,714,787],[14,142,267,578,335,710,789,849],[15,3,520,135,654,71,778,855,915],[15,258,135,590,7,707,778,853,913],[15,142,335,582,3,267,790,853,913],[13,142,391,323,655,722,785],[15,142,8,391,323,719,788,851,913],[14,386,7,586,135,718,789,849],[16,256,76,135,654,193,778,855,915,977],[14,326,135,589,3,719,788,849],[14,142,335,579,269,711,788,849],[16,8,326,79,141,711,777,852,915,977],[15,7,522,451,261,717,775,852,915],[17,142,393,578,267,704,335,838,921,981,1041],[16,12,326,79,137,711,781,852,915,977],[15,326,135,590,269,3,790,853,913],[14,142,395,578,335,710,789,849],[16,386,8,135,654,195,778,855,915,977],[15,386,135,590,7,707,778,853,913],[17,142,395,578,267,704,335,838,921,981,1041],[15,3,524,135,654,71,778,855,915],[17,142,269,576,395,706,335,838,921,981,1041],[15,142,335,582,3,395,790,853,913],[15,142,335,582,269,715,770,853,913],[17,386,135,590,3,712,195,842,921,981,1041],[16,7,522,451,261,717,775,843,916,979],[17,386,142,335,646,3,267,856,919,979,1041],[17,258,135,590,3,716,195,842,921,981,1041],[16,135,526,195,650,3,269,856,919,979],[17,258,142,335,646,3,395,856,919,979,1041],[16,142,335,582,3,269,779,854,917,977],[12,335,69,590,647,720],[14,326,15,69,649,711,786,849],[13,7,522,69,647,718,787],[15,256,193,586,69,711,782,853,913],[14,326,15,69,653,711,786,849],[15,202,15,73,645,717,775,850,913],[15,384,193,586,69,711,782,853,913],[16,202,15,73,645,717,775,843,914,977],[9,326,527]]
def bankD10C9 : Array (List Nat) := #[[12,335,518,271,644,723],[14,72,335,582,457,708,789,849],[15,326,135,590,3,709,776,853,913],[14,74,271,580,459,710,789,849],[15,5,520,71,650,135,782,855,915],[15,260,197,590,3,711,778,853,913],[15,69,520,71,650,135,782,855,915],[16,71,522,135,654,3,773,840,919,979],[16,69,520,197,654,3,775,842,919,979],[16,459,518,457,644,329,3,856,919,979],[14,76,335,582,271,708,789,849],[16,326,76,5,648,135,782,855,915,977],[16,260,76,7,650,197,782,855,915,977],[17,386,5,584,7,714,135,846,921,981,1041],[15,335,518,141,9,707,783,852,915],[15,335,518,393,642,457,772,855,915],[17,8,335,582,393,706,457,836,921,981,1041],[17,10,393,578,271,708,459,838,921,981,1041],[18,386,7,586,135,718,5,835,904,985,1045,1105],[17,12,335,582,457,708,269,834,921,981,1041],[16,335,518,457,644,393,3,856,919,979],[15,271,516,395,642,459,774,855,915],[17,8,395,578,335,710,457,836,921,981,1041],[17,10,271,580,395,706,459,838,921,981,1041],[18,386,5,584,197,718,7,835,906,985,1045,1105],[17,12,271,580,459,710,333,834,921,981,1041],[18,3,524,5,648,71,778,135,910,987,1047,1107],[16,271,516,459,646,395,3,856,919,979],[16,335,518,271,644,395,777,834,919,979],[18,8,335,582,457,708,395,841,898,985,1045,1105],[18,10,271,580,459,710,393,843,898,985,1045,1105],[18,386,459,582,457,708,329,3,922,985,1045,1105],[18,12,335,582,271,708,329,845,898,985,1045,1105],[18,136,135,590,195,714,393,3,922,985,1045,1105],[18,202,197,590,131,712,395,3,922,985,1045,1105],[17,335,518,271,644,3,395,841,920,983,1043],[14,78,335,582,271,708,789,849],[15,326,5,584,69,711,782,853,913],[15,260,7,586,71,709,782,853,913],[16,129,520,193,650,69,775,846,919,979],[16,78,12,335,646,271,772,855,915,977],[17,78,393,576,335,710,271,836,921,981,1041],[17,78,395,576,271,708,335,838,921,981,1041],[18,78,335,582,271,708,395,841,896,985,1045,1105],[11,263,325,592,655],[13,335,518,271,69,724,787],[15,8,335,582,457,69,790,853,913],[15,10,459,582,69,271,790,853,913],[16,335,518,329,640,457,69,856,919,979],[15,384,335,582,271,69,790,853,913],[16,335,518,393,640,457,69,856,919,979],[16,395,512,335,646,271,69,856,919,979],[17,335,518,395,649,704,271,69,922,985,1043],[12,263,75,581,656,719],[13,263,3,587,645,720,783]]
def bankD10C10 : Array (List Nat) := #[[10,335,135,592],[12,72,135,335,658,721],[13,135,521,3,651,719,786],[12,459,74,581,647,720],[14,74,256,459,135,724,787,849],[10,135,526,587],[13,267,514,459,135,724,787],[15,8,329,578,135,459,790,853,913],[12,451,137,583,656,715],[13,137,519,3,655,722,779],[12,76,135,335,658,721],[14,8,76,135,335,724,787,849],[14,10,386,459,135,724,787,849],[15,386,267,576,459,135,790,853,913],[13,135,525,3,651,719,786],[13,335,515,269,645,711,786],[15,8,393,578,135,335,790,853,913],[15,10,451,587,261,717,775,852,913],[16,393,514,267,640,459,135,856,919,979],[15,12,269,578,135,335,790,853,913],[14,137,519,589,11,707,783,852],[13,395,514,459,135,724,787],[15,256,395,578,459,135,790,853,913],[12,451,141,583,656,715],[14,386,15,135,649,722,785,843],[15,12,333,578,135,459,790,853,913],[16,269,512,395,642,459,135,856,919,979],[13,141,519,3,655,722,779],[14,269,523,578,459,135,790,853],[16,256,393,587,642,459,135,856,919,977],[13,451,261,589,647,720,779],[15,386,15,579,135,713,788,849,907],[16,384,269,587,642,459,135,856,919,977],[16,74,15,579,651,137,775,845,918,977],[15,258,15,579,135,717,788,849,907],[14,15,515,137,647,717,786,843],[12,335,78,581,647,720],[14,78,256,335,135,724,787,849],[14,459,75,15,658,709,775,848],[15,78,267,576,335,135,790,853,913],[14,78,384,335,135,724,787,849],[15,78,321,591,261,717,775,852,913],[15,78,395,576,335,135,790,853,913],[16,78,269,587,640,335,135,856,919,977],[10,135,522,591],[13,271,514,335,135,724,787],[15,8,457,578,135,335,790,853,913],[15,10,271,578,459,135,790,853,913],[16,271,514,267,640,459,135,856,919,979],[15,384,271,578,335,135,790,853,913],[16,393,512,271,642,335,135,856,919,979],[16,271,514,395,640,459,135,856,919,979],[17,271,514,393,651,704,335,135,922,985,1043],[12,323,137,583,656,719],[13,137,519,3,651,722,783],[11,335,69,583,656],[13,256,335,69,647,722,785],[11,69,519,590,651],[13,449,69,585,647,720,779],[13,384,335,69,647,722,785],[14,321,527,73,645,717,775,850],[13,449,69,589,647,720,779],[14,449,73,581,653,711,784,843],[11,69,519,586,655],[13,321,69,585,647,720,783],[8,335]]
def bankD11C0 : Array (List Nat) := #[[10,267,527,582]]
def bankD11C1 : Array (List Nat) := #[[12,135,335,582,649,720],[13,335,521,69,648,711,786],[10,335,518,585]]
def bankD11C2 : Array (List Nat) := #[[12,135,271,582,651,720],[14,454,71,584,135,714,789,849],[15,454,135,586,3,711,776,853,913],[13,271,523,69,650,711,786],[15,454,7,584,69,711,778,853,913],[10,271,518,587]]
def bankD11C3 : Array (List Nat) := #[[12,135,454,585,651,720],[14,72,135,454,651,713,786,849],[12,135,454,587,656,713],[14,74,135,454,649,715,786,849],[16,8,454,329,74,709,775,852,915,977],[12,135,454,585,656,715],[13,454,267,69,647,722,785],[13,454,69,583,650,721,777],[13,454,69,583,648,721,779],[10,454,521,587]]
def bankD11C4 : Array (List Nat) := #[[12,391,267,591,645,720],[14,72,391,335,645,713,786,849],[15,140,335,585,3,712,775,852,913],[14,74,391,271,645,715,786,849],[16,454,388,7,648,71,778,855,915,977],[15,140,271,587,3,714,775,852,913],[14,454,140,71,267,724,787,849],[16,8,454,388,329,71,790,853,915,977],[16,10,454,388,267,71,790,853,915,977],[15,454,388,267,3,711,788,851,913],[13,391,267,579,655,709,784],[15,256,391,323,655,709,777,850,913],[15,320,391,259,655,709,779,850,913],[15,454,13,583,73,709,779,852,913],[14,205,9,579,651,709,783,848]]
def bankD11C5 : Array (List Nat) := #[[13,393,516,335,649,710,787],[15,72,393,580,335,713,774,853,913],[12,391,335,581,656,713],[15,74,393,580,457,715,774,853,913],[16,77,519,585,457,7,790,837,907,980],[16,457,518,139,13,707,777,839,916,979],[15,454,393,580,71,329,790,853,913],[14,454,139,77,647,722,785,841],[17,10,454,393,644,267,71,856,919,979,1041],[15,454,139,3,653,711,786,849,905],[15,76,269,580,335,713,774,853,913],[16,5,520,391,323,719,773,841,916,979],[17,454,69,588,7,714,135,840,921,981,1041],[17,454,76,269,644,7,329,856,919,979,1041],[16,136,205,11,643,719,773,841,914,977],[14,335,521,582,393,69,790,853],[13,391,323,591,645,720,777],[16,320,459,585,646,393,69,856,919,977],[15,454,13,583,69,715,788,849,905],[16,12,335,585,646,269,69,856,919,977],[14,391,11,579,655,709,784,841]]
def bankD11C6 : Array (List Nat) := #[[13,395,516,271,651,710,787],[15,72,395,580,459,713,774,853,913],[16,459,518,137,13,707,779,839,916,979],[15,74,395,580,271,715,774,853,913],[16,13,519,587,459,71,790,837,905,980],[12,391,271,581,656,715],[15,454,395,580,71,267,790,853,913],[17,8,454,395,644,329,71,856,919,979,1041],[14,454,137,77,647,722,785,843],[15,454,137,3,653,711,786,849,907],[15,76,333,580,271,715,774,853,913],[17,454,69,588,7,712,135,842,921,981,1041],[16,5,522,391,259,719,773,843,916,979],[17,454,76,333,644,7,267,856,919,979,1041],[16,138,205,9,643,719,773,843,914,977],[16,333,516,269,642,459,777,838,919,979],[18,8,333,580,393,706,459,841,902,985,1045,1105],[18,10,269,578,395,708,457,843,902,985,1045,1105],[18,454,395,580,393,706,329,7,922,985,1045,1105],[18,12,333,580,269,706,459,841,902,985,1045,1105],[17,333,516,459,649,710,269,3,922,985,1043],[14,271,523,582,395,69,790,853],[16,256,457,587,646,395,69,856,919,977],[13,391,259,591,645,720,779],[15,454,13,583,69,713,788,849,907],[16,12,271,587,646,333,69,856,919,977],[17,269,512,457,651,710,333,69,922,985,1043],[14,391,9,579,655,709,784,843]]
def bankD11C7 : Array (List Nat) := #[[14,135,391,453,658,713,779,848],[16,454,72,135,388,715,777,852,915,977],[13,459,518,395,644,723,777],[16,454,74,135,388,713,779,852,915,977],[18,200,15,581,651,395,69,856,903,969,1046,1105],[13,457,518,393,644,723,779],[15,454,388,267,69,711,788,851,913],[15,454,395,71,650,709,786,849,905],[15,454,393,71,648,709,786,849,907],[12,391,453,592,649,715],[15,454,69,588,135,267,790,853,913],[17,454,8,69,652,135,329,856,919,979,1041],[17,454,10,69,652,135,267,856,919,979,1041],[16,454,69,588,267,5,775,854,917,977],[16,454,3,581,652,135,267,856,919,977],[16,454,135,329,658,393,69,856,919,977],[15,454,69,588,135,714,789,849,905],[17,5,522,457,651,710,393,69,922,985,1043],[16,454,69,588,5,711,778,853,913,969],[18,12,454,269,69,724,135,329,922,985,1043,1105],[16,454,135,586,3,709,780,853,913,969],[16,454,135,267,658,395,69,856,919,977],[17,5,520,459,649,710,395,69,922,985,1043],[15,454,69,588,135,712,789,849,907],[16,454,69,588,5,711,776,853,913,971],[18,12,454,333,69,724,135,267,922,985,1043,1105],[18,459,521,582,269,5,790,333,69,988,1051,1109],[16,454,135,584,3,709,780,853,913,971],[14,267,527,582,69,525,790,853],[14,459,518,395,69,724,787,841],[14,457,518,393,69,724,787,843],[13,391,451,581,656,713,779],[16,12,267,591,646,69,589,856,919,977],[16,12,459,582,333,69,790,853,913,969],[16,12,457,582,269,69,790,853,913,971],[14,391,15,579,645,720,777,843]]
def bankD11C8 : Array (List Nat) := #[[12,135,267,582,655,720],[14,326,71,584,135,718,789,849],[15,326,135,590,3,711,776,853,913],[14,262,71,586,135,718,789,849],[15,7,520,71,650,135,782,855,915],[15,262,135,590,3,711,778,853,913],[13,135,526,71,267,724,787],[15,8,135,590,329,71,790,853,913],[15,10,135,590,267,71,790,853,913],[14,135,526,267,3,711,788,851],[14,142,391,267,643,719,786,849],[16,326,386,7,648,135,782,855,915,977],[16,262,386,7,650,135,782,855,915,977],[15,76,135,590,7,267,790,853,913],[15,452,391,257,651,707,783,850,913],[15,142,393,578,329,719,774,853,913],[16,141,519,585,329,7,790,835,911,980],[17,386,7,586,135,718,195,840,921,981,1041],[16,135,526,393,642,329,7,856,919,979],[17,326,3,588,135,718,71,840,921,981,1041],[16,452,335,585,646,393,3,856,919,977],[15,142,395,578,267,719,774,853,913],[17,386,7,584,135,718,195,842,921,981,1041],[16,141,519,587,267,7,790,835,911,980],[16,135,526,395,642,267,7,856,919,979],[17,262,3,588,135,718,71,842,921,981,1041],[18,142,333,578,269,704,329,847,902,985,1045,1105],[16,452,271,587,646,395,3,856,919,977],[15,386,135,590,195,267,790,853,913],[17,386,8,135,654,195,329,856,919,979,1041],[17,386,10,135,654,195,267,856,919,979,1041],[16,386,135,590,267,7,771,854,917,977],[16,3,524,135,654,71,267,856,919,979],[17,135,526,195,329,724,3,393,922,985,1043],[17,135,526,195,267,724,3,395,922,985,1043],[16,142,267,591,646,3,589,856,919,977],[13,267,527,69,654,711,786],[15,326,7,584,69,711,782,853,913],[15,262,7,586,69,711,782,853,913],[14,69,519,590,7,267,790,853],[15,12,267,591,69,718,775,852,913],[16,329,518,15,77,709,777,839,916,979],[16,267,518,15,77,709,779,839,916,979],[16,384,69,583,654,193,267,856,919,977],[10,267,518,591]]
def bankD11C9 : Array (List Nat) := #[[12,135,326,585,655,720],[14,72,135,326,655,713,786,849],[12,135,326,591,656,713],[13,71,522,135,271,724,787],[15,8,71,586,457,135,790,853,913],[14,3,519,586,135,271,790,853],[14,329,71,592,457,135,790,853],[13,71,522,135,654,723,777],[16,10,267,71,658,135,457,856,919,977],[14,135,526,3,647,714,787,841],[14,326,76,135,271,724,787,849],[16,326,8,76,135,457,790,853,915,977],[15,76,7,586,135,271,790,853,913],[16,386,329,7,658,457,135,856,919,977],[15,326,141,583,9,707,783,852,913],[15,326,393,578,135,457,790,853,913],[14,326,79,141,647,722,785,841],[16,7,522,393,642,457,135,856,919,979],[15,386,7,586,135,718,789,849,905],[17,326,12,269,642,135,457,856,919,979,1041],[15,326,141,583,3,719,788,849,905],[15,386,195,586,271,135,790,853,913],[17,8,386,195,650,457,135,856,919,979,1041],[16,76,3,583,650,135,271,856,919,977],[17,395,514,329,7,724,457,135,922,985,1043],[16,3,524,71,650,135,271,856,919,979],[18,8,3,588,71,714,457,135,922,985,1045,1105],[16,202,141,583,651,9,771,847,918,977],[16,386,195,329,658,457,135,856,919,977],[15,386,135,590,195,714,789,849,905],[17,7,522,393,651,706,457,135,922,985,1043],[16,386,135,590,7,707,778,853,913,969],[17,3,524,71,329,724,135,457,922,985,1043],[16,3,524,135,654,71,778,855,915,969],[18,202,72,141,647,715,15,835,905,984,1043,1105],[16,142,335,582,3,395,790,853,913,969],[14,78,135,326,649,719,786,849],[16,8,326,457,78,709,775,852,915,977],[15,78,7,586,271,135,790,853,913],[16,78,271,135,658,7,329,856,919,977],[16,326,78,12,135,271,790,853,915,977],[17,78,326,393,640,271,135,856,919,979,1041],[17,78,384,193,650,271,135,856,919,979,1041],[18,78,384,271,135,724,193,329,922,985,1043,1105],[12,135,326,585,656,719],[13,326,271,69,647,722,785],[13,326,69,583,654,721,777],[14,7,522,271,69,711,788,851],[14,7,522,69,647,718,787,841],[15,326,384,271,69,711,788,851,913],[15,326,15,69,653,711,786,849,905],[16,384,193,586,271,69,775,854,917,977],[16,384,193,586,69,711,782,853,913,969],[13,326,69,583,648,721,783],[10,326,521,591]]
def bankD11C10 : Array (List Nat) := #[[12,135,262,587,655,720],[13,71,520,135,335,724,787],[14,3,519,584,135,335,790,853],[14,74,135,262,655,715,786,849],[15,74,7,584,459,135,790,853,913],[12,135,262,591,656,715],[14,267,71,592,459,135,790,853],[16,8,329,71,658,135,459,856,919,977],[13,71,520,135,654,723,779],[14,135,526,3,647,712,787,843],[14,262,76,135,335,724,787,849],[15,76,7,584,135,335,790,853,913],[16,262,10,76,135,459,790,853,915,977],[16,386,267,7,658,459,135,856,919,977],[15,262,141,583,11,707,783,852,913],[15,386,195,584,335,135,790,853,913],[16,76,3,583,648,135,335,856,919,977],[17,10,386,195,648,459,135,856,919,979,1041],[17,393,514,267,7,724,459,135,922,985,1043],[16,3,524,71,648,135,335,856,919,979],[16,200,141,583,649,11,771,847,918,977],[15,262,395,578,135,459,790,853,913],[16,7,520,395,642,459,135,856,919,979],[14,262,79,141,647,722,785,843],[15,386,7,584,135,718,789,849,907],[17,262,12,333,642,135,459,856,919,979,1041],[18,74,65,588,7,712,459,135,922,985,1045,1105],[15,262,141,583,3,719,788,849,907],[16,386,195,267,658,459,135,856,919,977],[17,7,520,395,649,706,459,135,922,985,1043],[15,386,135,590,195,712,789,849,907],[16,386,135,590,7,707,776,853,913,971],[17,3,524,71,267,724,135,459,922,985,1043],[18,200,74,141,647,713,15,835,907,984,1043,1105],[16,3,524,135,654,71,776,855,915,971],[16,142,271,582,3,393,790,853,913,971],[14,78,135,262,651,719,786,849],[15,78,7,584,335,135,790,853,913],[16,10,262,459,78,709,775,852,915,977],[16,78,335,135,658,7,267,856,919,977],[16,262,78,12,135,335,790,853,915,977],[17,78,384,193,648,335,135,856,919,979,1041],[17,78,262,395,640,335,135,856,919,979,1041],[18,78,384,335,135,724,193,267,922,985,1043,1105],[12,135,262,587,656,719],[14,271,71,592,335,135,790,853],[16,8,457,71,658,135,335,856,919,977],[16,10,459,135,658,71,271,856,919,977],[17,459,516,329,7,724,457,71,922,985,1043],[16,12,135,335,658,71,271,856,919,977],[17,393,512,271,71,724,335,135,922,985,1043],[17,395,512,335,135,724,271,71,922,985,1043],[18,395,521,576,271,71,790,335,135,988,1051,1109],[13,71,520,135,650,723,783],[14,135,522,3,647,712,787,847],[13,262,335,69,647,722,785],[14,7,520,335,69,711,788,851],[13,262,69,583,654,721,779],[14,7,520,69,647,718,787,843],[15,262,384,335,69,711,788,851,913],[16,384,193,584,335,69,775,854,917,977],[15,262,15,69,653,711,786,849,907],[16,384,193,584,69,711,782,853,913,971],[13,262,69,583,650,721,783],[14,7,520,69,647,714,787,847],[10,262,523,591]]
def bankD11C11 : Array (List Nat) := #[[11,135,267,591,656],[13,72,135,335,649,722,785],[11,135,335,592,649],[13,74,135,271,651,722,785],[15,8,74,135,459,713,788,851,913],[11,135,271,592,651],[13,267,527,514,645,711,786],[13,459,74,581,647,720,777],[13,457,72,581,647,720,779],[11,135,526,585,651],[13,76,135,267,655,722,785],[15,8,76,135,335,713,788,851,913],[15,10,76,135,271,715,788,851,913],[15,386,267,591,576,709,775,852,913],[14,141,519,257,651,707,783,850],[14,393,514,135,335,713,788,851],[13,76,135,335,658,721,777],[16,10,393,578,135,457,779,854,917,977],[15,386,459,10,645,711,786,849,905],[16,12,269,578,135,335,777,854,917,977],[14,141,519,11,643,719,786,841],[14,395,514,135,271,715,788,851],[16,8,395,578,135,459,777,854,917,977],[13,76,135,271,658,721,779],[15,386,457,8,645,711,786,849,907],[16,12,333,578,135,271,779,854,917,977],[17,333,514,269,640,135,459,841,920,983,1043],[14,141,519,9,643,719,786,843],[14,267,525,578,135,527,790,853],[14,395,514,459,135,724,787,841],[14,393,514,457,135,724,787,843],[13,451,389,583,656,713,779],[16,12,267,589,642,135,591,856,919,977],[16,12,333,578,135,459,790,853,913,969],[16,12,269,578,135,457,790,853,913,971],[14,389,519,15,643,722,777,843],[13,78,135,267,655,722,785],[15,8,78,135,335,713,788,851,913],[15,10,78,135,271,715,788,851,913],[14,135,515,590,267,513,790,853],[15,78,12,135,267,719,788,851,913],[16,78,393,576,135,329,783,854,917,977],[16,78,395,576,135,267,783,854,917,977],[16,78,267,589,640,135,591,856,919,977],[11,135,267,592,655],[13,271,523,514,645,711,786],[13,335,78,581,647,720,777],[14,135,513,586,271,515,790,853],[15,459,75,15,658,709,775,848,905],[15,12,135,579,586,713,783,852,913],[15,384,335,78,645,711,786,849,905],[16,384,135,577,650,271,579,856,919,977],[16,78,395,576,335,135,790,853,913,969],[13,329,72,581,647,720,783],[11,135,522,585,655],[13,335,521,514,645,711,786],[14,135,513,584,335,515,790,853],[13,271,78,581,647,720,779],[15,457,73,15,658,709,775,848,907],[15,12,135,579,584,715,783,852,913],[16,384,135,577,648,335,579,856,919,977],[15,384,271,78,645,711,786,849,907],[16,78,393,576,271,135,790,853,913,971],[13,267,74,581,647,720,783],[15,329,73,11,658,709,775,848,911],[11,135,520,587,655],[12,267,527,69,647,722],[12,335,69,583,656,713],[12,271,69,583,656,715],[12,69,519,590,649,715],[14,12,69,583,267,719,788,849],[14,384,335,69,647,722,785,841],[14,384,271,69,647,722,785,843],[14,449,77,581,647,720,777,843],[12,267,69,583,656,719],[12,69,519,586,649,719],[12,69,519,584,651,719],[9,267,527]]
def bankD12C0 : Array (List Nat) := #[[9,399,518]]
def bankD12C1 : Array (List Nat) := #[[11,263,399,581,656],[12,201,77,581,655,720],[13,201,3,589,645,719,784]]
def bankD12C2 : Array (List Nat) := #[[11,327,399,581,656],[13,72,327,399,645,722,785],[14,138,201,13,643,719,786,849],[12,203,77,581,655,720],[14,8,203,77,645,719,786,849],[13,203,3,589,645,719,784]]
def bankD12C3 : Array (List Nat) := #[[12,267,519,399,645,722],[14,72,329,583,399,709,788,849],[15,138,201,13,643,719,773,850,913],[14,74,267,583,399,709,788,849],[15,5,520,327,387,719,773,852,915],[15,136,203,13,643,719,773,850,913],[13,267,519,399,643,709,786],[15,8,327,585,387,719,773,852,913],[15,10,263,587,387,719,773,852,913],[14,263,523,13,643,719,773,850]]
def bankD12C4 : Array (List Nat) := #[[11,461,140,583,656],[13,140,263,451,653,722,785],[14,454,135,585,3,717,788,849],[13,140,327,451,653,722,785],[15,140,8,327,451,717,788,851,913],[14,454,135,587,3,717,788,849],[14,140,461,579,267,711,788,849],[16,8,454,77,139,711,777,852,915,977],[16,10,454,77,137,711,779,852,915,977],[15,454,135,588,267,3,790,853,913],[12,461,69,588,647,720],[14,454,13,69,649,711,786,849],[14,454,13,69,651,711,786,849],[15,206,13,73,645,715,775,850,913],[9,454,525]]
def bankD12C5 : Array (List Nat) := #[[12,461,518,269,644,723],[14,72,461,582,393,708,789,849],[15,454,135,588,3,709,776,853,913],[14,74,461,582,269,708,789,849],[16,454,74,5,648,135,780,855,915,977],[15,461,518,139,9,707,781,852,915],[15,461,518,329,642,393,772,855,915],[17,8,461,582,329,706,393,836,921,981,1041],[17,10,461,582,393,708,267,834,921,981,1041],[16,461,518,393,644,329,3,856,919,979],[14,76,461,582,269,708,789,849],[15,454,5,584,69,711,780,853,913],[16,76,10,461,646,269,772,855,915,977],[17,76,329,576,461,710,269,836,921,981,1041],[11,263,453,592,653],[13,461,518,269,69,724,787],[15,8,461,582,393,69,790,853,913],[15,320,461,582,269,69,790,853,913],[16,461,518,329,640,393,69,856,919,979],[12,263,79,581,656,717],[13,263,3,591,645,720,781]]
def bankD12C6 : Array (List Nat) := #[[12,461,518,333,644,723],[14,72,461,582,333,708,789,849],[15,461,518,137,11,707,781,852,915],[14,74,461,582,395,708,789,849],[16,454,8,69,650,135,780,855,915,977],[15,454,135,588,3,709,778,853,913],[15,461,518,267,642,395,772,855,915],[17,8,461,582,395,708,329,834,921,981,1041],[17,10,461,582,267,706,395,836,921,981,1041],[16,461,518,395,644,267,3,856,919,979],[14,76,461,582,333,708,789,849],[16,76,8,461,646,333,772,855,915,977],[15,454,5,586,69,711,780,853,913],[17,76,267,576,461,710,333,836,921,981,1041],[11,327,453,592,653],[15,461,518,333,644,269,770,855,915],[17,8,461,582,333,708,393,834,921,981,1041],[17,10,461,582,269,706,395,836,921,981,1041],[18,454,65,584,129,714,69,839,908,985,1045,1105],[13,454,137,75,658,721,781],[14,454,137,3,651,722,785,845],[13,461,518,333,69,724,787],[15,256,461,582,333,69,790,853,913],[15,10,461,582,395,69,790,853,913],[16,461,518,267,640,395,69,856,919,979],[12,327,79,581,656,717],[14,454,11,69,649,722,785,845],[13,327,3,591,645,720,781]]
def bankD12C7 : Array (List Nat) := #[[13,461,518,267,653,708,787],[15,72,461,582,333,713,772,853,913],[16,333,516,201,15,707,781,837,916,979],[15,74,461,582,269,715,772,853,913],[17,454,5,584,69,714,135,844,921,981,1041],[16,269,516,203,15,707,781,837,916,979],[15,454,135,588,267,69,790,853,913],[17,8,454,135,652,329,69,856,919,979,1041],[17,10,454,135,652,267,69,856,919,979,1041],[16,454,135,588,267,3,773,854,917,977],[15,76,461,582,267,717,772,853,913],[16,15,517,589,333,69,790,839,905,980],[16,15,517,589,269,69,790,839,907,980],[16,206,71,581,652,5,267,856,919,977],[12,453,267,583,656,717],[15,324,461,582,69,269,790,853,913],[17,8,324,461,646,393,69,856,919,979,1041],[16,5,522,461,646,269,69,856,919,979],[17,461,518,393,69,724,329,5,922,985,1043],[14,324,201,79,645,722,785,845],[15,324,201,3,655,709,786,849,909],[15,260,461,582,69,333,790,853,913],[16,5,520,461,646,333,69,856,919,979],[17,10,260,461,646,395,69,856,919,979,1041],[17,461,518,395,69,724,267,5,922,985,1043],[14,260,203,79,645,722,785,845],[15,454,5,584,69,714,789,849,909],[15,260,203,3,655,709,786,849,909],[14,461,518,69,267,717,788,851],[16,8,461,582,69,333,777,854,917,977],[16,10,461,582,69,269,779,854,917,977],[16,454,69,583,652,267,577,856,919,977],[13,206,69,267,658,721,781],[15,454,329,8,643,709,786,849,909],[15,454,267,10,643,709,786,849,909],[14,454,267,3,645,722,785,845]]
def bankD12C8 : Array (List Nat) := #[[11,399,142,583,656],[13,142,263,387,655,722,785],[14,390,135,585,3,719,788,849],[13,142,327,387,655,722,785],[15,142,8,327,387,719,788,851,913],[14,390,135,587,3,719,788,849],[14,142,399,579,267,711,788,849],[16,8,390,79,139,711,777,852,915,977],[16,10,390,79,137,711,779,852,915,977],[15,390,135,590,267,3,790,853,913],[12,71,524,135,654,723],[14,256,71,588,135,718,789,849],[14,320,71,588,135,718,789,849],[15,71,524,449,261,715,775,852,915],[13,135,526,3,647,716,787],[14,142,269,578,399,710,789,849],[15,3,520,135,654,71,780,855,915],[16,258,10,135,654,195,780,855,915,977],[17,142,329,576,269,706,399,838,921,981,1041],[15,258,135,590,7,707,780,853,913],[15,142,399,582,3,269,790,853,913],[14,142,333,578,399,710,789,849],[16,322,8,135,654,195,780,855,915,977],[15,3,522,135,654,71,780,855,915],[17,142,267,576,333,706,399,838,921,981,1041],[15,322,135,590,7,707,780,853,913],[17,142,333,578,269,704,399,838,921,981,1041],[15,142,399,582,3,333,790,853,913],[15,142,399,582,267,717,770,853,913],[17,322,135,590,3,712,195,844,921,981,1041],[17,258,135,590,3,714,195,844,921,981,1041],[16,135,526,195,652,3,267,856,919,979],[16,7,524,451,261,715,775,845,916,979],[17,322,142,399,646,3,269,856,919,979,1041],[17,258,142,399,646,3,333,856,919,979,1041],[16,142,399,582,3,267,781,854,917,977],[12,399,69,590,647,720],[14,390,15,69,649,711,786,849],[14,390,15,69,651,711,786,849],[15,204,15,73,645,715,775,850,913],[13,7,524,69,647,718,787],[15,256,193,588,69,711,782,853,913],[15,320,193,588,69,711,782,853,913],[16,204,15,73,645,715,775,845,914,977],[9,390,527]]
def bankD12C9 : Array (List Nat) := #[[12,399,518,271,644,723],[14,72,399,582,457,708,789,849],[15,390,135,590,3,709,776,853,913],[14,74,399,582,271,708,789,849],[16,390,74,5,648,135,782,855,915,977],[15,399,518,139,9,707,783,852,915],[15,399,518,329,642,457,772,855,915],[17,8,399,582,329,706,457,836,921,981,1041],[17,10,399,582,457,708,267,834,921,981,1041],[16,399,518,457,644,329,3,856,919,979],[14,76,271,580,461,710,789,849],[15,5,520,71,652,135,782,855,915],[16,260,10,71,652,197,782,855,915,977],[17,76,329,576,271,708,461,838,921,981,1041],[15,260,197,590,3,711,780,853,913],[15,69,520,71,652,135,782,855,915],[16,71,524,135,654,3,773,840,919,979],[17,10,461,582,457,708,393,834,921,981,1041],[18,320,71,588,135,718,69,833,904,985,1045,1105],[16,69,520,197,654,3,775,844,919,979],[16,461,518,457,644,393,3,856,919,979],[15,271,516,333,642,461,774,855,915],[17,8,333,578,399,710,457,836,921,981,1041],[17,10,271,580,461,710,395,834,921,981,1041],[18,3,522,5,648,71,780,135,910,987,1047,1107],[17,12,271,580,333,706,461,838,921,981,1041],[18,322,5,584,197,718,7,835,908,985,1045,1105],[16,271,516,461,646,333,3,856,919,979],[16,399,518,271,644,333,777,834,919,979],[18,8,399,582,457,708,333,841,898,985,1045,1105],[18,10,399,582,271,708,393,843,898,985,1045,1105],[18,136,135,590,195,716,329,3,922,985,1045,1105],[18,12,271,580,461,710,329,845,898,985,1045,1105],[18,322,461,582,457,708,393,3,922,985,1045,1105],[18,204,197,590,131,712,333,3,922,985,1045,1105],[17,399,518,271,644,3,333,841,920,983,1043],[14,78,399,582,271,708,789,849],[15,390,5,584,69,711,782,853,913],[16,78,10,399,646,271,772,855,915,977],[17,78,329,576,399,710,271,836,921,981,1041],[15,260,7,588,71,709,782,853,913],[16,129,520,193,652,69,775,846,919,979],[17,78,333,576,271,708,399,838,921,981,1041],[18,78,399,582,271,708,333,841,896,985,1045,1105],[11,263,389,592,655],[13,399,518,271,69,724,787],[15,8,399,582,457,69,790,853,913],[15,320,399,582,271,69,790,853,913],[16,399,518,329,640,457,69,856,919,979],[15,12,461,582,69,271,790,853,913],[16,399,518,393,640,457,69,856,919,979],[16,333,512,399,646,271,69,856,919,979],[17,399,518,333,649,704,271,69,922,985,1043],[12,263,77,581,656,719],[13,263,3,589,645,720,783]]
def bankD12C10 : Array (List Nat) := #[[12,399,518,335,644,723],[14,72,399,582,335,708,789,849],[15,399,518,137,11,707,783,852,915],[14,74,399,582,459,708,789,849],[16,390,8,69,650,135,782,855,915,977],[15,390,135,590,3,709,778,853,913],[15,399,518,267,642,459,772,855,915],[17,8,399,582,459,708,329,834,921,981,1041],[17,10,399,582,267,706,459,836,921,981,1041],[16,399,518,459,644,267,3,856,919,979],[14,76,335,580,461,710,789,849],[16,324,8,71,652,197,782,855,915,977],[15,5,522,71,652,135,782,855,915],[17,76,267,576,335,708,461,838,921,981,1041],[15,324,197,590,3,711,780,853,913],[15,335,516,269,642,461,774,855,915],[17,8,335,580,461,710,393,834,921,981,1041],[17,10,269,578,399,710,459,836,921,981,1041],[18,3,520,5,650,71,780,135,910,987,1047,1107],[17,12,335,580,269,706,461,838,921,981,1041],[16,335,516,461,646,269,3,856,919,979],[15,69,522,71,652,135,782,855,915],[17,8,461,582,459,708,395,834,921,981,1041],[16,71,524,135,654,3,773,842,919,979],[18,256,71,588,135,718,69,833,906,985,1045,1105],[16,69,522,197,654,3,775,844,919,979],[18,256,69,586,197,718,71,833,908,985,1045,1105],[16,461,518,459,644,395,3,856,919,979],[16,399,518,335,644,269,779,834,919,979],[18,8,399,582,335,708,395,841,898,985,1045,1105],[18,10,399,582,459,708,269,843,898,985,1045,1105],[18,138,135,590,195,716,267,3,922,985,1045,1105],[18,12,335,580,461,710,267,845,898,985,1045,1105],[18,204,197,590,131,714,269,3,922,985,1045,1105],[18,258,461,582,459,708,395,3,922,985,1045,1105],[17,399,518,335,644,3,269,843,920,983,1043],[14,78,399,582,335,708,789,849],[16,78,8,399,646,335,772,855,915,977],[15,390,5,586,69,711,782,853,913],[17,78,267,576,399,710,335,836,921,981,1041],[15,324,7,588,71,709,782,853,913],[17,78,269,576,335,708,399,838,921,981,1041],[16,129,522,193,652,69,775,846,919,979],[18,78,399,582,335,708,269,843,896,985,1045,1105],[11,327,389,592,655],[15,399,518,335,644,271,770,855,915],[17,8,399,582,335,708,457,834,921,981,1041],[17,10,399,582,271,706,459,836,921,981,1041],[18,390,65,584,129,714,69,839,910,985,1045,1105],[17,12,335,580,271,706,461,838,921,981,1041],[18,324,65,584,193,716,71,837,910,985,1045,1105],[18,258,129,586,193,716,135,835,910,985,1045,1105],[18,3,15,141,85,597,598,843,520,903,800,995],[13,390,137,75,658,721,783],[14,390,137,3,651,722,785,847],[13,399,518,335,69,724,787],[15,256,399,582,335,69,790,853,913],[15,10,399,582,459,69,790,853,913],[16,399,518,267,640,459,69,856,919,979],[15,12,461,582,69,335,790,853,913],[16,269,512,399,646,335,69,856,919,979],[16,399,518,395,640,459,69,856,919,979],[17,399,518,269,651,704,335,69,922,985,1043],[12,327,77,581,656,719],[14,390,11,69,649,722,785,847],[13,327,3,589,645,720,783]]
def bankD12C11 : Array (List Nat) := #[[13,399,518,267,655,708,787],[15,72,399,582,335,713,772,853,913],[16,335,516,201,13,707,783,837,916,979],[15,74,399,582,271,715,772,853,913],[17,390,5,584,69,714,135,846,921,981,1041],[16,271,516,203,13,707,783,837,916,979],[15,390,135,590,267,69,790,853,913],[17,8,390,135,654,329,69,856,919,979,1041],[17,10,390,135,654,267,69,856,919,979,1041],[16,390,135,590,267,3,773,854,917,977],[15,76,461,582,267,719,772,853,913],[17,324,71,588,5,712,197,846,921,981,1041],[17,260,71,588,5,714,197,846,921,981,1041],[16,71,524,197,654,5,267,856,919,979],[16,206,141,9,643,715,775,847,914,977],[16,461,518,269,642,335,777,836,919,979],[18,8,461,582,393,706,335,841,900,985,1045,1105],[18,10,461,582,269,706,457,843,900,985,1045,1105],[18,72,71,588,197,718,329,5,922,985,1045,1105],[18,12,461,582,269,706,335,841,900,985,1045,1105],[17,461,518,335,649,708,269,3,922,985,1043],[16,461,518,333,642,271,779,836,919,979],[18,8,461,582,333,706,459,841,900,985,1045,1105],[18,10,461,582,395,706,271,843,900,985,1045,1105],[18,74,71,588,197,718,267,5,922,985,1045,1105],[18,12,461,582,333,706,271,843,900,985,1045,1105],[18,129,141,79,21,597,598,843,520,903,800,995],[17,461,518,271,651,708,333,3,922,985,1043],[16,195,524,197,654,69,267,856,919,979],[18,8,195,588,197,718,69,329,922,985,1045,1105],[18,10,195,588,197,718,69,267,922,985,1045,1105],[17,71,524,135,654,267,3,837,920,983,1043],[17,197,526,7,643,716,69,267,922,985,1043],[18,131,141,531,201,599,79,715,668,833,800,995],[18,131,141,531,203,599,79,713,668,833,800,995],[17,461,518,267,655,708,3,653,922,985,1043],[15,78,399,582,267,719,772,853,913],[16,13,517,591,335,69,790,839,905,980],[16,13,517,591,271,69,790,839,907,980],[16,204,71,581,654,5,267,856,919,977],[16,71,526,389,257,715,775,847,916,979],[18,78,269,576,399,710,329,847,900,985,1045,1105],[18,78,333,576,399,710,267,847,900,985,1045,1105],[17,193,524,71,645,718,129,267,922,985,1043],[12,389,267,583,656,719],[15,324,399,582,69,271,790,853,913],[17,8,324,399,646,457,69,856,919,979,1041],[16,5,522,399,646,271,69,856,919,979],[17,399,518,457,69,724,329,5,922,985,1043],[17,324,12,461,646,69,271,856,919,979,1041],[18,324,399,582,393,704,457,69,922,985,1045,1105],[18,206,193,588,5,714,271,69,922,985,1045,1105],[18,5,15,531,201,599,141,715,668,835,800,995],[14,324,201,77,645,722,785,847],[15,324,201,3,653,709,786,849,911],[15,260,399,582,69,335,790,853,913],[16,5,520,399,646,335,69,856,919,979],[17,10,260,399,646,459,69,856,919,979,1041],[17,399,518,459,69,724,267,5,922,985,1043],[17,260,12,461,646,69,335,856,919,979,1041],[18,206,193,588,5,712,335,69,922,985,1045,1105],[18,260,399,582,395,704,459,69,922,985,1045,1105],[18,5,15,531,203,599,141,713,668,835,800,995],[14,260,203,77,645,722,785,847],[15,390,5,584,69,714,789,849,911],[15,260,203,3,653,709,786,849,911],[14,399,518,69,267,719,788,851],[16,8,399,582,69,335,777,854,917,977],[16,10,399,582,69,271,779,854,917,977],[16,390,69,583,654,267,577,856,919,977],[16,12,461,582,69,267,783,854,917,977],[17,461,518,269,640,69,335,841,920,983,1043],[17,461,518,333,640,69,271,843,920,983,1043],[17,399,518,267,653,704,69,655,922,985,1043],[13,204,69,267,658,721,783],[15,390,329,8,643,709,786,849,911],[15,390,267,10,643,709,786,849,911],[14,390,267,3,645,722,785,847]]
def bankD12C12 : Array (List Nat) := #[[10,399,135,592],[12,72,135,399,658,721],[13,135,521,3,653,719,786],[12,74,135,399,658,721],[14,8,74,135,399,724,787,849],[13,135,523,3,653,719,786],[13,399,515,267,645,711,786],[15,8,329,578,135,399,790,853,913],[15,10,267,578,135,399,790,853,913],[14,137,519,587,13,707,783,852],[12,461,76,581,647,720],[14,76,256,461,135,724,787,849],[14,76,320,461,135,724,787,849],[15,76,449,589,261,715,775,852,913],[10,135,526,589],[13,269,514,461,135,724,787],[15,8,393,578,135,461,790,853,913],[15,320,269,578,461,135,790,853,913],[16,329,512,269,642,461,135,856,919,979],[12,451,137,583,656,717],[13,137,519,3,655,722,781],[13,333,514,461,135,724,787],[15,256,333,578,461,135,790,853,913],[15,10,395,578,135,461,790,853,913],[16,267,512,333,642,461,135,856,919,979],[12,451,139,583,656,717],[14,322,15,135,649,722,785,845],[13,139,519,3,655,722,781],[14,267,525,578,461,135,790,853],[16,256,329,589,642,461,135,856,919,977],[16,320,267,589,642,461,135,856,919,977],[16,76,15,579,653,137,775,843,918,977],[13,451,261,587,647,720,781],[15,322,15,579,135,713,788,849,909],[15,258,15,579,135,715,788,849,909],[14,15,515,137,647,715,786,845],[12,399,78,581,647,720],[14,78,256,399,135,724,787,849],[14,78,320,399,135,724,787,849],[15,78,385,591,261,715,775,852,913],[14,461,77,15,658,709,775,848],[15,78,269,576,399,135,790,853,913],[15,78,333,576,399,135,790,853,913],[16,78,267,589,640,399,135,856,919,977],[10,135,524,591],[13,271,514,399,135,724,787],[15,8,457,578,135,399,790,853,913],[15,320,271,578,399,135,790,853,913],[16,329,512,271,642,399,135,856,919,979],[15,12,271,578,461,135,790,853,913],[16,271,514,269,640,461,135,856,919,979],[16,271,514,333,640,461,135,856,919,979],[17,271,514,329,653,704,399,135,922,985,1043],[12,387,137,583,656,719],[13,137,519,3,653,722,783],[13,335,514,399,135,724,787],[15,256,335,578,399,135,790,853,913],[15,10,459,578,135,399,790,853,913],[16,267,512,335,642,399,135,856,919,979],[15,12,335,578,461,135,790,853,913],[16,335,514,269,640,461,135,856,919,979],[16,335,514,333,640,461,135,856,919,979],[17,335,514,267,653,704,399,135,922,985,1043],[12,387,139,583,656,719],[14,322,13,135,649,722,785,847],[13,139,519,3,653,722,783],[14,267,527,578,399,135,790,853],[16,256,329,591,642,399,135,856,919,977],[16,320,267,591,642,399,135,856,919,977],[16,78,13,579,655,137,775,843,918,977],[16,12,267,591,642,461,135,856,919,977],[17,269,512,329,655,706,461,135,922,985,1043],[17,333,512,267,655,706,461,135,922,985,1043],[18,12,450,15,643,717,137,839,907,984,1043,1105],[13,387,261,587,647,720,783],[15,322,13,579,135,713,788,849,911],[15,258,13,579,135,715,788,849,911],[14,13,515,137,647,715,786,847],[11,399,69,583,656],[13,256,399,69,647,722,785],[13,320,399,69,647,722,785],[14,385,527,73,645,715,775,850],[11,69,519,590,653],[13,449,69,585,647,720,781],[13,449,69,587,647,720,781],[14,449,73,581,651,711,784,845],[11,69,519,588,655],[13,385,69,585,647,720,783],[13,385,69,587,647,720,783],[14,385,73,581,651,711,784,847],[8,399]]
def bankD13C0 : Array (List Nat) := #[[10,269,527,582]]
def bankD13C1 : Array (List Nat) := #[[12,135,399,582,649,720],[13,399,521,69,648,711,786],[10,399,518,585]]
def bankD13C2 : Array (List Nat) := #[[12,327,269,591,645,720],[14,72,327,399,645,713,786,849],[15,138,399,585,3,712,775,852,913],[13,327,269,579,655,709,784],[15,256,327,387,655,709,777,850,913],[14,203,9,579,653,709,783,848]]
def bankD13C3 : Array (List Nat) := #[[13,329,516,399,649,710,787],[15,72,329,580,399,713,774,853,913],[12,327,399,581,656,713],[15,74,267,580,399,713,774,853,913],[16,5,520,327,387,719,773,841,916,979],[16,136,203,13,643,719,773,841,914,977],[14,399,521,582,329,69,790,853],[13,327,387,591,645,720,777],[16,10,399,585,646,267,69,856,919,977],[14,327,13,579,655,709,784,841]]
def bankD13C4 : Array (List Nat) := #[[12,135,271,582,653,720],[14,454,71,584,135,716,789,849],[15,454,135,588,3,711,776,853,913],[14,140,327,271,643,717,786,849],[16,454,322,7,648,135,780,855,915,977],[15,388,327,257,655,707,781,850,913],[15,140,329,578,457,717,774,853,913],[16,139,519,585,457,7,790,835,909,980],[17,454,3,586,135,716,71,840,921,981,1041],[16,388,461,585,646,329,3,856,919,977],[13,271,525,69,652,711,786],[15,454,7,584,69,711,780,853,913],[15,10,271,589,69,716,775,852,913],[16,457,518,13,75,709,777,839,916,979],[10,271,518,589]]
def bankD13C5 : Array (List Nat) := #[[12,135,454,585,653,720],[14,72,135,454,653,713,786,849],[12,135,454,589,656,713],[14,454,74,135,269,724,787,849],[16,454,8,74,135,393,790,853,915,977],[15,454,139,583,9,707,781,852,913],[15,454,329,578,135,393,790,853,913],[14,454,77,139,647,722,785,841],[17,454,10,267,642,135,393,856,919,979,1041],[15,454,139,583,3,717,788,849,905],[14,76,135,454,649,717,786,849],[16,8,454,393,76,709,775,852,915,977],[16,454,76,10,135,269,790,853,915,977],[17,76,454,329,640,269,135,856,919,979,1041],[12,135,454,585,656,717],[13,454,269,69,647,722,785],[13,454,69,583,652,721,777],[15,454,320,269,69,711,788,851,913],[15,454,13,69,651,711,786,849,905],[13,454,69,583,648,721,781],[10,454,521,589]]
def bankD13C6 : Array (List Nat) := #[[13,333,516,271,653,710,787],[15,72,333,580,461,713,774,853,913],[16,461,518,137,11,707,781,839,916,979],[15,74,395,580,271,717,774,853,913],[17,454,69,586,7,712,135,844,921,981,1041],[16,140,203,9,643,719,773,845,914,977],[16,395,516,267,642,461,777,838,919,979],[18,8,395,580,329,706,461,841,902,985,1045,1105],[18,10,395,580,267,706,461,841,902,985,1045,1105],[17,395,516,461,649,710,267,3,922,985,1043],[15,76,333,580,271,717,774,853,913],[16,11,519,589,461,71,790,837,905,980],[16,69,524,327,257,719,773,845,916,979],[18,76,267,576,333,708,457,845,902,985,1045,1105],[12,327,271,581,656,717],[15,454,333,580,71,269,790,853,913],[17,8,454,333,644,393,71,856,919,979,1041],[17,454,10,395,644,71,269,856,919,979,1041],[18,454,333,580,329,704,393,71,922,985,1045,1105],[14,454,137,75,647,722,785,845],[15,454,137,3,651,711,786,849,909],[14,271,525,582,333,69,790,853],[16,256,457,589,646,333,69,856,919,977],[16,10,271,589,646,395,69,856,919,977],[17,267,512,457,653,710,395,69,922,985,1043],[13,327,259,591,645,720,781],[15,454,11,583,69,713,788,849,909],[14,327,9,579,655,709,784,845]]
def bankD13C7 : Array (List Nat) := #[[14,135,327,453,658,713,781,848],[16,454,72,135,324,717,777,852,915,977],[13,461,518,333,644,723,777],[15,454,69,586,135,269,790,853,913],[17,454,8,69,650,135,393,856,919,979,1041],[16,454,3,581,650,135,269,856,919,977],[16,454,135,393,658,329,69,856,919,977],[15,454,69,586,135,716,789,849,905],[18,10,454,267,69,724,135,393,922,985,1043,1105],[16,454,135,588,3,709,778,853,913,969],[16,454,76,135,324,713,781,852,915,977],[18,200,15,581,653,333,69,856,903,969,1046,1105],[17,454,76,5,650,135,269,856,919,979,1041],[17,69,524,457,653,710,329,5,922,985,1043],[13,457,518,329,644,723,781],[15,454,324,269,69,711,788,851,913],[15,454,333,71,652,709,786,849,905],[16,454,5,586,269,69,775,854,917,977],[16,454,5,586,69,711,780,853,913,969],[15,454,329,71,648,709,786,849,909],[12,327,453,592,649,717],[16,454,135,269,658,333,69,856,919,977],[17,5,520,461,649,710,333,69,922,985,1043],[18,10,454,395,69,724,135,269,922,985,1043,1105],[18,461,521,582,267,5,790,395,69,988,1051,1109],[15,454,69,586,135,712,789,849,909],[16,454,69,586,5,711,776,853,913,973],[16,454,135,584,3,709,778,853,913,973],[14,269,527,582,69,523,790,853],[14,461,518,333,69,724,787,841],[16,10,269,591,646,69,587,856,919,977],[16,10,461,582,395,69,790,853,913,969],[14,457,518,329,69,724,787,845],[13,327,451,581,656,713,781],[16,10,457,582,267,69,790,853,913,973],[14,327,15,579,645,720,777,845]]
def bankD13C8 : Array (List Nat) := #[[12,135,269,582,655,720],[14,390,71,584,135,718,789,849],[15,390,135,590,3,711,776,853,913],[14,142,327,269,643,719,786,849],[16,390,322,7,648,135,782,855,915,977],[15,452,327,257,653,707,783,850,913],[15,142,329,578,393,719,774,853,913],[16,139,519,585,393,7,790,835,911,980],[17,390,3,586,135,718,71,840,921,981,1041],[16,452,399,585,646,329,3,856,919,977],[14,262,71,588,135,718,789,849],[15,7,520,71,652,135,782,855,915],[16,262,320,71,652,135,782,855,915,977],[17,320,71,588,135,718,193,840,921,981,1041],[15,262,135,590,3,711,780,853,913],[13,135,526,71,269,724,787],[15,8,135,590,393,71,790,853,913],[15,10,135,590,71,269,790,853,913],[16,135,526,329,640,393,71,856,919,979],[15,12,135,590,269,71,790,853,913],[14,135,526,269,3,711,788,851],[15,142,333,578,269,719,774,853,913],[17,322,7,584,135,718,195,844,921,981,1041],[17,262,3,586,135,718,71,844,921,981,1041],[18,142,395,578,267,704,393,847,902,985,1045,1105],[16,139,519,589,269,7,790,835,911,980],[16,135,526,333,642,269,7,856,919,979],[16,452,271,589,646,333,3,856,919,977],[15,322,135,590,195,269,790,853,913],[17,322,8,135,654,195,393,856,919,979,1041],[16,3,522,135,654,71,269,856,919,979],[17,135,526,195,393,724,3,329,922,985,1043],[17,322,12,135,654,195,269,856,919,979,1041],[16,322,135,590,269,7,771,854,917,977],[17,135,526,195,269,724,3,333,922,985,1043],[16,142,269,591,646,3,587,856,919,977],[13,269,527,69,654,711,786],[15,390,7,584,69,711,782,853,913],[15,10,269,591,69,718,775,852,913],[16,393,518,15,75,709,777,839,916,979],[15,262,7,588,69,711,782,853,913],[14,69,519,590,7,269,790,853],[16,269,518,15,75,709,781,839,916,979],[16,320,69,583,654,193,269,856,919,977],[10,269,518,591]]
def bankD13C9 : Array (List Nat) := #[[12,135,390,585,655,720],[14,72,135,390,655,713,786,849],[12,135,390,591,656,713],[14,390,74,135,271,724,787,849],[16,390,8,74,135,457,790,853,915,977],[15,390,139,583,9,707,783,852,913],[15,390,329,578,135,457,790,853,913],[14,390,79,139,647,722,785,841],[17,390,10,267,642,135,457,856,919,979,1041],[15,390,139,583,3,719,788,849,905],[13,71,524,135,271,724,787],[15,8,71,588,457,135,790,853,913],[15,10,71,588,135,271,790,853,913],[16,71,524,329,640,457,135,856,919,979],[14,3,519,588,135,271,790,853],[14,393,71,592,457,135,790,853],[13,71,524,135,654,723,777],[16,10,135,457,658,71,393,856,919,977],[15,320,71,588,135,718,789,849,905],[16,12,269,71,658,135,457,856,919,977],[14,135,526,3,647,716,787,841],[15,322,195,588,271,135,790,853,913],[17,8,322,195,652,457,135,856,919,979,1041],[16,3,522,71,652,135,271,856,919,979],[18,8,3,586,71,716,457,135,922,985,1045,1105],[16,74,3,583,652,135,271,856,919,977],[17,333,514,393,7,724,457,135,922,985,1043],[16,204,139,583,653,9,771,847,918,977],[16,322,195,393,658,457,135,856,919,977],[15,322,135,590,195,716,789,849,905],[17,3,522,71,393,724,135,457,922,985,1043],[16,3,522,135,654,71,780,855,915,969],[17,7,524,329,653,706,457,135,922,985,1043],[16,322,135,590,7,707,780,853,913,969],[18,204,72,139,647,717,15,835,905,984,1043,1105],[16,142,399,582,3,333,790,853,913,969],[14,78,135,390,649,719,786,849],[16,8,390,457,78,709,775,852,915,977],[16,390,78,10,135,271,790,853,915,977],[17,78,390,329,640,271,135,856,919,979,1041],[15,78,7,588,271,135,790,853,913],[16,78,271,135,658,7,393,856,919,977],[17,78,320,193,652,271,135,856,919,979,1041],[18,78,320,271,135,724,193,393,922,985,1043,1105],[12,135,390,585,656,719],[13,390,271,69,647,722,785],[13,390,69,583,654,721,777],[15,390,320,271,69,711,788,851,913],[15,390,15,69,651,711,786,849,905],[14,7,524,271,69,711,788,851],[14,7,524,69,647,718,787,841],[16,320,193,588,271,69,775,854,917,977],[16,320,193,588,69,711,782,853,913,969],[13,390,69,583,648,721,783],[10,390,521,591]]
def bankD13C10 : Array (List Nat) := #[[13,335,516,269,655,710,787],[15,72,335,580,399,713,774,853,913],[16,399,518,137,11,707,783,839,916,979],[15,74,459,580,269,719,774,853,913],[17,390,69,586,7,712,135,846,921,981,1041],[16,142,203,9,643,717,773,847,914,977],[16,459,516,267,642,399,777,838,919,979],[18,8,459,580,329,706,399,841,902,985,1045,1105],[18,10,459,580,267,706,399,841,902,985,1045,1105],[17,459,516,399,649,710,267,3,922,985,1043],[15,76,335,580,271,717,774,853,913],[17,324,7,584,71,716,197,846,921,981,1041],[17,262,5,586,71,716,135,846,921,981,1041],[18,76,459,580,267,704,457,845,902,985,1045,1105],[16,271,518,141,11,707,783,839,916,979],[15,324,197,590,269,71,790,853,913],[17,8,324,197,654,393,71,856,919,979,1041],[16,5,522,135,654,71,269,856,919,979],[18,8,5,586,135,718,393,71,922,985,1045,1105],[17,12,324,197,654,269,71,856,919,979,1041],[16,324,197,590,269,3,775,854,917,977],[16,459,516,395,642,271,781,838,919,979],[18,8,459,580,395,706,461,841,902,985,1045,1105],[18,10,459,580,395,706,271,845,902,985,1045,1105],[18,193,203,79,21,597,598,845,520,901,800,995],[18,12,459,580,333,706,271,845,902,985,1045,1105],[18,76,69,586,135,718,269,7,922,985,1045,1105],[17,459,516,271,653,710,395,3,922,985,1043],[16,131,522,135,654,71,269,856,919,979],[18,8,131,586,135,718,71,393,922,985,1045,1105],[17,135,526,5,643,714,71,269,922,985,1043],[18,195,203,531,137,599,79,717,668,833,800,995],[18,12,131,586,135,718,71,269,922,985,1045,1105],[17,69,522,197,654,269,3,839,920,983,1043],[18,195,203,531,141,599,79,713,668,833,800,995],[17,459,516,269,655,710,3,651,922,985,1043],[15,78,335,580,269,719,774,853,913],[16,11,519,591,399,71,790,837,905,980],[16,69,526,327,257,717,773,847,916,979],[18,78,267,576,335,708,393,847,902,985,1045,1105],[16,11,519,591,271,71,790,837,909,980],[16,138,69,583,654,7,269,856,919,977],[18,78,395,576,335,708,269,847,902,985,1045,1105],[17,129,522,69,647,718,193,269,922,985,1043],[12,327,269,581,656,719],[15,390,335,580,71,271,790,853,913],[17,8,390,335,644,457,71,856,919,979,1041],[17,390,10,459,644,71,271,856,919,979,1041],[18,390,335,580,329,704,457,71,922,985,1045,1105],[16,7,524,335,644,271,71,856,919,979],[17,335,516,457,71,724,393,7,922,985,1043],[18,142,129,586,7,716,271,71,922,985,1045,1105],[18,7,15,531,137,599,203,717,668,835,800,995],[14,390,137,75,647,722,785,847],[15,390,137,3,651,711,786,849,911],[14,269,527,582,335,69,790,853],[16,256,393,591,646,335,69,856,919,977],[16,10,269,591,646,459,69,856,919,977],[17,267,512,393,655,710,459,69,922,985,1043],[16,384,269,591,646,335,69,856,919,977],[16,206,11,583,655,73,773,845,918,977],[17,395,512,269,655,710,459,69,922,985,1043],[18,10,454,15,647,715,73,837,909,984,1043,1105],[13,327,259,589,645,720,783],[15,390,11,583,69,713,788,849,911],[14,327,9,579,653,709,784,847]]
def bankD13C11 : Array (List Nat) := #[[14,135,327,389,658,713,783,848],[16,390,72,135,324,719,777,852,915,977],[13,399,518,335,644,723,777],[15,390,69,586,135,271,790,853,913],[17,390,8,69,650,135,457,856,919,979,1041],[16,390,3,581,650,135,271,856,919,977],[16,390,135,457,658,329,69,856,919,977],[15,390,69,586,135,718,789,849,905],[18,10,390,267,69,724,135,457,922,985,1043,1105],[16,390,135,590,3,709,778,853,913,969],[15,324,71,588,197,271,790,853,913],[17,324,8,71,652,197,457,856,919,979,1041],[16,5,522,71,652,135,271,856,919,979],[17,71,524,197,457,724,5,329,922,985,1043],[16,324,3,583,652,197,271,856,919,977],[16,324,197,457,658,393,71,856,919,977],[15,324,71,588,197,718,789,849,905],[17,5,522,135,457,724,71,393,922,985,1043],[16,5,522,71,652,135,782,855,915,969],[18,12,324,269,71,724,197,457,922,985,1043,1105],[16,324,197,590,3,711,780,853,913,969],[16,69,522,71,652,135,271,856,919,979],[18,8,69,586,71,716,135,457,922,985,1045,1105],[17,71,524,3,645,714,135,271,922,985,1043],[18,197,203,531,73,599,141,719,668,833,800,995],[17,69,522,3,647,716,197,271,922,985,1043],[18,135,141,531,73,599,203,719,668,833,800,995],[18,138,390,141,647,715,9,835,911,984,1043,1105],[17,69,522,135,457,724,71,393,922,985,1043],[16,461,518,459,644,395,770,855,915,969],[18,3,517,586,135,457,790,71,393,988,1051,1109],[17,71,524,135,654,3,773,842,919,979,1033],[18,3,519,588,197,457,790,69,329,988,1051,1109],[17,69,522,197,654,3,775,844,919,979,1033],[18,141,81,203,533,73,649,602,783,961,736,931],[17,461,518,459,644,395,3,856,919,979,1033],[16,390,78,135,324,713,783,852,915,977],[18,200,13,581,655,335,69,856,903,969,1046,1105],[17,390,78,5,650,135,271,856,919,979,1041],[17,69,526,393,655,710,329,5,922,985,1043],[17,324,78,7,652,197,271,856,919,979,1041],[17,71,526,329,655,708,393,7,922,985,1043],[18,78,5,586,7,716,135,271,922,985,1045,1105],[18,69,519,590,193,393,790,129,329,988,1051,1109],[13,393,518,329,644,723,783],[15,390,324,271,69,711,788,851,913],[15,390,335,71,654,709,786,849,905],[16,390,5,586,271,69,775,854,917,977],[16,390,5,586,69,711,782,853,913,969],[16,324,7,588,271,71,773,854,917,977],[16,324,7,588,71,709,782,853,913,969],[17,129,522,193,652,271,69,839,920,983,1043],[17,129,522,193,652,69,775,846,919,979,1033],[15,390,329,71,648,709,786,849,911],[12,327,389,592,649,719],[16,390,135,271,658,335,69,856,919,977],[17,5,520,399,649,710,335,69,922,985,1043],[18,10,390,459,69,724,135,271,922,985,1043,1105],[18,399,521,582,267,5,790,459,69,988,1051,1109],[17,7,524,197,271,724,69,335,922,985,1043],[18,136,206,77,645,713,11,839,911,984,1043,1105],[18,197,203,531,15,599,141,713,668,835,800,995],[18,15,145,203,533,137,649,602,781,963,736,931],[15,390,69,586,135,712,789,849,911],[16,390,69,586,5,711,776,853,913,975],[16,390,135,584,3,709,778,853,913,975],[14,271,525,582,69,523,790,853],[14,399,518,335,69,724,787,841],[16,10,271,589,646,69,587,856,919,977],[16,10,399,582,459,69,790,853,913,969],[16,12,271,589,646,69,587,856,919,977],[16,12,461,582,69,335,790,853,913,969],[17,7,524,69,641,714,271,647,922,985,1043],[17,399,518,395,640,459,69,856,919,979,1033],[14,393,518,329,69,724,787,847],[13,327,387,581,656,713,783],[16,10,393,582,267,69,790,853,913,975],[14,327,13,579,645,720,777,847]]
def bankD13C12 : Array (List Nat) := #[[12,135,262,589,655,720],[13,71,520,135,399,724,787],[14,3,519,584,135,399,790,853],[14,262,74,135,399,724,787,849],[15,74,7,584,135,399,790,853,913],[15,262,139,583,13,707,783,852,913],[15,322,195,584,399,135,790,853,913],[16,74,3,583,648,135,399,856,919,977],[16,3,522,71,648,135,399,856,919,979],[16,200,139,583,649,13,771,847,918,977],[14,76,135,262,655,717,786,849],[15,76,7,584,461,135,790,853,913],[16,262,76,10,135,461,790,853,915,977],[17,76,320,193,648,461,135,856,919,979,1041],[12,135,262,591,656,717],[14,269,71,592,461,135,790,853],[16,8,393,71,658,135,461,856,919,977],[16,10,135,461,658,71,269,856,919,977],[17,329,512,269,71,724,461,135,922,985,1043],[13,71,520,135,654,723,781],[14,135,526,3,647,712,787,845],[15,262,333,578,135,461,790,853,913],[16,7,520,333,642,461,135,856,919,979],[17,262,10,395,642,135,461,856,919,979,1041],[18,76,65,586,7,712,461,135,922,985,1045,1105],[14,262,79,139,647,722,785,845],[15,322,7,584,135,718,789,849,909],[15,262,139,583,3,719,788,849,909],[16,322,195,269,658,461,135,856,919,977],[17,7,520,333,649,706,461,135,922,985,1043],[17,3,522,71,269,724,135,461,922,985,1043],[18,200,76,139,647,713,15,835,909,984,1043,1105],[15,322,135,590,195,712,789,849,909],[16,322,135,590,7,707,776,853,913,973],[16,3,522,135,654,71,776,855,915,973],[16,142,271,582,3,329,790,853,913,973],[14,78,135,262,653,719,786,849],[15,78,7,584,399,135,790,853,913],[16,262,78,10,135,399,790,853,915,977],[17,78,320,193,648,399,135,856,919,979,1041],[16,12,262,461,78,709,775,852,915,977],[16,78,399,135,658,7,269,856,919,977],[17,78,262,333,640,399,135,856,919,979,1041],[18,78,320,399,135,724,193,269,922,985,1043,1105],[12,135,262,589,656,719],[14,271,71,592,399,135,790,853],[16,8,457,71,658,135,399,856,919,977],[16,10,135,399,658,71,271,856,919,977],[17,329,512,271,71,724,399,135,922,985,1043],[16,12,461,135,658,71,271,856,919,977],[17,461,516,393,7,724,457,71,922,985,1043],[17,333,512,399,135,724,271,71,922,985,1043],[18,333,521,576,271,71,790,399,135,988,1051,1109],[13,71,520,135,652,723,783],[14,135,524,3,647,712,787,847],[15,262,335,578,135,399,790,853,913],[16,7,520,335,642,399,135,856,919,979],[17,262,10,459,642,135,399,856,919,979,1041],[18,78,65,586,7,712,399,135,922,985,1045,1105],[17,12,262,335,642,461,135,856,919,979,1041],[17,335,514,461,135,724,269,7,922,985,1043],[18,262,335,578,333,704,461,135,922,985,1045,1105],[18,7,15,531,77,599,203,713,668,837,800,995],[14,262,77,139,647,722,785,847],[15,322,7,584,135,716,789,849,911],[15,262,139,583,3,717,788,849,911],[16,322,195,271,658,399,135,856,919,977],[17,7,520,335,649,706,399,135,922,985,1043],[17,3,522,71,271,724,135,399,922,985,1043],[18,200,78,139,647,713,13,835,911,984,1043,1105],[18,12,322,461,135,724,195,271,922,985,1043,1105],[18,335,521,578,269,7,790,461,135,988,1051,1109],[18,71,77,531,15,599,203,713,668,837,800,995],[18,15,209,77,533,201,649,602,779,965,736,931],[15,322,135,588,195,712,789,849,911],[16,322,135,588,7,707,776,853,913,975],[16,3,522,135,652,71,776,855,915,975],[16,140,269,582,3,329,790,853,913,975],[13,262,399,69,647,722,785],[14,7,520,399,69,711,788,851],[15,262,320,399,69,711,788,851,913],[16,320,193,584,399,69,775,854,917,977],[13,262,69,583,654,721,781],[14,7,520,69,647,718,787,845],[15,262,15,69,651,711,786,849,909],[16,320,193,584,69,711,782,853,913,973],[13,262,69,583,652,721,783],[14,7,520,69,647,716,787,847],[15,262,13,69,651,711,786,849,911],[16,320,193,584,69,711,780,853,913,975],[10,262,525,591]]
def bankD13C13 : Array (List Nat) := #[[11,135,269,591,656],[13,72,135,399,649,722,785],[11,135,399,592,649],[13,74,135,269,655,722,785],[15,8,74,135,399,713,788,851,913],[14,139,519,257,653,707,783,850],[14,329,514,135,399,713,788,851],[13,74,135,399,658,721,777],[16,10,267,578,135,399,777,854,917,977],[14,139,519,13,643,719,786,841],[13,76,135,271,653,722,785],[15,8,76,135,461,713,788,851,913],[15,76,10,135,271,717,788,851,913],[16,76,329,576,135,457,781,854,917,977],[11,135,271,592,653],[13,269,527,514,645,711,786],[13,461,76,581,647,720,777],[15,10,135,579,590,713,781,852,913],[15,320,461,76,645,711,786,849,905],[13,457,72,581,647,720,781],[11,135,526,585,653],[14,333,514,135,271,717,788,851],[16,8,333,578,135,461,777,854,917,977],[16,10,395,578,135,271,781,854,917,977],[17,395,514,267,640,135,461,841,920,983,1043],[13,74,135,271,658,721,781],[15,322,457,8,645,711,786,849,909],[14,139,519,9,643,719,786,845],[14,269,523,578,135,527,790,853],[14,333,514,461,135,724,787,841],[16,10,269,587,642,135,591,856,919,977],[16,10,395,578,135,461,790,853,913,969],[14,329,514,457,135,724,787,845],[13,451,325,583,656,713,781],[16,10,267,578,135,457,790,853,913,973],[14,325,519,15,643,722,777,845],[13,78,135,269,655,722,785],[15,8,78,135,399,713,788,851,913],[15,78,10,135,269,719,788,851,913],[16,78,329,576,135,393,783,854,917,977],[15,12,78,135,271,717,788,851,913],[14,135,515,590,269,513,790,853],[16,78,333,576,135,269,783,854,917,977],[16,78,269,587,640,135,591,856,919,977],[11,135,269,592,655],[13,271,525,514,645,711,786],[13,399,78,581,647,720,777],[15,10,135,579,588,713,783,852,913],[15,320,399,78,645,711,786,849,905],[14,135,513,588,271,515,790,853],[15,461,77,15,658,709,775,848,905],[16,320,135,577,652,271,579,856,919,977],[16,78,333,576,399,135,790,853,913,969],[13,393,72,581,647,720,783],[11,135,524,585,655],[14,335,514,135,269,719,788,851],[16,8,335,578,135,399,777,854,917,977],[16,10,459,578,135,269,783,854,917,977],[17,459,514,267,640,135,399,841,920,983,1043],[16,12,335,578,135,271,781,854,917,977],[16,322,135,579,654,269,577,856,919,977],[17,459,514,395,640,135,271,845,920,983,1043],[17,65,522,135,643,718,269,641,922,985,1043],[13,74,135,269,658,721,783],[15,322,393,8,645,711,786,849,911],[14,139,519,9,643,717,786,847],[14,271,523,578,135,525,790,853],[14,335,514,399,135,724,787,841],[16,10,271,587,642,135,589,856,919,977],[16,10,459,578,135,399,790,853,913,969],[16,12,271,587,642,135,589,856,919,977],[16,12,335,578,461,135,790,853,913,969],[17,3,522,135,641,716,271,643,922,985,1043],[17,335,514,333,640,461,135,856,919,979,1033],[14,329,514,393,135,724,787,847],[13,387,325,583,656,713,783],[16,10,267,578,135,393,790,853,913,975],[14,325,519,13,643,722,777,847],[13,399,521,514,645,711,786],[14,135,513,584,399,515,790,853],[15,10,135,579,584,717,783,852,913],[16,320,135,577,648,399,579,856,919,977],[13,271,78,581,647,720,781],[15,457,73,15,658,709,775,848,909],[15,320,271,78,645,711,786,849,909],[16,78,329,576,271,135,790,853,913,973],[13,269,76,581,647,720,783],[15,393,73,13,658,709,775,848,911],[15,320,269,76,645,711,786,849,911],[16,76,329,576,269,135,790,853,913,975],[11,135,520,589,655],[12,269,527,69,647,722],[12,399,69,583,656,713],[14,10,69,583,269,719,788,849],[14,320,399,69,647,722,785,841],[12,271,69,583,656,717],[12,69,519,590,649,717],[14,320,271,69,647,722,785,845],[14,449,75,581,647,720,777,845],[12,269,69,583,656,719],[12,69,519,588,649,719],[14,320,269,69,647,722,785,847],[14,385,75,581,647,720,777,847],[12,69,519,584,653,719],[9,269,527]]
def bankD14C0 : Array (List Nat) := #[[10,333,527,582]]
def bankD14C1 : Array (List Nat) := #[[12,263,333,591,645,720],[13,263,333,579,655,709,784],[14,201,11,579,653,709,783,848]]
def bankD14C2 : Array (List Nat) := #[[12,135,399,582,651,720],[14,138,263,399,643,715,786,849],[15,324,263,385,655,707,779,850,913],[13,399,523,69,650,711,786],[15,8,399,587,69,714,775,852,913],[10,399,518,587]]
def bankD14C3 : Array (List Nat) := #[[13,267,516,399,651,710,787],[15,72,329,580,399,715,774,853,913],[16,138,201,13,643,719,773,843,914,977],[15,74,267,580,399,715,774,853,913],[16,69,522,263,385,719,773,843,916,979],[12,263,399,581,656,715],[14,399,523,582,267,69,790,853],[16,8,399,587,646,329,69,856,919,977],[13,263,387,591,645,720,779],[14,263,13,579,655,709,784,843]]
def bankD14C4 : Array (List Nat) := #[[12,135,335,582,653,720],[14,140,263,335,643,717,786,849],[15,388,263,321,655,707,781,850,913],[14,454,71,586,135,716,789,849],[16,454,256,71,650,135,780,855,915,977],[15,454,135,588,3,711,778,853,913],[15,140,267,578,459,717,774,853,913],[17,454,3,584,135,716,71,842,921,981,1041],[16,137,519,587,459,7,790,835,909,980],[16,388,461,587,646,267,3,856,919,977],[13,335,525,69,652,711,786],[15,8,335,589,69,716,775,852,913],[15,454,7,586,69,711,780,853,913],[16,459,518,13,73,709,779,839,916,979],[10,335,518,589]]
def bankD14C5 : Array (List Nat) := #[[13,269,516,335,653,710,787],[15,72,393,580,335,717,774,853,913],[16,140,201,11,643,719,773,845,914,977],[15,74,269,580,461,715,774,853,913],[17,454,5,584,71,714,135,844,921,981,1041],[16,461,518,139,9,707,781,839,916,979],[16,393,516,329,642,461,779,838,919,979],[18,8,393,580,329,706,461,843,902,985,1045,1105],[18,10,393,580,267,706,461,843,902,985,1045,1105],[17,393,516,461,651,710,329,3,922,985,1043],[15,76,269,580,335,717,774,853,913],[16,69,524,263,321,719,773,845,916,979],[16,9,519,589,461,71,790,837,907,980],[18,76,329,576,269,708,459,845,902,985,1045,1105],[12,263,335,581,656,717],[14,335,525,582,269,69,790,853],[16,8,335,589,646,393,69,856,919,977],[16,320,459,589,646,269,69,856,919,977],[17,329,512,459,653,710,393,69,922,985,1043],[13,263,323,591,645,720,781],[14,263,11,579,655,709,784,845]]
def bankD14C6 : Array (List Nat) := #[[12,135,454,587,653,720],[14,454,72,135,333,724,787,849],[15,454,137,583,11,707,781,852,913],[14,74,135,454,653,715,786,849],[16,454,74,8,135,395,790,853,915,977],[12,135,454,589,656,715],[15,454,267,578,135,395,790,853,913],[17,454,8,329,642,135,395,856,919,979,1041],[14,454,77,137,647,722,785,843],[15,454,137,583,3,717,788,849,907],[14,76,135,454,651,717,786,849],[16,454,76,8,135,333,790,853,915,977],[16,10,454,395,76,709,775,852,915,977],[17,76,454,267,640,333,135,856,919,979,1041],[12,135,454,587,656,717],[15,454,269,578,135,333,790,853,913],[17,454,8,393,642,135,333,856,919,979,1041],[17,10,454,269,642,395,135,856,919,979,1041],[18,454,269,578,267,704,395,135,922,985,1045,1105],[14,454,75,137,647,722,785,845],[15,454,137,583,3,715,788,849,909],[13,454,333,69,647,722,785],[15,454,256,333,69,711,788,851,913],[13,454,69,583,652,721,779],[15,454,13,69,649,711,786,849,907],[13,454,69,583,650,721,781],[15,454,11,69,649,711,786,849,909],[10,454,523,589]]
def bankD14C7 : Array (List Nat) := #[[14,135,263,453,658,715,781,848],[15,454,69,584,135,333,790,853,913],[16,454,3,581,648,135,333,856,919,977],[16,454,74,135,260,717,779,852,915,977],[17,454,74,5,648,135,395,856,919,979,1041],[13,461,518,269,644,723,779],[16,454,135,395,658,267,69,856,919,977],[18,8,454,329,69,724,135,395,922,985,1043,1105],[15,454,69,584,135,716,789,849,907],[16,454,135,588,3,709,776,853,913,971],[16,454,76,135,260,715,781,852,915,977],[17,454,76,5,648,135,333,856,919,979,1041],[18,202,15,581,653,269,69,856,903,971,1046,1105],[17,69,524,459,653,710,267,5,922,985,1043],[13,459,518,267,644,723,781],[16,454,135,333,658,269,69,856,919,977],[18,8,454,393,69,724,135,333,922,985,1043,1105],[17,5,522,461,651,710,269,69,922,985,1043],[18,461,523,582,329,5,790,393,69,988,1051,1109],[15,454,69,584,135,714,789,849,909],[16,454,135,586,3,709,776,853,913,973],[15,454,260,333,69,711,788,851,913],[16,454,5,584,333,69,775,854,917,977],[15,454,269,71,652,709,786,849,907],[16,454,5,584,69,711,780,853,913,971],[15,454,267,71,650,709,786,849,909],[16,454,5,584,69,711,778,853,913,973],[12,263,453,592,651,717],[14,333,527,582,69,521,790,853],[16,8,333,591,646,69,585,856,919,977],[14,461,518,269,69,724,787,843],[16,8,461,582,393,69,790,853,913,971],[14,459,518,267,69,724,787,845],[16,8,459,582,329,69,790,853,913,973],[13,263,451,581,656,715,781],[14,263,15,579,645,720,779,845]]
def bankD14C8 : Array (List Nat) := #[[12,135,333,582,655,720],[14,142,263,333,643,719,786,849],[15,452,263,321,653,707,783,850,913],[14,390,71,586,135,718,789,849],[16,390,256,71,650,135,782,855,915,977],[15,390,135,590,3,711,778,853,913],[15,142,267,578,395,719,774,853,913],[17,390,3,584,135,718,71,842,921,981,1041],[16,137,519,587,395,7,790,835,911,980],[16,452,399,587,646,267,3,856,919,977],[14,326,71,588,135,718,789,849],[16,326,256,71,652,135,782,855,915,977],[15,7,522,71,652,135,782,855,915],[17,256,71,588,135,718,193,842,921,981,1041],[15,326,135,590,3,711,780,853,913],[15,142,269,578,333,719,774,853,913],[17,326,3,584,135,718,71,844,921,981,1041],[17,258,7,586,135,718,195,844,921,981,1041],[18,142,393,578,329,704,395,847,902,985,1045,1105],[16,137,519,589,333,7,790,835,911,980],[16,452,335,589,646,269,3,856,919,977],[13,135,526,71,333,724,787],[15,8,135,590,71,333,790,853,913],[15,10,135,590,395,71,790,853,913],[16,135,526,267,640,395,71,856,919,979],[15,12,135,590,333,71,790,853,913],[16,135,526,269,640,333,71,856,919,979],[14,135,526,333,3,711,788,851],[15,258,135,590,195,333,790,853,913],[16,3,520,135,654,71,333,856,919,979],[17,258,10,135,654,195,395,856,919,979,1041],[17,135,526,195,395,724,3,267,922,985,1043],[17,258,12,135,654,195,333,856,919,979,1041],[17,135,526,195,333,724,3,269,922,985,1043],[16,258,135,590,333,7,771,854,917,977],[16,142,333,591,646,3,585,856,919,977],[13,333,527,69,654,711,786],[15,8,333,591,69,718,775,852,913],[15,390,7,586,69,711,782,853,913],[16,395,518,15,73,709,779,839,916,979],[15,326,7,588,69,711,782,853,913],[16,333,518,15,73,709,781,839,916,979],[14,69,519,590,7,333,790,853],[16,256,69,583,654,193,333,856,919,977],[10,333,518,591]]
def bankD14C9 : Array (List Nat) := #[[13,271,516,333,655,710,787],[15,72,457,580,333,719,774,853,913],[16,142,201,11,643,717,773,847,914,977],[15,74,271,580,399,715,774,853,913],[17,390,5,584,71,714,135,846,921,981,1041],[16,399,518,139,9,707,783,839,916,979],[16,457,516,329,642,399,779,838,919,979],[18,8,457,580,329,706,399,843,902,985,1045,1105],[18,10,457,580,267,706,399,843,902,985,1045,1105],[17,457,516,399,651,710,329,3,922,985,1043],[15,76,271,580,335,717,774,853,913],[17,326,5,584,71,716,135,846,921,981,1041],[17,260,7,586,71,716,197,846,921,981,1041],[18,76,457,580,329,704,459,845,902,985,1045,1105],[16,335,518,141,9,707,783,839,916,979],[16,457,516,393,642,335,781,838,919,979],[18,8,457,580,393,706,335,845,902,985,1045,1105],[18,10,457,580,393,706,461,843,902,985,1045,1105],[18,193,201,79,21,597,598,845,522,901,800,995],[18,12,457,580,269,706,335,845,902,985,1045,1105],[17,457,516,335,653,710,393,3,922,985,1043],[15,260,197,590,333,71,790,853,913],[16,5,520,135,654,71,333,856,919,979],[17,10,260,197,654,395,71,856,919,979,1041],[18,10,5,584,135,718,395,71,922,985,1045,1105],[17,12,260,197,654,333,71,856,919,979,1041],[18,12,5,584,135,718,333,71,922,985,1045,1105],[16,260,197,590,333,3,775,854,917,977],[16,131,520,135,654,71,333,856,919,979],[17,135,526,5,643,712,71,333,922,985,1043],[18,10,131,584,135,718,71,395,922,985,1045,1105],[18,195,201,531,139,599,79,717,668,833,800,995],[18,12,131,584,135,718,71,333,922,985,1045,1105],[18,195,201,531,141,599,79,715,668,833,800,995],[17,69,520,197,654,333,3,839,920,983,1043],[17,457,516,333,655,710,3,649,922,985,1043],[15,78,271,580,333,719,774,853,913],[16,69,526,263,321,717,773,847,916,979],[16,9,519,591,399,71,790,837,907,980],[18,78,329,576,271,708,395,847,902,985,1045,1105],[16,9,519,591,335,71,790,837,909,980],[18,78,393,576,271,708,333,847,902,985,1045,1105],[16,136,69,583,654,7,333,856,919,977],[17,129,520,69,647,718,193,333,922,985,1043],[12,263,333,581,656,719],[14,333,527,582,271,69,790,853],[16,8,333,591,646,457,69,856,919,977],[16,320,395,591,646,271,69,856,919,977],[17,329,512,395,655,710,457,69,922,985,1043],[16,384,333,591,646,271,69,856,919,977],[17,393,512,333,655,710,457,69,922,985,1043],[16,206,9,583,655,75,773,845,918,977],[18,8,454,15,647,713,75,837,909,984,1043,1105],[13,263,323,589,645,720,783],[14,263,11,579,653,709,784,847]]
def bankD14C10 : Array (List Nat) := #[[12,135,390,587,655,720],[14,390,72,135,335,724,787,849],[15,390,137,583,11,707,783,852,913],[14,74,135,390,655,715,786,849],[16,390,74,8,135,459,790,853,915,977],[12,135,390,591,656,715],[15,390,267,578,135,459,790,853,913],[17,390,8,329,642,135,459,856,919,979,1041],[14,390,79,137,647,722,785,843],[15,390,137,583,3,719,788,849,907],[13,71,524,135,335,724,787],[15,8,71,588,135,335,790,853,913],[15,10,71,588,459,135,790,853,913],[16,71,524,267,640,459,135,856,919,979],[14,3,519,588,135,335,790,853],[15,258,195,588,335,135,790,853,913],[16,3,520,71,652,135,335,856,919,979],[17,10,258,195,652,459,135,856,919,979,1041],[18,10,3,584,71,716,459,135,922,985,1045,1105],[16,72,3,583,652,135,335,856,919,977],[16,204,137,583,653,11,771,847,918,977],[14,395,71,592,459,135,790,853],[16,8,135,459,658,71,395,856,919,977],[13,71,524,135,654,723,779],[15,256,71,588,135,718,789,849,907],[16,12,333,71,658,135,459,856,919,977],[17,269,512,395,71,724,459,135,922,985,1043],[14,135,526,3,647,716,787,843],[16,258,195,395,658,459,135,856,919,977],[17,3,520,71,395,724,135,459,922,985,1043],[15,258,135,590,195,716,789,849,907],[16,3,520,135,654,71,780,855,915,971],[17,7,524,267,653,706,459,135,922,985,1043],[18,204,74,137,647,717,15,835,907,984,1043,1105],[16,258,135,590,7,707,780,853,913,971],[16,142,399,582,3,269,790,853,913,971],[14,78,135,390,651,719,786,849],[16,390,78,8,135,335,790,853,915,977],[16,10,390,459,78,709,775,852,915,977],[17,78,390,267,640,335,135,856,919,979,1041],[15,78,7,588,335,135,790,853,913],[17,78,256,193,652,335,135,856,919,979,1041],[16,78,335,135,658,7,395,856,919,977],[18,78,256,335,135,724,193,395,922,985,1043,1105],[12,135,390,587,656,719],[15,390,271,578,135,335,790,853,913],[17,390,8,457,642,135,335,856,919,979,1041],[17,10,390,271,642,459,135,856,919,979,1041],[18,390,271,578,267,704,459,135,922,985,1045,1105],[16,7,524,271,642,335,135,856,919,979],[18,78,65,584,7,716,335,135,922,985,1045,1105],[17,271,514,459,135,724,395,7,922,985,1043],[18,7,15,531,75,599,201,717,668,837,800,995],[14,390,75,137,647,722,785,847],[15,390,137,583,3,715,788,849,911],[13,390,335,69,647,722,785],[15,390,256,335,69,711,788,851,913],[13,390,69,583,654,721,779],[15,390,15,69,649,711,786,849,907],[14,7,524,335,69,711,788,851],[16,256,193,588,335,69,775,854,917,977],[14,7,524,69,647,718,787,843],[16,256,193,588,69,711,782,853,913,971],[13,390,69,583,650,721,783],[15,390,11,69,649,711,786,849,911],[10,390,523,591]]
def bankD14C11 : Array (List Nat) := #[[14,135,263,389,658,715,783,848],[15,390,69,584,135,335,790,853,913],[16,390,3,581,648,135,335,856,919,977],[16,390,74,135,260,719,779,852,915,977],[17,390,74,5,648,135,459,856,919,979,1041],[13,399,518,271,644,723,779],[16,390,135,459,658,267,69,856,919,977],[18,8,390,329,69,724,135,459,922,985,1043,1105],[15,390,69,584,135,718,789,849,907],[16,390,135,590,3,709,776,853,913,971],[15,260,71,588,197,335,790,853,913],[16,5,520,71,652,135,335,856,919,979],[17,260,10,71,652,197,459,856,919,979,1041],[17,71,524,197,459,724,5,267,922,985,1043],[16,260,3,583,652,197,335,856,919,977],[16,69,520,71,652,135,335,856,919,979],[17,71,524,3,645,712,135,335,922,985,1043],[18,10,69,584,71,716,135,459,922,985,1045,1105],[18,197,201,531,75,599,141,719,668,833,800,995],[17,69,520,3,647,716,197,335,922,985,1043],[18,136,390,141,647,713,11,835,911,984,1043,1105],[16,260,197,459,658,395,71,856,919,977],[17,5,520,135,459,724,71,395,922,985,1043],[15,260,71,588,197,718,789,849,907],[16,5,520,71,652,135,782,855,915,971],[18,12,260,333,71,724,197,459,922,985,1043,1105],[18,135,141,531,11,599,201,719,668,835,800,995],[16,260,197,590,3,711,780,853,913,971],[17,69,520,135,459,724,71,395,922,985,1043],[18,3,517,584,135,459,790,71,395,988,1051,1109],[16,461,518,457,644,393,770,855,915,971],[17,71,524,135,654,3,773,840,919,979,1035],[18,3,519,588,197,459,790,69,267,988,1051,1109],[18,141,81,201,533,75,651,602,783,961,736,931],[17,69,520,197,654,3,775,844,919,979,1035],[17,461,518,457,644,393,3,856,919,979,1035],[16,390,78,135,260,715,783,852,915,977],[17,390,78,5,648,135,335,856,919,979,1041],[18,202,13,581,655,271,69,856,903,971,1046,1105],[17,69,526,395,655,710,267,5,922,985,1043],[17,260,78,7,652,197,335,856,919,979,1041],[18,78,5,584,7,716,135,335,922,985,1045,1105],[17,71,526,267,655,708,395,7,922,985,1043],[18,69,519,590,193,395,790,129,267,988,1051,1109],[13,395,518,267,644,723,783],[16,390,135,335,658,271,69,856,919,977],[18,8,390,457,69,724,135,335,922,985,1043,1105],[17,5,522,399,651,710,271,69,922,985,1043],[18,399,523,582,329,5,790,457,69,988,1051,1109],[17,7,524,197,335,724,69,271,922,985,1043],[18,197,201,531,15,599,141,715,668,835,800,995],[18,138,206,77,645,715,9,839,911,984,1043,1105],[18,15,145,201,533,139,651,602,781,963,736,931],[15,390,69,584,135,714,789,849,911],[16,390,135,586,3,709,776,853,913,975],[15,390,260,335,69,711,788,851,913],[16,390,5,584,335,69,775,854,917,977],[15,390,271,71,654,709,786,849,907],[16,390,5,584,69,711,782,853,913,971],[16,260,7,588,335,71,773,854,917,977],[17,129,520,193,652,335,69,839,920,983,1043],[16,260,7,588,71,709,782,853,913,971],[17,129,520,193,652,69,775,846,919,979,1035],[15,390,267,71,650,709,786,849,911],[16,390,5,584,69,711,778,853,913,975],[12,263,389,592,651,719],[14,335,525,582,69,521,790,853],[16,8,335,589,646,69,585,856,919,977],[14,399,518,271,69,724,787,843],[16,8,399,582,457,69,790,853,913,971],[16,12,335,589,646,69,585,856,919,977],[17,7,524,69,641,712,335,647,922,985,1043],[16,12,461,582,69,271,790,853,913,971],[17,399,518,393,640,457,69,856,919,979,1035],[14,395,518,267,69,724,787,847],[16,8,395,582,329,69,790,853,913,975],[13,263,387,581,656,715,783],[14,263,13,579,645,720,779,847]]
def bankD14C12 : Array (List Nat) := #[[12,135,326,589,655,720],[14,326,72,135,399,724,787,849],[15,326,137,583,13,707,783,852,913],[13,71,522,135,399,724,787],[15,8,71,586,135,399,790,853,913],[14,3,519,586,135,399,790,853],[15,258,195,586,399,135,790,853,913],[16,3,520,71,650,135,399,856,919,979],[16,72,3,583,650,135,399,856,919,977],[16,202,137,583,651,13,771,847,918,977],[14,76,135,326,655,717,786,849],[16,326,76,8,135,461,790,853,915,977],[15,76,7,586,461,135,790,853,913],[17,76,256,193,650,461,135,856,919,979,1041],[12,135,326,591,656,717],[15,326,269,578,135,461,790,853,913],[17,326,8,393,642,135,461,856,919,979,1041],[16,7,522,269,642,461,135,856,919,979],[18,76,65,584,7,714,461,135,922,985,1045,1105],[14,326,79,137,647,722,785,845],[15,326,137,583,3,719,788,849,909],[14,333,71,592,461,135,790,853],[16,8,135,461,658,71,333,856,919,977],[16,10,395,71,658,135,461,856,919,977],[17,267,512,333,71,724,461,135,922,985,1043],[13,71,522,135,654,723,781],[15,256,71,586,135,718,789,849,909],[14,135,526,3,647,714,787,845],[16,258,195,333,658,461,135,856,919,977],[17,3,520,71,333,724,135,461,922,985,1043],[17,7,522,269,651,706,461,135,922,985,1043],[18,202,76,137,647,715,15,835,909,984,1043,1105],[15,258,135,590,195,714,789,849,909],[16,3,520,135,654,71,778,855,915,973],[16,258,135,590,7,707,778,853,913,973],[16,142,335,582,3,267,790,853,913,973],[14,78,135,326,653,719,786,849],[16,326,78,8,135,399,790,853,915,977],[15,78,7,586,399,135,790,853,913],[17,78,256,193,650,399,135,856,919,979,1041],[16,12,326,461,78,709,775,852,915,977],[17,78,326,269,640,399,135,856,919,979,1041],[16,78,399,135,658,7,333,856,919,977],[18,78,256,399,135,724,193,333,922,985,1043,1105],[12,135,326,589,656,719],[15,326,271,578,135,399,790,853,913],[17,326,8,457,642,135,399,856,919,979,1041],[16,7,522,271,642,399,135,856,919,979],[18,78,65,584,7,714,399,135,922,985,1045,1105],[17,12,326,271,642,461,135,856,919,979,1041],[18,326,271,578,269,704,461,135,922,985,1045,1105],[17,271,514,461,135,724,333,7,922,985,1043],[18,7,15,531,77,599,201,715,668,837,800,995],[14,326,77,137,647,722,785,847],[15,326,137,583,3,717,788,849,911],[14,335,71,592,399,135,790,853],[16,8,135,399,658,71,335,856,919,977],[16,10,459,71,658,135,399,856,919,977],[17,267,512,335,71,724,399,135,922,985,1043],[16,12,461,135,658,71,335,856,919,977],[17,269,512,399,135,724,335,71,922,985,1043],[17,461,516,395,7,724,459,71,922,985,1043],[18,269,523,576,335,71,790,399,135,988,1051,1109],[13,71,522,135,652,723,783],[15,256,71,586,135,716,789,849,911],[14,135,524,3,647,714,787,847],[16,258,195,335,658,399,135,856,919,977],[17,3,520,71,335,724,135,399,922,985,1043],[17,7,522,271,651,706,399,135,922,985,1043],[18,202,78,137,647,715,13,835,911,984,1043,1105],[18,12,258,461,135,724,195,335,922,985,1043,1105],[18,71,77,531,15,599,201,715,668,837,800,995],[18,271,523,578,333,7,790,461,135,988,1051,1109],[18,15,209,77,533,203,651,602,777,965,736,931],[15,258,135,588,195,714,789,849,911],[16,3,520,135,652,71,778,855,915,975],[16,258,135,588,7,707,778,853,913,975],[16,140,333,582,3,267,790,853,913,975],[13,326,399,69,647,722,785],[15,326,256,399,69,711,788,851,913],[14,7,522,399,69,711,788,851],[16,256,193,586,399,69,775,854,917,977],[13,326,69,583,654,721,781],[15,326,15,69,649,711,786,849,909],[14,7,522,69,647,718,787,845],[16,256,193,586,69,711,782,853,913,973],[13,326,69,583,652,721,783],[15,326,13,69,649,711,786,849,911],[14,7,522,69,647,716,787,847],[16,256,193,586,69,711,780,853,913,975],[10,326,525,591]]
def bankD14C13 : Array (List Nat) := #[[14,135,263,325,658,717,783,848],[15,326,69,584,135,399,790,853,913],[16,326,3,581,648,135,399,856,919,977],[15,260,71,586,197,399,790,853,913],[16,5,520,71,650,135,399,856,919,979],[16,260,3,583,650,197,399,856,919,977],[16,69,520,71,650,135,399,856,919,979],[17,71,522,3,645,712,135,399,922,985,1043],[17,69,520,3,647,714,197,399,922,985,1043],[18,136,326,139,647,713,13,835,911,984,1043,1105],[16,326,76,135,260,719,781,852,915,977],[17,326,76,5,648,135,461,856,919,979,1041],[17,260,76,7,650,197,461,856,919,979,1041],[18,76,5,584,7,714,135,461,922,985,1045,1105],[13,335,518,271,644,723,781],[16,326,135,461,658,269,69,856,919,977],[18,8,326,393,69,724,135,461,922,985,1043,1105],[17,7,522,197,461,724,69,269,922,985,1043],[18,197,201,531,13,599,139,719,668,835,800,995],[15,326,69,584,135,718,789,849,909],[16,326,135,590,3,709,776,853,913,973],[16,260,197,461,658,333,71,856,919,977],[17,5,520,135,461,724,71,333,922,985,1043],[18,10,260,395,71,724,197,461,922,985,1043,1105],[18,135,139,531,13,599,201,719,668,835,800,995],[15,260,71,586,197,718,789,849,909],[16,5,520,71,650,135,782,855,915,973],[16,260,197,590,3,711,778,853,913,973],[17,69,520,135,461,724,71,333,922,985,1043],[18,3,517,584,135,461,790,71,333,988,1051,1109],[18,3,519,586,197,461,790,69,269,988,1051,1109],[18,139,81,201,533,77,653,602,783,961,736,931],[16,459,518,457,644,329,770,855,915,973],[17,71,522,135,654,3,773,840,919,979,1037],[17,69,520,197,654,3,775,842,919,979,1037],[17,459,518,457,644,329,3,856,919,979,1037],[16,326,78,135,260,717,783,852,915,977],[17,326,78,5,648,135,399,856,919,979,1041],[17,260,78,7,650,197,399,856,919,979,1041],[18,78,5,584,7,714,135,399,922,985,1045,1105],[18,204,11,581,655,271,69,856,903,973,1046,1105],[17,69,526,333,655,710,269,5,922,985,1043],[17,71,526,269,655,708,333,7,922,985,1043],[18,69,519,590,193,333,790,129,269,988,1051,1109],[13,333,518,269,644,723,783],[16,326,135,399,658,271,69,856,919,977],[18,8,326,457,69,724,135,399,922,985,1043,1105],[17,7,522,197,399,724,69,271,922,985,1043],[18,197,201,531,15,599,139,717,668,835,800,995],[17,5,524,335,653,710,271,69,922,985,1043],[18,335,525,582,393,5,790,457,69,988,1051,1109],[18,140,206,75,645,717,9,839,911,984,1043,1105],[18,15,145,201,533,141,653,602,779,963,736,931],[15,326,69,584,135,716,789,849,911],[16,326,135,588,3,709,776,853,913,975],[16,260,197,399,658,335,71,856,919,977],[17,5,520,135,399,724,71,335,922,985,1043],[18,10,260,459,71,724,197,399,922,985,1043,1105],[18,135,139,531,15,599,201,717,668,835,800,995],[17,7,524,271,653,708,335,71,922,985,1043],[18,204,142,73,647,717,11,837,911,984,1043,1105],[18,271,525,580,395,7,790,459,71,988,1051,1109],[18,15,209,139,533,205,653,602,777,963,736,931],[15,260,71,586,197,716,789,849,911],[16,5,520,71,650,135,780,855,915,975],[16,260,197,588,3,711,778,853,913,975],[17,69,520,135,399,724,71,335,922,985,1043],[18,3,517,584,135,399,790,71,335,988,1051,1109],[18,3,519,586,197,399,790,69,271,988,1051,1109],[18,139,81,201,533,79,655,602,781,961,736,931],[18,5,519,588,195,335,790,131,271,988,1051,1109],[18,77,145,201,533,143,655,602,779,961,736,931],[18,77,209,139,533,207,655,602,777,961,736,931],[18,15,77,530,645,531,715,794,795,905,1031,994],[16,395,518,393,644,329,770,855,915,975],[17,71,522,135,652,3,773,840,919,979,1039],[17,69,520,197,652,3,775,842,919,979,1039],[17,395,518,393,644,329,3,856,919,979,1039],[15,326,260,399,69,711,788,851,913],[16,326,5,584,399,69,775,854,917,977],[16,260,7,586,399,71,773,854,917,977],[17,129,520,193,650,399,69,839,920,983,1043],[15,326,271,71,654,709,786,849,909],[16,326,5,584,69,711,782,853,913,973],[16,260,7,586,71,709,782,853,913,973],[17,129,520,193,650,69,775,846,919,979,1037],[15,326,269,71,652,709,786,849,911],[16,326,5,584,69,711,780,853,913,975],[16,260,7,586,71,709,780,853,913,975],[17,129,520,193,650,69,775,844,919,979,1039],[12,263,325,592,653,719],[14,399,523,582,69,521,790,853],[16,8,399,587,646,69,585,856,919,977],[16,10,399,587,646,69,585,856,919,977],[17,7,522,69,641,712,399,647,922,985,1043],[14,335,518,271,69,724,787,845],[16,8,335,582,457,69,790,853,913,973],[16,10,459,582,69,271,790,853,913,973],[17,335,518,329,640,457,69,856,919,979,1037],[14,333,518,269,69,724,787,847],[16,8,333,582,393,69,790,853,913,975],[16,10,395,582,69,269,790,853,913,975],[17,333,518,329,640,393,69,856,919,979,1039],[13,263,323,581,656,717,783],[14,263,11,579,645,720,781,847]]
def bankD14C14 : Array (List Nat) := #[[11,135,333,591,656],[13,72,135,333,655,722,785],[14,137,519,321,653,707,783,850],[13,74,135,399,651,722,785],[15,74,8,135,399,715,788,851,913],[11,135,399,592,651],[14,267,514,135,399,715,788,851],[16,8,329,578,135,399,779,854,917,977],[13,72,135,399,658,721,779],[14,137,519,13,643,719,786,843],[13,76,135,335,653,722,785],[15,76,8,135,335,717,788,851,913],[15,10,76,135,461,715,788,851,913],[16,76,267,576,135,459,781,854,917,977],[11,135,335,592,653],[14,269,514,135,335,717,788,851],[16,8,393,578,135,335,781,854,917,977],[16,10,269,578,135,461,779,854,917,977],[17,393,514,329,640,135,461,843,920,983,1043],[13,72,135,335,658,721,781],[14,137,519,11,643,719,786,845],[13,333,527,514,645,711,786],[15,8,135,579,590,715,781,852,913],[13,461,76,581,647,720,779],[15,256,461,76,645,711,786,849,907],[13,459,74,581,647,720,781],[15,256,459,74,645,711,786,849,909],[11,135,526,587,653],[14,333,521,578,135,527,790,853],[16,8,333,585,642,135,591,856,919,977],[14,269,514,461,135,724,787,843],[16,8,393,578,135,461,790,853,913,971],[14,267,514,459,135,724,787,845],[16,8,329,578,135,459,790,853,913,973],[13,451,261,583,656,715,781],[14,261,519,15,643,722,779,845],[13,78,135,333,655,722,785],[15,78,8,135,333,719,788,851,913],[15,10,78,135,399,715,788,851,913],[16,78,267,576,135,395,783,854,917,977],[15,12,78,135,335,717,788,851,913],[16,78,269,576,135,333,783,854,917,977],[14,135,515,590,333,513,790,853],[16,78,333,585,640,135,591,856,919,977],[11,135,333,592,655],[14,271,514,135,333,719,788,851],[16,8,457,578,135,333,783,854,917,977],[16,10,271,578,135,399,779,854,917,977],[17,457,514,329,640,135,399,843,920,983,1043],[16,12,271,578,135,335,781,854,917,977],[17,457,514,393,640,135,335,845,920,983,1043],[16,258,135,579,654,333,577,856,919,977],[17,65,520,135,643,718,333,641,922,985,1043],[13,72,135,333,658,721,783],[14,137,519,11,643,717,786,847],[13,335,525,514,645,711,786],[15,8,135,579,588,715,783,852,913],[13,399,78,581,647,720,779],[15,256,399,78,645,711,786,849,907],[14,135,513,588,335,515,790,853],[16,256,135,577,652,335,579,856,919,977],[15,461,77,15,658,709,775,848,907],[16,78,269,576,399,135,790,853,913,971],[13,395,74,581,647,720,783],[15,256,395,74,645,711,786,849,911],[11,135,524,587,655],[14,335,521,578,135,525,790,853],[16,8,335,585,642,135,589,856,919,977],[14,271,514,399,135,724,787,843],[16,8,457,578,135,399,790,853,913,971],[16,12,335,585,642,135,589,856,919,977],[17,3,520,135,641,716,335,643,922,985,1043],[16,12,271,578,461,135,790,853,913,971],[17,271,514,269,640,461,135,856,919,979,1035],[14,267,514,395,135,724,787,847],[16,8,329,578,135,395,790,853,913,975],[13,387,261,583,656,715,783],[14,261,519,13,643,722,779,847],[13,399,523,514,645,711,786],[15,8,135,579,586,717,783,852,913],[14,135,513,586,399,515,790,853],[16,256,135,577,650,399,579,856,919,977],[13,335,78,581,647,720,781],[15,256,335,78,645,711,786,849,909],[15,459,75,15,658,709,775,848,909],[16,78,267,576,335,135,790,853,913,973],[13,333,76,581,647,720,783],[15,256,333,76,645,711,786,849,911],[15,395,75,13,658,709,775,848,911],[16,76,267,576,333,135,790,853,913,975],[11,135,522,589,655],[14,399,521,578,135,523,790,853],[16,8,399,585,642,135,587,856,919,977],[16,10,399,585,642,135,587,856,919,977],[17,3,520,135,641,714,399,643,922,985,1043],[14,271,514,335,135,724,787,845],[16,8,457,578,135,335,790,853,913,973],[16,10,271,578,459,135,790,853,913,973],[17,271,514,267,640,459,135,856,919,979,1037],[14,269,514,333,135,724,787,847],[16,8,393,578,135,333,790,853,913,975],[16,10,269,578,395,135,790,853,913,975],[17,269,514,267,640,395,135,856,919,979,1039],[13,323,261,583,656,717,783],[14,261,519,11,643,722,781,847],[12,333,527,69,647,722],[14,8,69,583,333,719,788,849],[12,399,69,583,656,715],[14,256,399,69,647,722,785,843],[12,335,69,583,656,717],[14,256,335,69,647,722,785,845],[12,69,519,590,651,717],[14,449,73,581,647,720,779,845],[12,333,69,583,656,719],[14,256,333,69,647,722,785,847],[12,69,519,588,651,719],[14,385,73,581,647,720,779,847],[12,69,519,586,653,719],[14,321,73,581,647,720,781,847],[9,333,527]]
def bankD15C0 : Array (List Nat) := #[[3]]
def bankD15C1 : Array (List Nat) := #[[9,136,519],[10,69,520,583],[8,201]]
def bankD15C2 : Array (List Nat) := #[[9,138,519],[11,137,75,592,647],[12,137,3,587,656,711],[10,69,522,583],[12,11,69,585,656,711],[8,203]]
def bankD15C3 : Array (List Nat) := #[[10,267,516,583],[12,329,72,581,656,711],[10,138,519,585],[12,267,74,581,656,711],[13,5,520,69,650,723,775],[10,136,519,587],[11,267,69,592,647],[11,69,522,583,649],[11,69,520,583,651],[9,263,523]]
def bankD15C4 : Array (List Nat) := #[[9,140,519],[11,137,77,592,647],[12,137,3,589,656,711],[11,139,77,592,647],[13,8,325,387,658,721,775],[12,139,3,589,656,711],[12,77,261,587,656,711],[14,8,387,325,649,722,785,839],[14,10,387,261,651,722,785,839],[13,388,267,3,658,721,775],[10,69,524,583],[12,13,69,585,656,711],[12,13,69,587,656,711],[13,13,73,581,651,720,775],[8,205]]
def bankD15C5 : Array (List Nat) := #[[10,269,516,583],[12,393,72,581,656,711],[10,140,519,585],[12,139,259,589,656,711],[14,8,325,387,649,722,785,839],[13,139,9,579,653,720,775],[13,393,516,329,642,723,775],[12,139,77,592,647,713],[15,10,393,580,267,706,789,849,903],[13,139,3,589,656,711,777],[12,269,76,581,656,711],[13,5,520,69,652,723,775],[14,76,325,257,653,722,785,839],[15,76,329,576,269,708,789,849,903],[10,136,519,589],[11,269,69,592,647],[11,69,524,583,649],[13,320,269,69,658,721,775],[13,13,69,587,656,711,777],[11,69,520,583,653],[9,263,525]]
def bankD15C6 : Array (List Nat) := #[[10,333,516,583],[12,137,323,589,656,711],[13,137,11,579,653,720,775],[12,395,74,581,656,711],[14,74,261,385,651,722,785,839],[10,140,519,587],[13,395,516,267,642,723,775],[15,8,395,580,329,706,789,849,903],[12,137,77,592,647,715],[13,137,3,589,656,711,779],[12,333,76,581,656,711],[14,76,261,321,653,722,785,839],[13,5,522,69,652,723,775],[15,76,267,576,333,708,789,849,903],[10,138,519,589],[13,333,516,269,642,723,775],[15,8,333,580,393,706,789,849,903],[15,10,269,578,395,708,789,849,903],[16,3,520,5,650,69,780,855,915,967],[12,137,75,592,647,717],[13,137,3,587,656,711,781],[11,333,69,592,647],[13,256,333,69,658,721,775],[11,69,524,583,651],[13,13,69,585,656,711,779],[11,69,522,583,653],[13,11,69,585,656,711,781],[9,327,525]]
def bankD15C7 : Array (List Nat) := #[[11,267,525,580,647],[13,72,333,585,644,721,775],[11,333,516,585,647],[13,74,269,587,644,721,775],[15,8,69,393,644,715,786,849,903],[11,269,516,587,647],[13,69,388,585,651,720,775],[13,395,74,581,656,711,777],[13,393,72,581,656,711,779],[11,388,521,583,651],[13,76,267,589,644,721,775],[15,8,69,329,644,717,786,849,903],[15,10,69,267,644,717,786,849,903],[14,69,524,5,267,724,787,839],[11,267,516,589,647],[13,69,324,585,653,720,775],[13,333,76,581,656,711,777],[14,5,522,69,269,724,787,839],[14,5,522,69,652,723,775,841],[13,329,72,581,656,711,781],[11,324,521,583,653],[13,69,260,587,653,720,775],[14,5,520,69,333,724,787,839],[13,269,76,581,656,711,779],[14,5,520,69,652,723,775,843],[13,267,74,581,656,711,781],[14,5,520,69,650,723,775,845],[11,260,523,583,653],[12,69,267,589,656,711],[12,333,69,592,647,713],[12,269,69,592,647,715],[12,69,524,585,647,715],[12,267,69,592,647,717],[12,69,522,585,647,717],[12,69,520,587,647,717],[10,267,519,589]]
def bankD15C8 : Array (List Nat) := #[[9,142,519],[11,137,79,592,647],[12,137,3,591,656,711],[11,139,79,592,647],[13,8,325,451,658,721,775],[12,139,3,591,656,711],[12,79,261,587,656,711],[14,8,451,325,649,722,785,839],[14,10,451,261,651,722,785,839],[13,452,267,3,658,721,775],[11,141,79,592,647],[13,8,389,451,658,721,775],[13,10,389,451,658,721,775],[14,76,449,267,645,722,785,839],[12,141,3,591,656,711],[12,79,261,589,656,711],[14,8,451,389,649,722,785,839],[14,10,451,269,645,722,785,839],[15,142,393,578,329,704,789,849,903],[14,12,451,261,653,722,785,839],[13,452,269,3,658,721,775],[12,79,325,589,656,711],[14,8,451,333,645,722,785,839],[14,10,451,389,651,722,785,839],[15,142,395,578,267,704,789,849,903],[14,12,451,325,653,722,785,839],[15,142,333,578,269,704,789,849,903],[13,452,333,3,658,721,775],[13,79,267,581,653,720,775],[15,8,451,333,645,713,786,849,903],[15,10,451,269,645,715,786,849,903],[15,142,3,386,649,715,786,849,903],[15,12,451,267,645,717,786,849,903],[15,142,3,322,649,717,786,849,903],[15,142,3,258,651,717,786,849,903],[14,142,3,267,653,722,785,839],[10,69,526,583],[12,15,69,585,656,711],[12,15,69,587,656,711],[13,15,73,581,651,720,775],[12,15,69,589,656,711],[13,15,73,581,653,720,775],[13,15,75,581,653,720,775],[14,15,259,587,645,717,784,839],[8,207]]
def bankD15C9 : Array (List Nat) := #[[10,271,516,583],[12,457,72,581,656,711],[10,142,519,585],[12,139,259,591,656,711],[14,8,325,451,649,722,785,839],[13,139,9,579,655,720,775],[13,457,516,329,642,723,775],[12,139,79,592,647,713],[15,10,457,580,267,706,789,849,903],[13,139,3,591,656,711,777],[12,141,259,591,656,711],[14,8,389,451,649,722,785,839],[14,10,389,271,643,722,785,839],[15,76,457,580,329,704,789,849,903],[13,141,9,579,655,720,775],[13,457,516,393,642,723,775],[12,141,79,592,647,713],[15,10,457,580,393,706,789,849,903],[14,10,389,451,658,721,775,841],[15,12,457,580,269,706,789,849,903],[13,141,3,591,656,711,777],[13,325,525,271,643,722,775],[15,8,451,585,333,709,788,849,903],[15,10,389,587,271,707,788,849,903],[16,457,516,395,642,267,768,855,915,967],[15,12,325,589,271,707,788,849,903],[16,457,516,333,642,269,768,855,915,967],[14,325,525,257,655,707,786,839],[14,457,516,333,649,706,787,839],[13,451,333,581,656,713,775],[16,10,457,580,393,715,770,853,913,967],[15,10,451,389,651,722,785,839,905],[16,12,457,580,329,717,770,853,913,967],[15,12,451,325,653,722,785,839,905],[16,452,69,584,333,3,790,853,913,967],[14,452,333,3,658,721,775,841],[12,271,78,581,656,711],[13,5,520,69,654,723,775],[14,78,325,257,655,722,785,839],[15,78,329,576,271,708,789,849,903],[14,78,389,257,655,722,785,839],[15,78,393,576,271,708,789,849,903],[15,78,257,591,333,709,788,849,903],[16,78,271,580,333,713,768,853,913,967],[10,136,519,591],[11,271,69,592,647],[11,69,526,583,649],[13,320,271,69,658,721,775],[13,15,69,587,656,711,777],[13,384,271,69,658,721,775],[13,15,69,589,656,711,777],[14,257,527,323,653,709,786,839],[14,15,75,581,653,720,775,841],[11,69,520,583,655],[9,263,527]]
def bankD15C10 : Array (List Nat) := #[[10,335,516,583],[12,137,323,591,656,711],[13,137,11,579,655,720,775],[12,459,74,581,656,711],[14,74,261,449,651,722,785,839],[10,142,519,587],[13,459,516,267,642,723,775],[15,8,459,580,329,706,789,849,903],[12,137,79,592,647,715],[13,137,3,591,656,711,779],[12,141,323,591,656,711],[14,8,389,335,643,722,785,839],[14,10,389,451,651,722,785,839],[15,76,459,580,267,704,789,849,903],[13,141,11,579,655,720,775],[13,261,525,335,643,722,775],[15,8,389,585,335,707,788,849,903],[15,10,451,587,269,709,788,849,903],[16,459,516,393,642,329,768,855,915,967],[15,12,261,589,335,707,788,849,903],[14,261,525,321,655,707,786,839],[13,459,516,395,642,723,775],[15,8,459,580,395,706,789,849,903],[12,141,79,592,647,715],[14,8,389,451,658,721,775,843],[15,12,459,580,333,706,789,849,903],[16,459,516,269,640,333,770,855,915,967],[13,141,3,591,656,711,779],[14,459,516,269,651,706,787,839],[16,8,459,580,395,713,770,853,913,967],[13,451,269,581,656,715,775],[15,8,451,389,649,722,785,839,907],[16,12,459,580,267,717,770,853,913,967],[16,452,69,586,269,3,790,853,913,967],[15,12,451,261,653,722,785,839,907],[14,452,269,3,658,721,775,843],[12,335,78,581,656,711],[14,78,261,321,655,722,785,839],[13,5,522,69,654,723,775],[15,78,267,576,335,708,789,849,903],[14,78,389,321,655,722,785,839],[15,78,321,591,269,709,788,849,903],[15,78,395,576,335,708,789,849,903],[16,78,335,580,269,715,768,853,913,967],[10,138,519,591],[13,335,516,271,642,723,775],[15,8,335,580,457,706,789,849,903],[15,10,271,578,459,708,789,849,903],[16,3,520,5,650,69,782,855,915,967],[15,12,335,580,271,706,789,849,903],[16,335,516,393,640,457,770,855,915,967],[16,271,514,395,640,459,772,855,915,967],[17,335,516,271,642,395,777,832,919,979,1031],[12,137,75,592,647,719],[13,137,3,587,656,711,783],[11,335,69,592,647],[13,256,335,69,658,721,775],[11,69,526,583,651],[13,15,69,585,656,711,779],[13,384,335,69,658,721,775],[14,321,527,259,653,709,786,839],[13,15,69,589,656,711,779],[14,15,73,581,653,720,775,843],[11,69,522,583,655],[13,11,69,585,656,711,783],[9,327,527]]
def bankD15C11 : Array (List Nat) := #[[11,267,527,580,647],[13,72,335,585,644,721,775],[11,335,516,585,647],[13,74,271,587,644,721,775],[15,8,69,457,644,715,786,849,903],[11,271,516,587,647],[13,69,452,585,651,720,775],[13,459,74,581,656,711,777],[13,457,72,581,656,711,779],[11,452,521,583,651],[13,141,267,579,655,720,775],[15,8,389,335,643,713,786,849,903],[15,10,389,271,643,715,786,849,903],[15,76,5,452,649,715,786,849,903],[14,141,257,587,643,719,784,839],[14,393,514,335,649,708,787,839],[13,389,335,579,656,713,775],[16,10,393,578,457,715,772,853,913,967],[15,10,389,451,651,722,785,839,905],[16,12,269,578,335,713,772,853,913,967],[14,141,11,579,655,720,775,841],[14,395,514,271,651,708,787,839],[16,8,395,578,459,713,772,853,913,967],[13,389,271,579,656,715,775],[15,8,389,451,649,722,785,839,907],[16,12,333,578,271,715,772,853,913,967],[17,333,514,269,640,459,777,836,919,979,1031],[14,141,9,579,655,720,775,843],[15,69,389,451,658,713,779,848,903],[14,459,516,395,642,723,777,839],[14,457,516,393,642,723,779,839],[13,389,451,592,649,711,779],[16,452,3,588,69,267,790,853,913,967],[16,12,459,580,333,706,789,849,903,969],[16,12,457,580,269,706,789,849,903,971],[14,389,15,579,656,713,775,843],[13,78,267,591,644,721,775],[15,8,69,329,644,719,786,849,903],[15,10,69,267,644,719,786,849,903],[14,69,526,5,267,724,787,839],[15,78,389,267,641,719,786,849,903],[16,78,393,576,329,719,772,853,913,967],[16,78,395,576,267,719,772,853,913,967],[16,384,69,590,129,267,790,853,913,967],[11,267,516,591,647],[13,69,324,585,655,720,775],[13,335,78,581,656,711,777],[14,5,522,69,271,724,787,839],[14,5,522,69,654,723,775,841],[15,12,69,324,649,719,786,849,903],[15,78,389,321,655,722,785,839,905],[16,384,129,586,271,69,790,853,913,967],[16,78,395,576,335,708,789,849,903,969],[13,329,72,581,656,711,783],[11,324,521,583,655],[13,69,260,587,655,720,775],[14,5,520,69,335,724,787,839],[13,271,78,581,656,711,779],[14,5,520,69,654,723,775,843],[15,12,69,260,651,719,786,849,903],[16,384,129,584,335,69,790,853,913,967],[15,78,389,257,655,722,785,839,907],[16,78,393,576,271,708,789,849,903,971],[13,267,74,581,656,711,783],[14,5,520,69,650,723,775,847],[11,260,523,583,655],[12,69,267,591,656,711],[12,335,69,592,647,713],[12,271,69,592,647,715],[12,69,526,585,647,715],[14,12,69,267,655,722,785,839],[14,12,69,335,658,721,777,839],[14,12,69,271,658,721,779,839],[14,449,77,581,656,713,775,843],[12,267,69,592,647,719],[12,69,522,585,647,719],[12,69,520,587,647,719],[10,267,519,591]]
def bankD15C12 : Array (List Nat) := #[[10,399,516,583],[12,137,387,591,656,711],[13,137,13,579,655,720,775],[12,139,387,591,656,711],[14,8,325,399,643,722,785,839],[13,139,13,579,655,720,775],[13,261,523,399,643,722,775],[15,8,325,585,399,707,788,849,903],[15,10,261,587,399,707,788,849,903],[14,261,523,385,655,707,786,839],[12,461,76,581,656,711],[14,76,261,449,653,722,785,839],[14,76,325,449,653,722,785,839],[15,76,449,589,267,709,788,849,903],[10,142,519,589],[13,461,516,269,642,723,775],[15,8,461,580,393,706,789,849,903],[15,10,461,580,269,706,789,849,903],[16,461,516,329,640,393,770,855,915,967],[12,137,79,592,647,717],[13,137,3,591,656,711,781],[13,461,516,333,642,723,775],[15,8,461,580,333,706,789,849,903],[15,10,461,580,395,706,789,849,903],[16,461,516,267,640,395,770,855,915,967],[12,139,79,592,647,717],[14,8,325,451,658,721,775,845],[13,139,3,591,656,711,781],[14,461,516,267,653,706,787,839],[16,8,461,580,333,713,770,853,913,967],[16,10,461,580,269,715,770,853,913,967],[16,452,69,588,267,3,790,853,913,967],[13,451,267,581,656,717,775],[15,8,451,325,649,722,785,839,909],[15,10,451,261,651,722,785,839,909],[14,452,267,3,658,721,775,845],[12,399,78,581,656,711],[14,78,261,385,655,722,785,839],[14,78,325,385,655,722,785,839],[15,78,385,591,267,709,788,849,903],[13,5,524,69,654,723,775],[15,78,269,576,399,708,789,849,903],[15,78,333,576,399,708,789,849,903],[16,78,399,580,267,717,768,853,913,967],[10,140,519,591],[13,399,516,271,642,723,775],[15,8,399,580,457,706,789,849,903],[15,10,399,580,271,706,789,849,903],[16,399,516,329,640,457,770,855,915,967],[15,12,271,578,461,708,789,849,903],[16,3,520,5,652,69,782,855,915,967],[16,271,514,333,640,461,772,855,915,967],[17,399,516,271,642,333,777,832,919,979,1031],[12,137,77,592,647,719],[13,137,3,589,656,711,783],[13,399,516,335,642,723,775],[15,8,399,580,335,706,789,849,903],[15,10,399,580,459,706,789,849,903],[16,399,516,267,640,459,770,855,915,967],[15,12,335,578,461,708,789,849,903],[16,335,514,269,640,461,772,855,915,967],[16,3,522,5,652,69,782,855,915,967],[17,399,516,335,642,269,779,832,919,979,1031],[12,139,77,592,647,719],[14,8,325,387,658,721,775,847],[13,139,3,589,656,711,783],[14,399,516,267,655,706,787,839],[16,8,399,580,335,713,770,853,913,967],[16,10,399,580,271,715,770,853,913,967],[16,388,69,590,267,3,790,853,913,967],[16,12,461,580,267,719,770,853,913,967],[17,461,516,269,640,335,777,834,919,979,1031],[17,461,516,333,640,271,779,834,919,979,1031],[17,129,524,131,654,3,267,856,919,979,1031],[13,387,267,581,656,719,775],[15,8,387,325,649,722,785,839,911],[15,10,387,261,651,722,785,839,911],[14,388,267,3,658,721,775,847],[11,399,69,592,647],[13,256,399,69,658,721,775],[13,320,399,69,658,721,775],[14,385,527,259,651,709,786,839],[11,69,526,583,653],[13,15,69,585,656,711,781],[13,15,69,587,656,711,781],[14,15,73,581,651,720,775,845],[11,69,524,583,655],[13,13,69,585,656,711,783],[13,13,69,587,656,711,783],[14,13,73,581,651,720,775,847],[9,391,527]]
def bankD15C13 : Array (List Nat) := #[[11,269,527,580,647],[13,72,399,585,644,721,775],[11,399,516,585,647],[13,139,269,579,655,720,775],[15,8,325,399,643,713,786,849,903],[14,139,257,589,643,719,784,839],[14,329,514,399,649,708,787,839],[13,325,399,579,656,713,775],[16,10,267,578,399,713,772,853,913,967],[14,139,13,579,655,720,775,841],[13,76,271,589,644,721,775],[15,8,69,457,644,717,786,849,903],[15,76,325,271,641,717,786,849,903],[16,76,329,576,457,717,772,853,913,967],[11,271,516,589,647],[13,69,452,585,653,720,775],[13,461,76,581,656,711,777],[15,10,69,452,649,717,786,849,903],[15,76,325,449,653,722,785,839,905],[13,457,72,581,656,711,781],[11,452,521,583,653],[14,333,514,271,653,708,787,839],[16,8,333,578,461,713,772,853,913,967],[16,10,395,578,271,717,772,853,913,967],[17,395,514,267,640,461,777,836,919,979,1031],[13,325,271,579,656,717,775],[15,8,325,451,649,722,785,839,909],[14,139,9,579,655,720,775,845],[15,69,325,451,658,713,781,848,903],[14,461,516,333,642,723,777,839],[16,452,3,586,69,269,790,853,913,967],[16,10,461,580,395,706,789,849,903,969],[14,457,516,329,642,723,781,839],[13,325,451,592,649,711,781],[16,10,457,580,267,706,789,849,903,973],[14,325,15,579,656,713,775,845],[13,78,269,591,644,721,775],[15,8,69,393,644,719,786,849,903],[15,78,325,269,641,719,786,849,903],[16,78,329,576,393,719,772,853,913,967],[15,12,69,269,644,719,786,849,903],[14,69,526,5,269,724,787,839],[16,78,333,576,269,719,772,853,913,967],[16,320,69,590,129,269,790,853,913,967],[11,269,516,591,647],[13,69,388,585,655,720,775],[13,399,78,581,656,711,777],[15,10,69,388,649,719,786,849,903],[15,78,325,385,655,722,785,839,905],[14,5,524,69,271,724,787,839],[14,5,524,69,654,723,775,841],[16,320,129,588,271,69,790,853,913,967],[16,78,333,576,399,708,789,849,903,969],[13,393,72,581,656,711,783],[11,388,521,583,655],[14,335,514,269,655,708,787,839],[16,8,335,578,399,713,772,853,913,967],[16,10,459,578,269,719,772,853,913,967],[17,459,514,267,640,399,777,836,919,979,1031],[16,12,335,578,271,717,772,853,913,967],[16,322,131,590,269,5,790,853,913,967],[17,459,514,395,640,271,781,836,919,979,1031],[17,65,522,69,654,5,269,856,919,979,1031],[13,325,269,579,656,719,775],[15,8,325,387,649,722,785,839,911],[14,139,9,579,653,720,775,847],[15,69,325,387,658,713,783,848,903],[14,399,516,335,642,723,777,839],[16,388,3,586,69,271,790,853,913,967],[16,10,399,580,459,706,789,849,903,969],[16,322,5,588,131,271,790,853,913,967],[16,12,335,578,461,708,789,849,903,969],[17,3,522,5,652,69,271,856,919,979,1031],[16,201,15,77,596,721,597,325,860,799],[14,393,516,329,642,723,783,839],[13,325,387,592,649,711,783],[16,10,393,580,267,706,789,849,903,975],[14,325,13,579,656,713,775,847],[13,69,260,589,655,720,775],[14,5,520,69,399,724,787,839],[15,10,69,260,653,719,786,849,903],[16,320,129,584,399,69,790,853,913,967],[13,271,78,581,656,711,781],[14,5,520,69,654,723,775,845],[15,78,325,257,655,722,785,839,909],[16,78,329,576,271,708,789,849,903,973],[13,269,76,581,656,711,783],[14,5,520,69,652,723,775,847],[15,76,325,257,653,722,785,839,911],[16,76,329,576,269,708,789,849,903,975],[11,260,525,583,655],[12,69,269,591,656,711],[12,399,69,592,647,713],[14,10,69,269,655,722,785,839],[14,10,69,399,658,721,777,839],[12,271,69,592,647,717],[12,69,526,585,647,717],[14,10,69,271,658,721,781,839],[14,449,75,581,656,713,775,845],[12,269,69,592,647,719],[12,69,524,585,647,719],[14,10,69,269,658,721,783,839],[14,385,75,581,656,713,775,847],[12,69,520,589,647,719],[10,269,519,591]]
def bankD15C14 : Array (List Nat) := #[[11,333,527,580,647],[13,137,333,579,655,720,775],[14,137,321,589,643,719,784,839],[13,74,399,587,644,721,775],[15,74,261,399,641,715,786,849,903],[11,399,516,587,647],[14,267,514,399,651,708,787,839],[16,8,329,578,399,715,772,853,913,967],[13,261,399,579,656,715,775],[14,137,13,579,655,720,775,843],[13,76,335,589,644,721,775],[15,76,261,335,641,717,786,849,903],[15,10,69,459,644,717,786,849,903],[16,76,267,576,459,717,772,853,913,967],[11,335,516,589,647],[14,269,514,335,653,708,787,839],[16,8,393,578,335,717,772,853,913,967],[16,10,269,578,461,715,772,853,913,967],[17,393,514,329,640,461,779,836,919,979,1031],[13,261,335,579,656,717,775],[14,137,11,579,655,720,775,845],[13,69,452,587,653,720,775],[15,8,69,452,651,717,786,849,903],[13,461,76,581,656,711,779],[15,76,261,449,653,722,785,839,907],[13,459,74,581,656,711,781],[15,74,261,449,651,722,785,839,909],[11,452,523,583,653],[15,69,261,451,658,715,781,848,903],[16,452,3,584,69,333,790,853,913,967],[14,461,516,269,642,723,779,839],[16,8,461,580,393,706,789,849,903,971],[14,459,516,267,642,723,781,839],[16,8,459,580,329,706,789,849,903,973],[13,261,451,592,651,711,781],[14,261,15,579,656,715,775,845],[13,78,333,591,644,721,775],[15,78,261,333,641,719,786,849,903],[15,10,69,395,644,719,786,849,903],[16,78,267,576,395,719,772,853,913,967],[15,12,69,333,644,719,786,849,903],[16,78,269,576,333,719,772,853,913,967],[14,69,526,5,333,724,787,839],[16,256,69,590,129,333,790,853,913,967],[11,333,516,591,647],[14,271,514,333,655,708,787,839],[16,8,457,578,333,719,772,853,913,967],[16,10,271,578,399,715,772,853,913,967],[17,457,514,329,640,399,779,836,919,979,1031],[16,12,271,578,335,717,772,853,913,967],[17,457,514,393,640,335,781,836,919,979,1031],[16,258,131,590,333,5,790,853,913,967],[17,65,520,69,654,5,333,856,919,979,1031],[13,261,333,579,656,719,775],[14,137,11,579,653,720,775,847],[13,69,388,587,655,720,775],[15,8,69,388,651,719,786,849,903],[13,399,78,581,656,711,779],[15,78,261,385,655,722,785,839,907],[14,5,524,69,335,724,787,839],[16,256,129,588,335,69,790,853,913,967],[14,5,524,69,654,723,775,843],[16,78,269,576,399,708,789,849,903,971],[13,395,74,581,656,711,783],[15,74,261,385,651,722,785,839,911],[11,388,523,583,655],[15,69,261,387,658,715,783,848,903],[16,388,3,584,69,335,790,853,913,967],[14,399,516,271,642,723,779,839],[16,8,399,580,457,706,789,849,903,971],[16,258,5,588,131,335,790,853,913,967],[17,3,520,5,652,69,335,856,919,979,1031],[16,12,271,578,461,708,789,849,903,971],[16,203,15,77,596,721,597,261,860,799],[14,395,516,267,642,723,783,839],[16,8,395,580,329,706,789,849,903,975],[13,261,387,592,651,711,783],[14,261,13,579,656,715,775,847],[13,69,324,589,655,720,775],[15,8,69,324,653,719,786,849,903],[14,5,522,69,399,724,787,839],[16,256,129,586,399,69,790,853,913,967],[13,335,78,581,656,711,781],[15,78,261,321,655,722,785,839,909],[14,5,522,69,654,723,775,845],[16,78,267,576,335,708,789,849,903,973],[13,333,76,581,656,711,783],[15,76,261,321,653,722,785,839,911],[14,5,522,69,652,723,775,847],[16,76,267,576,333,708,789,849,903,975],[11,324,525,583,655],[15,69,261,323,658,717,783,848,903],[16,324,3,584,69,399,790,853,913,967],[16,258,5,586,131,399,790,853,913,967],[17,3,520,5,650,69,399,856,919,979,1031],[14,335,516,271,642,723,781,839],[16,8,335,580,457,706,789,849,903,973],[16,10,271,578,459,708,789,849,903,973],[16,205,15,75,596,721,597,261,860,799],[14,333,516,269,642,723,783,839],[16,8,333,580,393,706,789,849,903,975],[16,10,269,578,395,708,789,849,903,975],[16,207,13,75,596,721,597,261,860,799],[13,261,323,592,653,711,783],[14,261,11,579,656,717,775,847],[12,69,333,591,656,711],[14,8,69,333,655,722,785,839],[12,399,69,592,647,715],[14,8,69,399,658,721,779,839],[12,335,69,592,647,717],[14,8,69,335,658,721,781,839],[12,69,526,587,647,717],[14,449,73,581,656,715,775,845],[12,333,69,592,647,719],[14,8,69,333,658,721,783,839],[12,69,524,587,647,719],[14,385,73,581,656,715,775,847],[12,69,522,589,647,719],[14,321,73,581,656,717,775,847],[10,333,519,591]]
def bankD15C15 : Array (List Nat) := #[[8,135],[10,72,517,583],[9,137,519],[10,74,517,583],[12,73,11,592,645,711],[9,139,519],[11,267,514,581,647],[11,74,517,585,647],[11,72,517,587,647],[10,137,519,587],[10,76,517,583],[12,73,13,592,645,711],[12,75,13,592,645,711],[13,13,73,587,656,709,775],[9,141,519],[11,269,514,581,647],[11,76,517,585,647],[13,75,9,589,656,709,775],[13,75,13,592,645,713,775],[11,72,517,589,647],[10,137,519,589],[11,333,514,581,647],[13,73,11,589,656,709,775],[11,76,517,587,647],[13,73,13,592,645,715,775],[11,74,517,589,647],[13,73,11,592,645,717,775],[10,139,519,589],[12,267,525,578,645,711],[12,333,514,581,649,711],[12,269,514,581,651,711],[12,76,517,585,647,715],[12,267,514,581,653,711],[12,74,517,585,647,717],[12,72,517,587,647,717],[11,261,523,583,653],[10,78,517,583],[12,73,15,592,645,711],[12,75,15,592,645,711],[13,15,73,587,656,709,775],[12,77,15,592,645,711],[13,15,73,589,656,709,775],[13,15,75,589,656,709,775],[14,15,259,587,653,720,773,839],[9,143,519],[11,271,514,581,647],[11,78,517,585,647],[13,75,9,591,656,709,775],[13,75,15,592,645,713,775],[13,77,9,591,656,709,775],[13,77,15,592,645,713,775],[14,75,525,257,655,722,773,839],[14,15,323,589,656,709,777,839],[11,72,517,591,647],[10,137,519,591],[11,335,514,581,647],[13,73,11,591,656,709,775],[11,78,517,587,647],[13,73,15,592,645,715,775],[13,77,11,591,656,709,775],[14,73,525,321,655,722,773,839],[13,77,15,592,645,715,775],[14,15,259,589,656,709,779,839],[11,74,517,591,647],[13,73,11,592,645,719,775],[10,139,519,591],[12,267,527,578,645,711],[12,335,514,581,649,711],[12,271,514,581,651,711],[12,78,517,585,647,715],[14,77,257,587,655,720,773,839],[14,77,321,591,656,709,777,839],[14,77,257,591,656,709,779,839],[14,77,15,592,645,713,775,843],[12,267,514,581,655,711],[12,74,517,585,647,719],[12,72,517,587,647,719],[11,261,523,583,655],[11,399,514,581,647],[13,73,13,591,656,709,775],[13,75,13,591,656,709,775],[14,73,523,385,655,722,773,839],[11,78,517,589,647],[13,73,15,592,645,717,775],[13,75,15,592,645,717,775],[14,15,259,587,656,709,781,839],[11,76,517,591,647],[13,73,13,592,645,719,775],[13,75,13,592,645,719,775],[14,13,259,587,656,709,783,839],[10,141,519,591],[12,269,527,578,645,711],[12,399,514,581,649,711],[14,75,257,589,655,720,773,839],[14,75,385,591,656,709,777,839],[12,271,514,581,653,711],[12,78,517,585,647,717],[14,75,257,591,656,709,781,839],[14,75,15,592,645,713,775,845],[12,269,514,581,655,711],[12,76,517,585,647,719],[14,75,257,589,656,709,783,839],[14,75,13,592,645,713,775,847],[12,72,517,589,647,719],[11,261,525,583,655],[12,333,527,578,645,711],[14,73,321,589,655,720,773,839],[12,399,514,581,651,711],[14,73,385,591,656,709,779,839],[12,335,514,581,653,711],[14,73,321,591,656,709,781,839],[12,78,517,587,647,717],[14,73,15,592,645,715,775,845],[12,333,514,581,655,711],[14,73,321,589,656,709,783,839],[12,76,517,587,647,719],[14,73,13,592,645,715,775,847],[12,74,517,589,647,719],[14,73,11,592,645,717,775,847],[11,325,525,583,655],[9,69,519],[10,69,521,583],[10,69,523,583],[11,73,517,587,647],[10,69,525,583],[11,73,517,589,647],[11,75,517,589,647],[12,73,517,587,647,717],[10,69,527,583],[11,73,517,591,647],[11,75,517,591,647],[12,73,517,587,647,719],[11,77,517,591,647],[12,73,517,589,647,719],[12,75,517,589,647,719],[8,1024]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD0C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 0
      (decodeNet (bankD0C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD1C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 1
      (decodeNet (bankD1C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD1C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 1
      (decodeNet (bankD1C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD2C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 2
      (decodeNet (bankD2C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD2C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 2
      (decodeNet (bankD2C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD2C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 2
      (decodeNet (bankD2C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD3C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 3
      (decodeNet (bankD3C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD3C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 3
      (decodeNet (bankD3C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD3C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 3
      (decodeNet (bankD3C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD3C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 3
      (decodeNet (bankD3C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD4C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 4
      (decodeNet (bankD4C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD4C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 4
      (decodeNet (bankD4C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD4C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 4
      (decodeNet (bankD4C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD4C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 4
      (decodeNet (bankD4C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD4C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 4
      (decodeNet (bankD4C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 5
      (decodeNet (bankD5C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 5
      (decodeNet (bankD5C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 5
      (decodeNet (bankD5C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 5
      (decodeNet (bankD5C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 5
      (decodeNet (bankD5C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD5C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 5
      (decodeNet (bankD5C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 6
      (decodeNet (bankD6C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 6
      (decodeNet (bankD6C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 6
      (decodeNet (bankD6C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 6
      (decodeNet (bankD6C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 6
      (decodeNet (bankD6C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 6
      (decodeNet (bankD6C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD6C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 6
      (decodeNet (bankD6C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 7
      (decodeNet (bankD7C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 7
      (decodeNet (bankD7C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 7
      (decodeNet (bankD7C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 7
      (decodeNet (bankD7C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 7
      (decodeNet (bankD7C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 7
      (decodeNet (bankD7C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 7
      (decodeNet (bankD7C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD7C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 7
      (decodeNet (bankD7C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 8
      (decodeNet (bankD8C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 8
      (decodeNet (bankD8C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 8
      (decodeNet (bankD8C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 8
      (decodeNet (bankD8C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 8
      (decodeNet (bankD8C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 8
      (decodeNet (bankD8C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 8
      (decodeNet (bankD8C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 8
      (decodeNet (bankD8C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD8C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 8
      (decodeNet (bankD8C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 9
      (decodeNet (bankD9C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 9
      (decodeNet (bankD9C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 9
      (decodeNet (bankD9C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 9
      (decodeNet (bankD9C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 9
      (decodeNet (bankD9C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 9
      (decodeNet (bankD9C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 9
      (decodeNet (bankD9C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 9
      (decodeNet (bankD9C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 9
      (decodeNet (bankD9C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD9C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 9
      (decodeNet (bankD9C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 10
      (decodeNet (bankD10C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 10
      (decodeNet (bankD10C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 10
      (decodeNet (bankD10C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 10
      (decodeNet (bankD10C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 10
      (decodeNet (bankD10C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 10
      (decodeNet (bankD10C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 10
      (decodeNet (bankD10C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 10
      (decodeNet (bankD10C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 10
      (decodeNet (bankD10C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 10
      (decodeNet (bankD10C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD10C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 10
      (decodeNet (bankD10C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 11
      (decodeNet (bankD11C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 11
      (decodeNet (bankD11C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 11
      (decodeNet (bankD11C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 11
      (decodeNet (bankD11C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 11
      (decodeNet (bankD11C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 11
      (decodeNet (bankD11C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 11
      (decodeNet (bankD11C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 11
      (decodeNet (bankD11C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 11
      (decodeNet (bankD11C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 11
      (decodeNet (bankD11C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 11
      (decodeNet (bankD11C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD11C11 : ∀ (b : Fin 12) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 11 11
      (decodeNet (bankD11C11[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 12
      (decodeNet (bankD12C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 12
      (decodeNet (bankD12C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 12
      (decodeNet (bankD12C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 12
      (decodeNet (bankD12C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 12
      (decodeNet (bankD12C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 12
      (decodeNet (bankD12C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 12
      (decodeNet (bankD12C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 12
      (decodeNet (bankD12C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 12
      (decodeNet (bankD12C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 12
      (decodeNet (bankD12C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 12
      (decodeNet (bankD12C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C11 : ∀ (b : Fin 12) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 11 12
      (decodeNet (bankD12C11[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD12C12 : ∀ (b : Fin 13) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 12 12
      (decodeNet (bankD12C12[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 13
      (decodeNet (bankD13C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 13
      (decodeNet (bankD13C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 13
      (decodeNet (bankD13C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 13
      (decodeNet (bankD13C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 13
      (decodeNet (bankD13C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 13
      (decodeNet (bankD13C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 13
      (decodeNet (bankD13C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 13
      (decodeNet (bankD13C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 13
      (decodeNet (bankD13C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 13
      (decodeNet (bankD13C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 13
      (decodeNet (bankD13C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C11 : ∀ (b : Fin 12) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 11 13
      (decodeNet (bankD13C11[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C12 : ∀ (b : Fin 13) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 12 13
      (decodeNet (bankD13C12[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD13C13 : ∀ (b : Fin 14) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 13 13
      (decodeNet (bankD13C13[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 14
      (decodeNet (bankD14C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 14
      (decodeNet (bankD14C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 14
      (decodeNet (bankD14C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 14
      (decodeNet (bankD14C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 14
      (decodeNet (bankD14C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 14
      (decodeNet (bankD14C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 14
      (decodeNet (bankD14C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 14
      (decodeNet (bankD14C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 14
      (decodeNet (bankD14C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 14
      (decodeNet (bankD14C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 14
      (decodeNet (bankD14C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C11 : ∀ (b : Fin 12) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 11 14
      (decodeNet (bankD14C11[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C12 : ∀ (b : Fin 13) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 12 14
      (decodeNet (bankD14C12[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C13 : ∀ (b : Fin 14) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 13 14
      (decodeNet (bankD14C13[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD14C14 : ∀ (b : Fin 15) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 14 14
      (decodeNet (bankD14C14[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C0 : ∀ (b : Fin 1) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 0 15
      (decodeNet (bankD15C0[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C1 : ∀ (b : Fin 2) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 1 15
      (decodeNet (bankD15C1[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C2 : ∀ (b : Fin 3) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 2 15
      (decodeNet (bankD15C2[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C3 : ∀ (b : Fin 4) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 3 15
      (decodeNet (bankD15C3[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C4 : ∀ (b : Fin 5) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 4 15
      (decodeNet (bankD15C4[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C5 : ∀ (b : Fin 6) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 5 15
      (decodeNet (bankD15C5[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C6 : ∀ (b : Fin 7) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 6 15
      (decodeNet (bankD15C6[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C7 : ∀ (b : Fin 8) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 7 15
      (decodeNet (bankD15C7[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C8 : ∀ (b : Fin 9) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 8 15
      (decodeNet (bankD15C8[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C9 : ∀ (b : Fin 10) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 9 15
      (decodeNet (bankD15C9[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C10 : ∀ (b : Fin 11) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 10 15
      (decodeNet (bankD15C10[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C11 : ∀ (b : Fin 12) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 11 15
      (decodeNet (bankD15C11[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C12 : ∀ (b : Fin 13) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 12 15
      (decodeNet (bankD15C12[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C13 : ∀ (b : Fin 14) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 13 15
      (decodeNet (bankD15C13[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C14 : ∀ (b : Fin 15) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 14 15
      (decodeNet (bankD15C14[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verifiedD15C15 : ∀ (b : Fin 16) (a : Fin (b.val+1)),
    acceptable (Fin.ofNat 16 a.val) (Fin.ofNat 16 b.val) 15 15
      (decodeNet (bankD15C15[b.val*(b.val+1)/2+a.val]?.getD [])) = true := by decide +kernel
theorem sorted4 (a b c d : R4) (h1 : a≤b) (h2 : b≤c) (h3 : c≤d) : Good (board4 a b c d) := by
  rcases d with ⟨d,hd⟩
  rcases c with ⟨c,hc⟩
  have hb' : b.val ≤ c := h2
  have ha' : a.val ≤ b.val := h1
  have hcd : c ≤ d := h3
  by_cases d0 : d=0
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD0C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d1 : d=1
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD1C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD1C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d2 : d=2
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD2C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD2C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD2C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d3 : d=3
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD3C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD3C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD3C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD3C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d4 : d=4
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD4C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD4C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD4C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD4C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD4C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d5 : d=5
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD5C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD5C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD5C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD5C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD5C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD5C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d6 : d=6
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD6C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD6C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD6C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD6C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD6C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD6C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD6C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d7 : d=7
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD7C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD7C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD7C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD7C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD7C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD7C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD7C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD7C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d8 : d=8
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD8C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD8C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD8C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD8C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD8C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD8C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD8C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD8C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD8C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d9 : d=9
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD9C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD9C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD9C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD9C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD9C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD9C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD9C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD9C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD9C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD9C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d10 : d=10
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD10C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD10C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD10C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD10C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD10C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD10C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD10C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD10C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD10C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD10C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD10C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d11 : d=11
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD11C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD11C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD11C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD11C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD11C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD11C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD11C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD11C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD11C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD11C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD11C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c11 : c=11
    · subst c
      have h := verifiedD11C11 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d12 : d=12
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD12C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD12C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD12C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD12C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD12C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD12C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD12C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD12C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD12C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD12C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD12C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c11 : c=11
    · subst c
      have h := verifiedD12C11 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c12 : c=12
    · subst c
      have h := verifiedD12C12 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d13 : d=13
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD13C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD13C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD13C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD13C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD13C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD13C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD13C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD13C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD13C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD13C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD13C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c11 : c=11
    · subst c
      have h := verifiedD13C11 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c12 : c=12
    · subst c
      have h := verifiedD13C12 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c13 : c=13
    · subst c
      have h := verifiedD13C13 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d14 : d=14
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD14C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD14C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD14C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD14C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD14C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD14C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD14C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD14C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD14C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD14C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD14C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c11 : c=11
    · subst c
      have h := verifiedD14C11 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c12 : c=12
    · subst c
      have h := verifiedD14C12 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c13 : c=13
    · subst c
      have h := verifiedD14C13 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c14 : c=14
    · subst c
      have h := verifiedD14C14 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  by_cases d15 : d=15
  · subst d
    by_cases c0 : c=0
    · subst c
      have h := verifiedD15C0 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c1 : c=1
    · subst c
      have h := verifiedD15C1 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c2 : c=2
    · subst c
      have h := verifiedD15C2 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c3 : c=3
    · subst c
      have h := verifiedD15C3 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c4 : c=4
    · subst c
      have h := verifiedD15C4 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c5 : c=5
    · subst c
      have h := verifiedD15C5 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c6 : c=6
    · subst c
      have h := verifiedD15C6 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c7 : c=7
    · subst c
      have h := verifiedD15C7 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c8 : c=8
    · subst c
      have h := verifiedD15C8 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c9 : c=9
    · subst c
      have h := verifiedD15C9 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c10 : c=10
    · subst c
      have h := verifiedD15C10 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c11 : c=11
    · subst c
      have h := verifiedD15C11 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c12 : c=12
    · subst c
      have h := verifiedD15C12 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c13 : c=13
    · subst c
      have h := verifiedD15C13 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c14 : c=14
    · subst c
      have h := verifiedD15C14 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    by_cases c15 : c=15
    · subst c
      have h := verifiedD15C15 ⟨b.val,by omega⟩ ⟨a.val,by change a.val < b.val+1; omega⟩
      have ar : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have br : Fin.ofNat 16 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [ar,br] at h
      exact acceptable_good _ _ _ _ _ h
    omega
  omega
theorem swapRecover (A : V4 → V4 → Bool) (i j : V4)
    (h : Good (fun u v => A (Equiv.swap i j u) v)) : Good A := by
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide)
     (fun u v => A (Equiv.swap i j u) v) (Equiv.swap i j) id (Equiv.swap i j).surjective Function.surjective_id h
  simpa using hx
theorem perm0 (a b c d : R4) (h : Good (board4 a b c d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,1,2,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a b c d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a b c d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm1 (a b c d : R4) (h : Good (board4 a b d c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,1,3,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a b d c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a b d c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm2 (a b c d : R4) (h : Good (board4 a c b d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,2,1,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a c b d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a c b d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm3 (a b c d : R4) (h : Good (board4 a c d b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,3,1,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a c d b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a c d b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm4 (a b c d : R4) (h : Good (board4 a d b c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,2,3,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a d b c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a d b c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm5 (a b c d : R4) (h : Good (board4 a d c b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![0,3,2,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 a d c b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 a d c b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm6 (a b c d : R4) (h : Good (board4 b a c d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,0,2,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b a c d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b a c d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm7 (a b c d : R4) (h : Good (board4 b a d c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,0,3,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b a d c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b a d c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm8 (a b c d : R4) (h : Good (board4 b c a d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,0,1,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b c a d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b c a d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm9 (a b c d : R4) (h : Good (board4 b c d a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,0,1,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b c d a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b c d a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm10 (a b c d : R4) (h : Good (board4 b d a c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,0,3,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b d a c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b d a c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm11 (a b c d : R4) (h : Good (board4 b d c a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,0,2,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 b d c a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 b d c a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm12 (a b c d : R4) (h : Good (board4 c a b d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,2,0,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c a b d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c a b d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm13 (a b c d : R4) (h : Good (board4 c a d b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,3,0,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c a d b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c a d b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm14 (a b c d : R4) (h : Good (board4 c b a d)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,1,0,3]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c b a d)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c b a d (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm15 (a b c d : R4) (h : Good (board4 c b d a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,1,0,2]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c b d a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c b d a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm16 (a b c d : R4) (h : Good (board4 c d a b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,3,0,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c d a b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c d a b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm17 (a b c d : R4) (h : Good (board4 c d b a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,2,0,1]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 c d b a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 c d b a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm18 (a b c d : R4) (h : Good (board4 d a b c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,2,3,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d a b c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d a b c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm19 (a b c d : R4) (h : Good (board4 d a c b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![1,3,2,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d a c b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d a c b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm20 (a b c d : R4) (h : Good (board4 d b a c)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,1,3,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d b a c)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d b a c (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm21 (a b c d : R4) (h : Good (board4 d b c a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,1,2,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d b c a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d b c a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm22 (a b c d : R4) (h : Good (board4 d c a b)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![2,3,1,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d c a b)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d c a b (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem perm23 (a b c d : R4) (h : Good (board4 d c b a)) : Good (board4 a b c d) := by
  let f : V4 → V4 := ![3,2,1,0]
  have hf : Function.Surjective f := by decide +kernel
  have hx := fiberLift (n:=4) (k:=4) (by decide) (by decide) (board4 d c b a)
      f id hf Function.surjective_id h
  have eq : (fun u v => board4 d c b a (f u) (id v))=board4 a b c d := by
    funext u v
    fin_cases u <;> rfl
  rwa [eq] at hx
theorem sideFour (A : V4 → V4 → Bool) : Good A := by
  rw [← completeRows A]
  generalize rowCode (A 0)=a
  generalize rowCode (A 1)=b
  generalize rowCode (A 2)=c
  generalize rowCode (A 3)=d
  by_cases h01 : a.val≤b.val
  · by_cases h23 : c.val≤d.val
    · by_cases h02 : a.val≤c.val
      · by_cases h12 : b.val≤c.val
        · exact perm0 a b c d (sorted4 a b c d (by change a.val≤b.val; omega) (by change b.val≤c.val; omega) (by change c.val≤d.val; omega))
        · by_cases h13 : b.val≤d.val
          · exact perm2 a b c d (sorted4 a c b d (by change a.val≤c.val; omega) (by change c.val≤b.val; omega) (by change b.val≤d.val; omega))
          · exact perm3 a b c d (sorted4 a c d b (by change a.val≤c.val; omega) (by change c.val≤d.val; omega) (by change d.val≤b.val; omega))
      · by_cases h03 : a.val≤d.val
        · by_cases h13 : b.val≤d.val
          · exact perm12 a b c d (sorted4 c a b d (by change c.val≤a.val; omega) (by change a.val≤b.val; omega) (by change b.val≤d.val; omega))
          · exact perm13 a b c d (sorted4 c a d b (by change c.val≤a.val; omega) (by change a.val≤d.val; omega) (by change d.val≤b.val; omega))
        · exact perm16 a b c d (sorted4 c d a b (by change c.val≤d.val; omega) (by change d.val≤a.val; omega) (by change a.val≤b.val; omega))
    · by_cases h03 : a.val≤d.val
      · by_cases h12 : b.val≤c.val
        · by_cases h13 : b.val≤d.val
          · exact perm1 a b c d (sorted4 a b d c (by change a.val≤b.val; omega) (by change b.val≤d.val; omega) (by change d.val≤c.val; omega))
          · exact perm4 a b c d (sorted4 a d b c (by change a.val≤d.val; omega) (by change d.val≤b.val; omega) (by change b.val≤c.val; omega))
        · exact perm5 a b c d (sorted4 a d c b (by change a.val≤d.val; omega) (by change d.val≤c.val; omega) (by change c.val≤b.val; omega))
      · by_cases h02 : a.val≤c.val
        · by_cases h12 : b.val≤c.val
          · exact perm18 a b c d (sorted4 d a b c (by change d.val≤a.val; omega) (by change a.val≤b.val; omega) (by change b.val≤c.val; omega))
          · exact perm19 a b c d (sorted4 d a c b (by change d.val≤a.val; omega) (by change a.val≤c.val; omega) (by change c.val≤b.val; omega))
        · exact perm22 a b c d (sorted4 d c a b (by change d.val≤c.val; omega) (by change c.val≤a.val; omega) (by change a.val≤b.val; omega))
  · by_cases h23 : c.val≤d.val
    · by_cases h03 : a.val≤d.val
      · by_cases h02 : a.val≤c.val
        · exact perm6 a b c d (sorted4 b a c d (by change b.val≤a.val; omega) (by change a.val≤c.val; omega) (by change c.val≤d.val; omega))
        · by_cases h12 : b.val≤c.val
          · exact perm8 a b c d (sorted4 b c a d (by change b.val≤c.val; omega) (by change c.val≤a.val; omega) (by change a.val≤d.val; omega))
          · exact perm14 a b c d (sorted4 c b a d (by change c.val≤b.val; omega) (by change b.val≤a.val; omega) (by change a.val≤d.val; omega))
      · by_cases h12 : b.val≤c.val
        · exact perm9 a b c d (sorted4 b c d a (by change b.val≤c.val; omega) (by change c.val≤d.val; omega) (by change d.val≤a.val; omega))
        · by_cases h13 : b.val≤d.val
          · exact perm15 a b c d (sorted4 c b d a (by change c.val≤b.val; omega) (by change b.val≤d.val; omega) (by change d.val≤a.val; omega))
          · exact perm17 a b c d (sorted4 c d b a (by change c.val≤d.val; omega) (by change d.val≤b.val; omega) (by change b.val≤a.val; omega))
    · by_cases h02 : a.val≤c.val
      · by_cases h03 : a.val≤d.val
        · exact perm7 a b c d (sorted4 b a d c (by change b.val≤a.val; omega) (by change a.val≤d.val; omega) (by change d.val≤c.val; omega))
        · by_cases h13 : b.val≤d.val
          · exact perm10 a b c d (sorted4 b d a c (by change b.val≤d.val; omega) (by change d.val≤a.val; omega) (by change a.val≤c.val; omega))
          · exact perm20 a b c d (sorted4 d b a c (by change d.val≤b.val; omega) (by change b.val≤a.val; omega) (by change a.val≤c.val; omega))
      · by_cases h12 : b.val≤c.val
        · by_cases h13 : b.val≤d.val
          · exact perm11 a b c d (sorted4 b d c a (by change b.val≤d.val; omega) (by change d.val≤c.val; omega) (by change c.val≤a.val; omega))
          · exact perm21 a b c d (sorted4 d b c a (by change d.val≤b.val; omega) (by change b.val≤c.val; omega) (by change c.val≤a.val; omega))
        · exact perm23 a b c d (sorted4 d c b a (by change d.val≤c.val; omega) (by change c.val≤b.val; omega) (by change b.val≤a.val; omega))
theorem fourType {n : Nat} (hn : 4≤n) (Q : V4 → V4 → Bool) (r c : Fin n → V4)
    (hr : Function.Surjective r) (hc : Function.Surjective c) : Good (fun i j => Q (r i) (c j)) :=
  fiberLift (by decide) hn Q r c hr hc (sideFour Q)
end PEqualNP.Outside.L_meta_25454
