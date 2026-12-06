import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2377_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def LeWord (x y : List Bool) := ∀ i, x.getD i false = true → y.getD i false = true
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (x : List Bool) := gs.foldl step x

theorem run_len (gs : List Gate) (x : List Bool) : (run gs x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    simp only [run,List.foldl_cons,List.length_cons]
    change (run gs (step x g)).length = _
    rw [ih]
    simp [step,Nat.add_comm,Nat.add_left_comm]

theorem run_app (gs hs : List Gate) (x : List Bool) : run (gs++hs) x = run hs (run gs x) := by
  simp [run,List.foldl_append]

theorem get_empty {α : Type} (x : List α) (d : α) {i : Nat} (h : x.length ≤ i) : x.getD i d = d := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

theorem run_stable (gs : List Gate) (x : List Bool) (i : Nat) (h : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step x g)).getD i false = _
    rw [ih _ (by simp [step]; omega), step, List.getD_append _ _ _ _ h]

theorem snoc_order {x y : List Bool} (hlen : x.length = y.length) (h : LeWord x y)
    {a b : Bool} (hab : a = true → b = true) : LeWord (x++[a]) (y++[b]) := by
  intro i hi
  by_cases hh : i < x.length
  · rw [List.getD_append _ _ _ _ hh] at hi
    rw [List.getD_append _ _ _ _ (hlen ▸ hh)]
    exact h _ hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    rw [List.getD_append_right _ _ _ _ (by omega), ← hlen]
    by_cases he : i = x.length
    · subst i
      simpa using hab (by simpa using hi)
    · have hz : i - x.length ≠ 0 := by omega
      have hf := get_empty [a] false (i := i-x.length) (by simp; omega)
      rw [hf] at hi
      contradiction

theorem gate_order {x y : List Bool} (hx : LeWord x y) (op : GateOp)
    (h : op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) (l : List Nat) :
    op.eval (l.map fun i => x.getD i false) = true →
      op.eval (l.map fun i => y.getD i false) = true := by
  simp at h
  rcases h with rfl|rfl
  · simp only [GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
    exact fun h i hi => hx i (h i hi)
  · simp only [GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    exact fun ⟨i,hi,he⟩ => ⟨i,hi,hx i he⟩

theorem run_order (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp))
    {x y : List Bool} (hlen : x.length = y.length) (hx : LeWord x y) :
    LeWord (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact hx
  | cons g gs ih =>
    change LeWord (run gs (step x g)) (run gs (step y g))
    exact ih (fun g h => hg g (List.mem_cons_of_mem _ h)) (by simp [step,hlen])
      (snoc_order hlen hx (gate_order hx g.op (hg g (by simp)) g.inputs))

theorem eval_order {C : Circuit} (h : Monotone2 C) {x y : List Bool}
    (hlen : x.length = y.length) (hx : LeWord x y) (ht : C.eval x = true) : C.eval y = true :=
  run_order C.gates (fun g hg => (h g hg).1) hlen hx C.output ht

def valid (n : Nat) (gs : List Gate) := Monotone2 ⟨gs,0⟩ ∧ ReadsBack n ⟨gs,0⟩

theorem valid_snoc {n : Nat} {gs : List Gate} (h : valid n gs) (g : Gate)
    (hop : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) (hl : g.inputs.length ≤ 2)
    (hr : ∀ i ∈ g.inputs, i < n+gs.length) : valid n (gs++[g]) := by
  constructor
  · intro a ha
    change a ∈ gs ++ [g] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 _ ha
    · have he : a = g := List.mem_singleton.mp ha
      subst a
      exact ⟨hop,hl⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact h.2 j hj' i hi
    · have he : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ (le_refl _)] at hi
      simpa using hr i (by simpa using hi)

theorem appended_wire (gs : List Gate) (x : List Bool) (g : Gate) :
    (run (gs++[g]) x).getD (x.length+gs.length) false =
      g.op.eval (g.inputs.map fun i => (run gs x).getD i false) := by
  rw [run_app, ← run_len gs x]
  change (step (run gs x) g).getD (run gs x).length false = _
  rw [step,List.getD_append_right _ _ _ _ (le_refl _)]
  simp

theorem and_term (n : Nat) (l : List Nat) (hl : ∀ i ∈ l, i < n)
    (gs : List Gate) (hgs : valid n gs) :
    ∃ hs p, valid n (gs++hs) ∧ p < n+(gs++hs).length ∧
      ∀ x : List Bool, x.length = n →
        (run (gs++hs) x).getD p false = l.all (fun i => x.getD i false) := by
  induction l with
  | nil =>
    refine ⟨[⟨.and,[]⟩],n+gs.length,valid_snoc hgs _ (by simp) (by simp) (by simp),by simp,?_⟩
    intro x hx
    rw [← hx,appended_wire]
    rfl
  | cons i l ih =>
    obtain ⟨hs,p,hv,hp,he⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    let g : Gate := ⟨.and,[i,p]⟩
    have hi := hl i (by simp)
    have hV := valid_snoc hv g (by simp [g]) (by simp [g]) (by
      intro j hj
      simp [g] at hj
      rcases hj with rfl|rfl <;> omega)
    refine ⟨hs++[g],n+(gs++hs).length,by simpa [List.append_assoc] using hV,by simp,?_⟩
    intro x hx
    have hraw : (run (gs++hs) x).getD i false = x.getD i false := run_stable _ _ _ (by omega)
    rw [← List.append_assoc, ← hx,appended_wire]
    simp only [g,GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_true]
    rw [hraw,he x hx]

theorem or_terms (n : Nat) (l : List (List Nat)) (hl : ∀ s ∈ l, ∀ i ∈ s, i < n)
    (gs : List Gate) (hgs : valid n gs) :
    ∃ hs p, valid n (gs++hs) ∧ p < n+(gs++hs).length ∧
      ∀ x : List Bool, x.length = n →
        (run (gs++hs) x).getD p false = l.any (fun s => s.all (fun i => x.getD i false)) := by
  induction l with
  | nil =>
    refine ⟨[⟨.or,[]⟩],n+gs.length,valid_snoc hgs _ (by simp) (by simp) (by simp),by simp,?_⟩
    intro x hx
    rw [← hx,appended_wire]
    rfl
  | cons t l ih =>
    obtain ⟨hs,p,hv,hp,he⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    obtain ⟨ts,q,hv',hq,he'⟩ := and_term n t (hl t (by simp)) (gs++hs) hv
    let g : Gate := ⟨.or,[q,p]⟩
    have hV := valid_snoc hv' g (by simp [g]) (by simp [g]) (by
      intro j hj
      simp [g] at hj
      rcases hj with rfl|rfl
      · exact hq
      · simp only [List.length_append] at hp ⊢
        omega)
    refine ⟨(hs++ts)++[g],n+((gs++hs)++ts).length,by simpa [List.append_assoc] using hV,by simp,?_⟩
    intro x hx
    have hraw : (run ((gs++hs)++ts) x).getD p false = (run (gs++hs) x).getD p false := by
      rw [run_app]
      exact run_stable _ _ _ (by rwa [run_len,hx])
    have happ : gs ++ ((hs++ts)++[g]) = ((gs++hs)++ts)++[g] := by simp [List.append_assoc]
    rw [happ,← hx,appended_wire]
    simp only [g,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false]
    rw [hraw,he x hx,he' x hx]

theorem realize (n : Nat) (T F : Finset (List Bool))
    (hl : ∀ x ∈ T, x.length = n) (hf : ∀ y ∈ F, y.length = n)
    (hs : ∀ x ∈ T, ∀ y ∈ F, ¬LeWord x y) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack n C ∧ C.output < n+C.size ∧
      (∀ x ∈ T, C.eval x = true) ∧ (∀ y ∈ F, C.eval y = false) := by
  let lits (x : List Bool) := (List.range n).filter (fun i => x.getD i false)
  let terms := T.toList.map lits
  have ht : ∀ l ∈ terms, ∀ i ∈ l, i < n := by
    intro l hl i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mp (List.mem_of_mem_filter hi)
  have hnil : valid n [] := ⟨by simp [Monotone2], by simp [ReadsBack]⟩
  obtain ⟨gs,p,hV,hp,he⟩ := or_terms n terms ht [] hnil
  let C : Circuit := ⟨gs,p⟩
  have eval (y : List Bool) (hy : y.length = n) :
      C.eval y = true ↔ ∃ x ∈ T, LeWord x y := by
    change (run gs y).getD p false = true ↔ _
    have hh := he y hy
    rw [List.nil_append] at hh
    rw [hh]
    simp only [terms,List.any_map,List.any_eq_true,Function.comp_apply,Finset.mem_toList]
    apply exists_congr
    intro x
    refine and_congr_right fun hx => ?_
    simp only [lits,List.all_eq_true,List.mem_filter,List.mem_range]
    refine ⟨fun h i hi => ?_,fun h i hi => h i hi.2⟩
    have hi' : i < n := by
      by_contra hn
      have hd := get_empty x false (i:=i) (by rw [hl _ hx]; omega)
      rw [hd] at hi
      contradiction
    exact h _ ⟨hi',hi⟩
  exact ⟨C,hV.1,hV.2,hp,fun x hx => (eval _ (hl x hx)).mpr ⟨x,hx,fun _ he => he⟩,
    fun y hy => Bool.eq_false_iff.mpr (fun ht => by
      obtain ⟨x,hx,hle⟩ := (eval _ (hf _ hy)).mp ht
      exact hs x hx y hy hle)⟩

noncomputable def mask {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) : List Bool :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  List.ofFn fun i : Fin k => x i && decide (i ∈ S)

theorem mask_len {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) : (mask S x).length = k := by
  simp [mask]

theorem mask_bit {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) (i : Fin k) :
    (mask S x).getD i.val false = true ↔ i ∈ S ∧ x i = true := by
  rw [List.getD_eq_getElem _ _ (by simpa only [mask_len] using i.isLt)]
  simp [mask,and_comm]

theorem mask_le {k : Nat} (S : Finset (Fin k)) (x y : Fin k → Bool) :
    LeWord (mask S x) (mask S y) ↔ ∀ i ∈ S, x i = true → y i = true := by
  constructor
  · intro h i hi hx
    exact ((mask_bit S y i).mp (h i ((mask_bit S x i).mpr ⟨hi,hx⟩))).2
  · intro h i hx
    have hi : i < k := by
      by_contra hn
      rw [get_empty _ _ (by rw [mask_len]; omega)] at hx
      contradiction
    let j : Fin k := ⟨i,hi⟩
    have hj := (mask_bit S x j).mp hx
    exact (mask_bit S y j).mpr ⟨hj.1,h j hj.1 hj.2⟩

def conflict {k : Nat} (D : Finset (Fin k → Bool)) (f : (Fin k → Bool) → Bool)
    (P : Finset (Fin k)) (x y : Fin k → Bool) :=
  x ∈ D ∧ y ∈ D ∧ f x = true ∧ f y = false ∧ ∀ i ∈ P, x i = true → y i = true

theorem solve {k : Nat} (D : Finset (Fin k → Bool)) (f : (Fin k → Bool) → Bool)
    (P N : Finset (Fin k)) :
    (∃ H M : Circuit, Monotone2 H ∧ Monotone2 M ∧ ReadsBack k H ∧
      ReadsBack (k+1) M ∧ H.output < k+H.size ∧ M.output < k+1+M.size ∧
      ∀ x ∈ D, M.eval (mask P x ++ [!(H.eval (mask N x))]) = f x) ↔
    ∀ x y z w, conflict D f P x y → conflict D f P z w →
      ∃ i ∈ N, y i = true ∧ z i = false := by
  classical
  constructor
  · rintro ⟨H,M,hH,hM,_,_,_,_,he⟩
    let r (x : Fin k → Bool) := H.eval (mask N x)
    have hconf (x y : Fin k → Bool) (h : conflict D f P x y) : r x = false ∧ r y = true := by
      obtain ⟨hx,hy,ht,hf,hp⟩ := h
      have nle : ¬ ((!(r x)) = true → (!(r y)) = true) := by
        intro hb
        have ho := snoc_order (by simp [mask_len]) ((mask_le _ _ _).mpr hp) hb
        have ht' := he x hx |>.trans ht
        have hy' := eval_order hM (by simp [mask_len]) ho ht'
        rw [he y hy,hf] at hy'
        contradiction
      cases hx' : r x <;> cases hy' : r y <;> simp_all
    intro x y z w h₁ h₂
    by_contra! hc
    have hle : LeWord (mask N y) (mask N z) := (mask_le _ _ _).mpr (fun i hi hiy => by
      have hn := hc i hi hiy
      cases hz : z i <;> simp_all)
    have he₁ := eval_order hH (by simp [mask_len]) hle (hconf x y h₁).2
    rw [show H.eval (mask N z) = false from (hconf z w h₂).1] at he₁
    contradiction
  · intro hyp
    let T := (D.filter (fun y => ∃ x, conflict D f P x y)).image (mask N)
    let F := (D.filter (fun x => ∃ y, conflict D f P x y)).image (mask N)
    obtain ⟨H,hH,hHback,hHout,hT,hF⟩ := realize k T F
      (by intro t ht; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht; exact mask_len _ _)
      (by intro t ht; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht; exact mask_len _ _) (by
        intro t ht z hz hle
        obtain ⟨y,hy,hyEq⟩ := Finset.mem_image.mp ht
        obtain ⟨z',hz',hzEq⟩ := Finset.mem_image.mp hz
        rw [← hyEq,← hzEq] at hle
        obtain ⟨x,hxy⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨w,hzw⟩ := (Finset.mem_filter.mp hz').2
        obtain ⟨i,hi,hyi,hzi⟩ := hyp x y z' w hxy hzw
        exact Bool.false_ne_true (hzi.symm.trans ((mask_le _ _ _).mp hle i hi hyi)))
    let enc (x : Fin k → Bool) := mask P x ++ [!(H.eval (mask N x))]
    have hlen (x : Fin k → Bool) : (enc x).length = k+1 := by simp [enc,mask_len]
    let T' := (D.filter (fun x => f x = true)).image enc
    let F' := (D.filter (fun x => f x = false)).image enc
    obtain ⟨M,hM,hMback,hMout,hT',hF'⟩ := realize (k+1) T' F'
      (by intro t ht; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht; exact hlen _)
      (by intro t ht; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht; exact hlen _) (by
        intro a ha b hb hle
        obtain ⟨x,hx',hxEq⟩ := Finset.mem_image.mp ha
        obtain ⟨y,hy',hyEq⟩ := Finset.mem_image.mp hb
        rw [← hxEq,← hyEq] at hle
        obtain ⟨hx,hfx⟩ := Finset.mem_filter.mp hx'
        obtain ⟨hy,hfy⟩ := Finset.mem_filter.mp hy'
        have hp : ∀ i ∈ P, x i = true → y i = true := by
          intro i hi hx
          have hget (z : Fin k → Bool) : (enc z).getD i.val false = (mask P z).getD i.val false :=
            List.getD_append _ _ _ _ (by rw [mask_len]; exact i.isLt)
          have hbx := (mask_bit P x i).mpr ⟨hi,hx⟩
          have hh := hle i.val (by rw [hget]; exact hbx)
          rw [hget] at hh
          exact ((mask_bit P y i).mp hh).2
        have hc : conflict D f P x y := ⟨hx,hy,hfx,hfy,hp⟩
        have hyt : H.eval (mask N y) = true :=
          hT _ (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,x,hc⟩,rfl⟩)
        have hxf : H.eval (mask N x) = false :=
          hF _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,y,hc⟩,rfl⟩)
        have hxk (z : Fin k → Bool) : (enc z).getD k false = !(H.eval (mask N z)) := by
          unfold enc
          rw [List.getD_append_right _ _ _ _ (by simp [mask_len]),mask_len,Nat.sub_self]
          rfl
        have hh := hle k (by rw [hxk,hxf]; rfl)
        rw [hxk,hyt] at hh
        contradiction)
    refine ⟨H,M,hH,hM,hHback,hMback,hHout,hMout,fun x hx => ?_⟩
    cases hf : f x
    · exact hF' _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hf⟩,rfl⟩)
    · exact hT' _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hf⟩,rfl⟩)

end PEqualNP.Outside.L_lib_2377_aux

theorem PEqualNP.Outside.L_lib_2377 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : ℕ) (D : Finset (Fin k → Bool)) (f : (Fin k → Bool) → Bool)
    (P N : Finset (Fin k)),
  let mask := fun (S : Finset (Fin k)) (x : Fin k → Bool) =>
    List.ofFn fun i : Fin k => x i && decide (i ∈ S)
  let conflict := fun (x y : Fin k → Bool) => x ∈ D ∧ y ∈ D ∧
    f x = true ∧ f y = false ∧ (∀ i ∈ P, x i = true → y i = true)
  (∃ H M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack k H ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+1) M ∧
    H.output < k+H.size ∧ M.output < k+1+M.size ∧
    ∀ x ∈ D, M.eval (mask P x ++ [!(H.eval (mask N x))]) = f x) ↔
  ∀ x y z w, conflict x y → conflict z w → ∃ i ∈ N, y i = true ∧ z i = false := by
  intro k D f P N
  exact PEqualNP.Outside.L_lib_2377_aux.solve D f P N
