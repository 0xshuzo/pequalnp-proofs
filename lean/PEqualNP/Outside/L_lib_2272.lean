import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2272

open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x ++ [false,true])).getD w false=true →
        (C.wires (List.ofFn y ++ [false,true])).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x ++ [false,true]
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

namespace GateBridgeN

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

variable {α : Type*}

def Scheduled (n : Nat) (F : α → (Fin n → Bool) → Bool) (k nc : Nat) (S : Set α) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ notCount ⟨gs, 0⟩ = nc ∧ ReadsBack n ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem start {n : Nat} {F : α → (Fin n → Bool) → Bool}
    (input : Fin n → α) (h : ∀ i x, F (input i) x = x i) :
    Scheduled n F 0 0 (Set.range input) := by
  refine ⟨[], rfl, rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [FanInTwo]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = F (input i) x
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, h i x]

theorem restrict {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S T : Set α}
    (h : Scheduled n F k nc S) (hsub : T ⊆ S) : Scheduled n F k nc T := by
  obtain ⟨gs, hs, hnc, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hnc, hr, hf, fun a ha => hw a (hsub ha)⟩

theorem realizeDeps {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x)
    (deps : List α) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < n + k) ∧
      ∀ x : Fin n → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => F a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

def isNotGate : GateOp → Nat
  | .not => 1
  | _ => 0

theorem push {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    (h : Scheduled n F k nc S) (op : GateOp) (deps : List α) (out : α)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, F out x = op.eval (deps.map fun a => F a x)) :
    Scheduled n F (k + 1) (nc + isNotGate op) (insert out S) := by
  obtain ⟨gs, hgs, hnc, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin n → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = n + k := by
    rw [wireLength]
    simpa using congrArg (n + ·) hgs
  have hsnoc (x : Fin n → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x]
    rw [hvalues x, hval x]
  have hnc_new : notCount ⟨gs ++ [g], 0⟩ = nc + isNotGate op := by
    dsimp only [notCount] at hnc ⊢
    rw [List.filter_append, List.length_append, hnc, List.filter_cons, List.filter_nil]
    cases op <;> rfl
  refine ⟨gs ++ [g], by simp [hgs], hnc_new, ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨n + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

end GateBridgeN

namespace Build068

open PEqualNP.CircuitLowerBounds

variable {n : Nat}
abbrev Sig (n : Nat) := (Fin n → Bool) → Bool

def BuildN (A B : Set (Sig n)) (b nb : Nat) : Prop :=
  True ∧ (∀ {m mn S}, GateBridgeN.Scheduled n id m mn S → A ⊆ S →
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B))

theorem BuildN.run {A B : Set (Sig n)} {b nb m mn S} (H : BuildN A B b nb)
    (HS : GateBridgeN.Scheduled n id m mn S) (hA : A ⊆ S) :
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B) := H.2 HS hA

theorem idle {A B : Set (Sig n)} (h : B ⊆ A) : BuildN A B 0 0 := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨0, Nat.le_refl _, 0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {A B C D : Set (Sig n)} {b d nb nd : Nat}
    (H : BuildN A B b nb) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) (hn : nb ≤ nd) : BuildN C D d nd := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hC
  obtain ⟨c, hc, cn, hcn, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, cn, hcn.trans hn, GateBridgeN.restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {A B C : Set (Sig n)} {b c nb nc : Nat}
    (H : BuildN A B b nb) (J : BuildN (A ∪ B) C c nc) : BuildN A (B ∪ C) (b + c) (nb + nc) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  obtain ⟨d, hd, dn, hdn, K⟩ := H.run HS hA
  obtain ⟨e, he, en, hen, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, dn + en, Nat.add_le_add hdn hen,
    by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

theorem one {A : Set (Sig n)} (op : GateOp) (deps : List (Sig n))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig n)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) :
    BuildN A {f} 1 (GateBridgeN.isNotGate op) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨1, le_rfl, GateBridgeN.isNotGate op, le_rfl, ?_⟩
  have h := GateBridgeN.push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact GateBridgeN.restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

def ban (f g : Sig n) : Sig n := fun x => f x && g x
def bor (f g : Sig n) : Sig n := fun x => f x || g x
def bnt (f : Sig n) : Sig n := fun x => !f x

theorem andG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {ban f g} 1 0 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g) (by simp [GateOp.eval, ban])

theorem orG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {bor f g} 1 0 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g) (by simp [GateOp.eval, bor])

theorem notG {A : Set (Sig n)} {f : Sig n} (hf : f ∈ A) : BuildN A {bnt f} 1 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

theorem constG {A : Set (Sig n)} (b : Bool) : BuildN A {fun _ => b} 1 0 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) (fun _ => false) (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) (fun _ => true) (by intro; rfl)
theorem listBuild {α : Type*} {A : Set (Sig n)} (xs : List α)
    (F : α → Sig n) (c cn : Nat) (H : ∀ a ∈ xs, BuildN A {F a} c cn) :
    BuildN A {f | ∃ a ∈ xs, f = F a} (xs.length * c) (xs.length * cn) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finG {k : Nat} {A : Set (Sig n)} (F : Fin k → Sig n) (c cn : Nat)
    (H : ∀ i, BuildN A {F i} c cn) : BuildN A (Set.range F) (k * c) (k * cn) := by
  have h := listBuild (List.finRange k) F c cn (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, List.mem_finRange i, rfl⟩
end Build068

namespace Construct

open Build068 PEqualNP.CircuitLowerBounds

variable {n : Nat}

theorem step2 {A : Set (Sig n)} {f g h : Sig n} (hf : f ∈ A) (hg : g ∈ A) (hh : h ∈ A) :
    BuildN A {bor h (ban f g)} 2 0 := by
  have h1 := andG hf hg
  have h2 := orG (A := A ∪ {ban f g}) (Or.inl hh) (Or.inr rfl)
  exact relax (seq h1 h2) le_rfl (by intro z hz; exact Or.inr hz) le_rfl le_rfl

theorem rangeBuild {A : Set (Sig n)} (k : Nat) (F : Nat → Sig n) (c cn : Nat)
    (H : ∀ i < k, BuildN A {F i} c cn) :
    BuildN A {f | ∃ i < k, f = F i} (k * c) (k * cn) := by
  have h := listBuild (List.range k) F c cn (fun i hi => H i (List.mem_range.mp hi))
  rw [List.length_range] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

def T : Nat → Nat
  | 0 => 0
  | r + 1 => T r + 4 * 2 ^ r - 3

theorem T_add (r : Nat) : T r + 3 * r = 4 * (2 ^ r - 1) := by
  induction r with
  | zero => simp [T]
  | succ r ih =>
    simp only [T]
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ]
    omega

def Srt (L : Nat) (u : Nat → Sig n) (x : Fin n → Bool) : Prop :=
  ∀ i j, i ≤ j → j < L → u i x = true → u j x = true

theorem inverter : ∀ (r : Nat) (A : Set (Sig n)) (u : Nat → Sig n),
    (∀ i < 2 ^ r - 1, u i ∈ A) →
    ∃ nu : Nat → Sig n, BuildN A {f | ∃ i < 2 ^ r - 1, f = nu i} (T r) r ∧
      ∀ x, Srt (2 ^ r - 1) u x → ∀ i < 2 ^ r - 1, nu i x = !(u i x) := by
  intro r
  induction r with
  | zero =>
    intro A u _
    refine ⟨u, relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by
      rintro f ⟨i, hi, _⟩; simp at hi) le_rfl le_rfl, ?_⟩
    intro x _ i hi; simp at hi
  | succ r ih =>
    intro A u hu
    set k := 2 ^ r - 1 with hk
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hlen : 2 ^ (r + 1) - 1 = 2 * k + 1 := by rw [pow_succ]; omega
    rw [hlen] at hu ⊢
    let nm : Sig n := bnt (u k)
    have H1 : BuildN A {nm} 1 1 := notG (hu k (by omega))
    let A1 := A ∪ {nm}
    let fd : Nat → Sig n := fun i => bor (u i) (ban (u (k + 1 + i)) nm)
    have H2 : BuildN A1 {f | ∃ i < k, f = fd i} (k * 2) (k * 0) :=
      rangeBuild k fd 2 0 (fun i hi => step2 (Or.inl (hu _ (by omega))) (Or.inr rfl)
        (Or.inl (hu _ (by omega))))
    let A2 := A1 ∪ {f | ∃ i < k, f = fd i}
    obtain ⟨nf, H3, hnf⟩ := ih A2 fd (fun i hi => Or.inr ⟨i, hi, rfl⟩)
    let A3 := A2 ∪ {f | ∃ i < k, f = nf i}
    let nu : Nat → Sig n := fun i =>
      if i < k then bor (nf i) nm else if i = k then nm else ban (nf (i - k - 1)) nm
    have H4 : BuildN A3 {f | ∃ i < k, f = bor (nf i) nm} (k * 1) (k * 0) :=
      rangeBuild k _ 1 0 (fun i hi => orG (Or.inr ⟨i, hi, rfl⟩) (Or.inl (Or.inl (Or.inr rfl))))
    have H5 : BuildN A3 {f | ∃ i < k, f = ban (nf i) nm} (k * 1) (k * 0) :=
      rangeBuild k _ 1 0 (fun i hi => andG (Or.inr ⟨i, hi, rfl⟩) (Or.inl (Or.inl (Or.inr rfl))))
    have H45 := seq H4 (relax H5 (C := A3 ∪ {f | ∃ i < k, f = bor (nf i) nm})
      Set.subset_union_left le_rfl le_rfl le_rfl)
    have Hall := seq (seq (seq H1 H2) (relax H3 (C := A ∪ ({nm} ∪ {f | ∃ i < k, f = fd i}))
      (fun z hz => by simp only [A1, A2, Set.mem_union] at hz ⊢; tauto) le_rfl le_rfl le_rfl))
      (relax H45 (C := A ∪ ({nm} ∪ {f | ∃ i < k, f = fd i} ∪ {f | ∃ i < k, f = nf i}))
      (fun z hz => by simp only [A1, A2, A3, Set.mem_union] at hz ⊢; tauto) le_rfl le_rfl le_rfl)
    refine ⟨nu, relax Hall le_rfl ?_ ?_ ?_, ?_⟩
    · rintro f ⟨i, hi, rfl⟩
      simp only [nu]
      split_ifs with h1 h2
      · exact Or.inr (Or.inl ⟨i, h1, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr ⟨i - k - 1, by omega, rfl⟩)
    · simp only [T]; omega
    · omega
    · intro x hs i hi
      have hsk : ∀ j, j < 2 * k + 1 → k ≤ j → u k x = true → u j x = true :=
        fun j hj hkj h => hs k j hkj hj h
      cases hmid : u k x
      ·
        have hlow : ∀ j < k, u j x = false := by
          intro j hj
          cases hj' : u j x
          · rfl
          · have := hs j k (by omega) (by omega) hj'; rw [hmid] at this; exact this.symm
        have hnmx : nm x = true := by simp [nm, bnt, hmid]
        have hfd : ∀ j < k, fd j x = u (k + 1 + j) x := by
          intro j hj; simp [fd, bor, ban, hnmx, hlow j hj]
        have hsrt : Srt k fd x := by
          intro a b hab hb ha
          rw [hfd a (by omega)] at ha; rw [hfd b hb]
          exact hs _ _ (by omega) (by omega) ha
        have hnf' := hnf x hsrt
        simp only [nu]
        split_ifs with h1 h2
        · simp [bor, hnmx, hlow i h1]
        · subst h2; simp [nm, bnt]
        · simp only [ban, hnmx, Bool.and_true]
          rw [hnf' _ (by omega), hfd _ (by omega)]
          congr 3; omega
      · have hnmx : nm x = false := by simp [nm, bnt, hmid]
        have hfd : ∀ j < k, fd j x = u j x := by
          intro j hj; simp [fd, bor, ban, hnmx]
        have hsrt : Srt k fd x := by
          intro a b hab hb ha
          rw [hfd a (by omega)] at ha; rw [hfd b hb]
          exact hs _ _ hab (by omega) ha
        have hnf' := hnf x hsrt
        simp only [nu]
        split_ifs with h1 h2
        · simp only [bor, hnmx, Bool.or_false]; rw [hnf' i h1, hfd i h1]
        · subst h2; simp [nm, bnt]
        · simp only [ban, hnmx, Bool.and_false]
          rw [hsk i hi (by omega) hmid]; rfl

end Construct

namespace Construct2

open Build068 Construct PEqualNP.CircuitLowerBounds

variable {n : Nat}

def ins : List (Sig n) → Sig n → List (Sig n) × Sig n
  | [], c => ([], c)
  | l0 :: ls, c => ((ban l0 c) :: (ins ls (bor l0 c)).1, (ins ls (bor l0 c)).2)

def carriesL : List (Sig n) → Sig n → List (Sig n)
  | [], c => [c]
  | l0 :: ls, c => c :: carriesL ls (bor l0 c)

def rev : List (Sig n) → Sig n → List (Sig n) → Sig n → List (Sig n) × Sig n
  | l0 :: ls, c, nn0 :: nns, ncf =>
    (bor (rev ls (bor l0 c) nns ncf).2 (ban nn0 c) :: (rev ls (bor l0 c) nns ncf).1,
      bor (rev ls (bor l0 c) nns ncf).2 (ban nn0 l0))
  | _, _, _, ncf => ([], ncf)

theorem ins_len (l : List (Sig n)) (c : Sig n) : (ins l c).1.length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp [ins, ih]

theorem rev_len (l : List (Sig n)) (c : Sig n) (nns : List (Sig n)) (ncf : Sig n)
    (h : nns.length = l.length) : (rev l c nns ncf).1.length = l.length := by
  induction l generalizing c nns with
  | nil => cases nns <;> rfl
  | cons a l ih =>
    cases nns with
    | nil => simp at h
    | cons b nns => simp only [rev, List.length_cons]; rw [ih _ _ (by simpa using h)]

theorem ins_last_mem (l : List (Sig n)) (c : Sig n) : (ins l c).2 ∈ carriesL l c := by
  induction l generalizing c with
  | nil => simp [ins, carriesL]
  | cons a l ih => simp only [ins, carriesL]; exact List.mem_cons_of_mem _ (ih _)

theorem ins_build {A : Set (Sig n)} (l : List (Sig n)) (c : Sig n)
    (hl : ∀ f ∈ l, f ∈ A) (hc : c ∈ A) :
    BuildN A {f | f ∈ carriesL l c ∨ f ∈ (ins l c).1} (2 * l.length) 0 := by
  induction l generalizing A c with
  | nil =>
    refine relax (idle (A := A) (B := {c}) (by simpa using hc)) le_rfl ?_ le_rfl le_rfl
    intro f hf; simp [carriesL, ins] at hf; simp [hf]
  | cons a l ih =>
    have ha : a ∈ A := hl a (by simp)
    have h1 := andG ha hc
    have h2 := orG (A := A ∪ {ban a c}) (Or.inl ha) (Or.inl hc)
    have h12 := seq h1 h2
    have h3 := ih (A := A ∪ ({ban a c} ∪ {bor a c})) (c := bor a c)
      (fun f hf => Or.inl (hl f (by simp [hf]))) (Or.inr (Or.inr rfl))
    have h0 := idle (A := A) (B := {c}) (by simpa using hc)
    have hall := seq h0 (relax (seq h12 h3) (C := A ∪ {c}) Set.subset_union_left le_rfl le_rfl le_rfl)
    refine relax hall le_rfl ?_ ?_ le_rfl
    · intro f hf
      simp only [carriesL, ins, List.mem_cons, Set.mem_setOf_eq] at hf
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
      rcases hf with (rfl | hf) | (rfl | hf)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hf))
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hf))
    · simp only [List.length_cons]; omega

end Construct2

namespace Construct2

open Build068 Construct PEqualNP.CircuitLowerBounds

variable {n : Nat}

theorem rev_build {A : Set (Sig n)} (l : List (Sig n)) (c : Sig n) (nns : List (Sig n))
    (ncf : Sig n) (hl : ∀ f ∈ l, f ∈ A) (hcar : ∀ f ∈ carriesL l c, f ∈ A)
    (hnns : ∀ f ∈ nns, f ∈ A) (hncf : ncf ∈ A) (hlen : nns.length = l.length) :
    BuildN A {f | f ∈ (rev l c nns ncf).1 ∨ f = (rev l c nns ncf).2} (4 * l.length) 0 := by
  induction l generalizing c nns with
  | nil =>
    refine relax (idle (A := A) (B := {ncf}) (by simpa using hncf)) le_rfl ?_ le_rfl le_rfl
    intro f hf
    cases nns <;> simp [rev] at hf <;> simp [hf]
  | cons a l ih =>
    cases nns with
    | nil => simp at hlen
    | cons b nns =>
      have hc : c ∈ A := hcar c (by simp [carriesL])
      have ha : a ∈ A := hl a (by simp)
      have hb : b ∈ A := hnns b (by simp)
      have H1 := ih (bor a c) nns (fun f hf => hl f (by simp [hf]))
        (fun f hf => hcar f (by simp [carriesL, hf])) (fun f hf => hnns f (by simp [hf]))
        (by simpa using hlen)
      set R := rev l (bor a c) nns ncf with hR
      let RS := {f | f ∈ R.1 ∨ f = R.2}
      have H2 := step2 (A := A ∪ RS) (f := b) (g := c) (h := R.2) (Or.inl hb) (Or.inl hc)
        (Or.inr (Or.inr rfl))
      have H3 := step2 (A := A ∪ RS ∪ {bor R.2 (ban b c)}) (f := b) (g := a) (h := R.2)
        (Or.inl (Or.inl hb)) (Or.inl (Or.inl ha)) (Or.inl (Or.inr (Or.inr rfl)))
      have H := seq H1 (relax (seq H2 H3) (C := A ∪ RS) le_rfl le_rfl le_rfl le_rfl)
      refine relax H le_rfl ?_ ?_ le_rfl
      · intro f hf
        simp only [rev, ← hR, List.mem_cons, Set.mem_setOf_eq] at hf
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, RS]
        rcases hf with (rfl | hf) | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl hf)
        · exact Or.inr (Or.inr rfl)
      · simp only [List.length_cons]; omega

theorem ins_last (l : List (Sig n)) (c : Sig n) (x : Fin n → Bool) :
    (ins l c).2 x = (c x || l.any (fun f => f x)) := by
  induction l generalizing c with
  | nil => simp [ins]
  | cons a l ih =>
    simp only [ins, ih, bor, List.any_cons]
    cases a x <;> cases c x <;> simp

theorem ins_count (l : List (Sig n)) (c : Sig n) (x : Fin n → Bool) :
    (((ins l c).1 ++ [(ins l c).2]).map (fun f => f x)).count false =
      (l.map (fun f => f x)).count false + (if c x then 0 else 1) := by
  induction l generalizing c with
  | nil => cases h : c x <;> simp [ins, h]
  | cons a l ih =>
    have := ih (bor a c)
    simp only [ins, List.cons_append, List.map_cons, List.count_cons] at this ⊢
    rw [this]
    cases ha : a x <;> cases hc : c x <;> simp [ban, bor, ha, hc] <;> omega

theorem ins_allTrue (l : List (Sig n)) (c : Sig n) (x : Fin n → Bool)
    (hl : ∀ f ∈ l, f x = true) (hc : c x = true) :
    ∀ y ∈ ((ins l c).1 ++ [(ins l c).2]).map (fun f => f x), y = true := by
  induction l generalizing c with
  | nil => simp [ins, hc]
  | cons a l ih =>
    have ha : a x = true := hl a (by simp)
    intro y hy
    simp only [ins, List.cons_append, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp [ban, ha, hc]
    · exact ih (bor a c) (fun f hf => hl f (by simp [hf])) (by simp [bor, ha]) y hy

theorem ins_sorted (l : List (Sig n)) (c : Sig n) (x : Fin n → Bool)
    (hl : (l.map (fun f => f x)).Pairwise (· ≤ ·)) :
    (((ins l c).1 ++ [(ins l c).2]).map (fun f => f x)).Pairwise (· ≤ ·) := by
  induction l generalizing c with
  | nil => simp [ins]
  | cons a l ih =>
    simp only [List.map_cons, List.pairwise_cons] at hl
    simp only [ins, List.cons_append, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (bor a c) hl.2⟩
    intro y hy
    cases hac : ban a c x
    · exact Bool.false_le _
    · simp only [ban, Bool.and_eq_true] at hac
      have hlt : ∀ f ∈ l, f x = true := by
        intro f hf
        have := hl.1 (f x) (List.mem_map_of_mem hf)
        rw [hac.1] at this
        revert this; cases f x <;> simp
      rw [ins_allTrue l (bor a c) x hlt (by simp [bor, hac.1]) y hy]

theorem rev_eval (l : List (Sig n)) (c : Sig n) (nns : List (Sig n)) (ncf : Sig n)
    (x : Fin n → Bool)
    (hn : nns.map (fun f => f x) = ((ins l c).1.map (fun f => f x)).map not)
    (hf : ncf x = !((ins l c).2 x)) :
    (rev l c nns ncf).1.map (fun f => f x) = (l.map (fun f => f x)).map not ∧
      (rev l c nns ncf).2 x = !(c x) := by
  induction l generalizing c nns with
  | nil =>
    cases nns with
    | nil => simp [rev]; simpa [ins] using hf
    | cons b nns => simp [ins] at hn
  | cons a l ih =>
    cases nns with
    | nil => simp [ins] at hn
    | cons b nns =>
      simp only [ins, List.map_cons, List.cons.injEq] at hn
      obtain ⟨hb, hn'⟩ := hn
      obtain ⟨h1, h2⟩ := ih (bor a c) nns hn' (by simpa [ins] using hf)
      simp only [rev, List.map_cons, h1, List.cons.injEq, and_true]
      simp only [bor, ban, h2, hb]
      cases a x <;> cases c x <;> simp

end Construct2

namespace Construct3

open Build068 Construct Construct2 PEqualNP.CircuitLowerBounds

variable {n : Nat} (inp : Nat → Sig n)

def restC (m : Nat) (j : Nat) (x : Fin n → Bool) : Nat :=
  ((Finset.Ico j m).filter (fun i => inp i x = false)).card

def costC (m b r j : Nat) : Nat := 6 * ∑ i ∈ Finset.Ico j m, min i b + T r

theorem restC_succ (m j : Nat) (x : Fin n → Bool) (hj : j < m) :
    restC inp m j x = restC inp m (j + 1) x + (if inp j x = false then 1 else 0) := by
  unfold restC
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hj, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem bool_le_true {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha; revert h; cases b <;> simp

theorem rest_build (m b r : Nat) (hb : b < 2 ^ r) (hbm : b ≤ m) :
    ∀ d j, j + d = m → ∀ (A : Set (Sig n)) (L : List (Sig n)), L.length = min j b →
      (∀ f ∈ L, f ∈ A) → (∀ i < m + 2, inp i ∈ A) →
      ∃ (NL : List (Sig n)) (NX : Nat → Sig n), NL.length = L.length ∧
        BuildN A {f | f ∈ NL ∨ ∃ i, j ≤ i ∧ i < m ∧ f = NX i} (costC m b r j) r ∧
        ∀ x, inp (m + 1) x = true → inp m x = false →
          (L.map (fun f => f x)).Pairwise (· ≤ ·) →
          (L.map (fun f => f x)).count false + restC inp m j x ≤ b →
          NL.map (fun f => f x) = (L.map (fun f => f x)).map not ∧
          ∀ i, j ≤ i → i < m → NX i x = !(inp i x) := by
  intro d
  induction d with
  | zero =>
    intro j hj A L hL hLA hinp
    have hjm : j = m := by omega
    subst hjm
    have hLb : L.length = b := by rw [hL]; omega
    let u : Nat → Sig n := fun i => L.getD i (inp (j + 1))
    have hu : ∀ i < 2 ^ r - 1, u i ∈ A := by
      intro i _
      by_cases hi : i < L.length
      · simp only [u, List.getD_eq_getElem _ _ hi]; exact hLA _ (List.getElem_mem hi)
      · simp only [u]; rw [List.getD_eq_default _ _ (show L.length ≤ i by omega)]; exact hinp _ (by omega)
    obtain ⟨nu, H, hnu⟩ := inverter r A u hu
    refine ⟨(List.range L.length).map nu, fun _ => inp 0, by simp, ?_, ?_⟩
    · refine relax H le_rfl ?_ ?_ le_rfl
      · rintro f (hf | ⟨i, hi1, hi2, _⟩)
        · simp only [List.mem_map, List.mem_range] at hf
          obtain ⟨i, hi, rfl⟩ := hf
          exact ⟨i, by omega, rfl⟩
        · omega
      · simp [costC]
    · intro x hT _ hsort _
      have hsrt : Srt (2 ^ r - 1) u x := by
        intro i k hik hk hui
        by_cases hkl : k < L.length
        · have hil : i < L.length := by omega
          simp only [u, List.getD_eq_getElem _ _ hkl]
          simp only [u, List.getD_eq_getElem _ _ hil] at hui
          rcases Nat.lt_or_eq_of_le hik with hlt | heq
          · have := List.pairwise_iff_getElem.mp hsort i k (by simpa using hil)
              (by simpa using hkl) hlt
            simp only [List.getElem_map] at this
            exact bool_le_true this hui
          · subst heq; exact hui
        · simp only [u]; rw [List.getD_eq_default _ _ (show L.length ≤ k by omega)]; exact hT
      refine ⟨?_, fun i hi1 hi2 => by omega⟩
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range] at hk1
      rw [hnu x hsrt k (by omega)]
      simp only [u, List.getD_eq_getElem _ _ hk1]
  | succ d ih =>
    intro j hj A L hL hLA hinp
    have hjm : j < m := by omega
    set c := inp j with hc
    set P := ins L c with hP
    set L' := if L.length < b then P.1 ++ [P.2] else P.1 with hL'def
    have hP1len : P.1.length = L.length := ins_len L c
    have hL' : L'.length = min (j + 1) b := by
      rw [hL'def]; split_ifs with h
      · simp [hP1len]; omega
      · rw [hP1len]; omega
    have H1 := ins_build L c hLA (hinp j (by omega))
    set I1 := {f | f ∈ carriesL L c ∨ f ∈ P.1} with hI1
    have hL'A : ∀ f ∈ L', f ∈ A ∪ I1 := by
      intro f hf
      rw [hL'def] at hf
      split_ifs at hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact Or.inr (Or.inr hf)
        · rw [List.mem_singleton] at hf; subst hf; exact Or.inr (Or.inl (ins_last_mem L c))
      · exact Or.inr (Or.inr hf)
    obtain ⟨NL', NX', hlen', H2, hcor'⟩ :=
      ih (j + 1) (by omega) (A ∪ I1) L' hL' hL'A (fun i hi => Or.inl (hinp i hi))
    set B2 := {f | f ∈ NL' ∨ ∃ i, j + 1 ≤ i ∧ i < m ∧ f = NX' i} with hB2
    set nns := NL'.take L.length with hnns
    set ncf := if L.length < b then NL'.getD L.length (inp m) else inp m with hncf
    have hnnslen : nns.length = L.length := by
      rw [hnns, List.length_take, hlen', hL']; omega
    have H3 := rev_build (A := A ∪ (I1 ∪ B2)) L c nns ncf
      (fun f hf => Or.inl (hLA f hf)) (fun f hf => Or.inr (Or.inl (Or.inl hf)))
      (fun f hf => Or.inr (Or.inr (Or.inl (List.mem_of_mem_take hf))))
      (by
        rw [hncf]; split_ifs with h
        · by_cases hl : L.length < NL'.length
          · rw [List.getD_eq_getElem _ _ hl]
            exact Or.inr (Or.inr (Or.inl (List.getElem_mem hl)))
          · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (hinp m (by omega))
        · exact Or.inl (hinp m (by omega)))
      hnnslen
    set R := rev L c nns ncf with hR
    have Hall := seq (seq H1 H2) H3
    refine ⟨R.1, fun i => if i = j then R.2 else NX' i, rev_len L c nns ncf hnnslen,
      relax Hall le_rfl ?_ ?_ (by omega), ?_⟩
    · rintro f (hf | ⟨i, hi1, hi2, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · by_cases hij : i = j
        · simp only [hij, if_true]; exact Or.inr (Or.inr rfl)
        · simp only [hij, if_false]
          exact Or.inl (Or.inr (Or.inr ⟨i, by omega, hi2, rfl⟩))
    · unfold costC
      rw [Finset.sum_eq_sum_Ico_succ_bot hjm]
      rw [hL]; omega
    · intro x hT hF hsort hcount
      have hrs := restC_succ inp m j x hjm
      rw [← hc] at hrs
      have hcnt := ins_count L c x
      have hsrt := ins_sorted L c x hsort
      have hlast := ins_last L c x
      rw [← hP] at hcnt hsrt hlast
      have hmapP : ((P.1 ++ [P.2]).map (fun f => f x)) =
          P.1.map (fun f => f x) ++ [P.2 x] := by simp

      have hdisc : ¬ L.length < b → P.2 x = true := by
        intro hnb
        rw [hlast]
        by_contra hcon
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false] at hcon
        have hall : (L.map (fun f => f x)).count false = L.length := by
          have : (L.map (fun f => f x)).count false = (L.map (fun f => f x)).length :=
            List.count_eq_length.mpr (by
            intro y hy
            simp only [List.mem_map] at hy
            obtain ⟨f, hf, rfl⟩ := hy
            simpa using (hcon.2 f hf).symm)
          simpa using this
        rw [hall, hrs, hcon.1] at hcount
        simp only [if_true] at hcount
        omega
      have hsort' : (L'.map (fun f => f x)).Pairwise (· ≤ ·) := by
        rw [hL'def]; split_ifs
        · exact hsrt
        · rw [hmapP] at hsrt; exact (List.pairwise_append.mp hsrt).1
      have hcount' : (L'.map (fun f => f x)).count false + restC inp m (j + 1) x ≤ b := by
        rw [hL'def]; split_ifs with h
        · rw [hcnt]; rw [hrs] at hcount
          cases hcx : c x <;> simp only [hcx, Bool.false_eq_true, if_true, if_false] at hcount ⊢ <;>
            omega
        · rw [hmapP, List.count_append] at hcnt
          have h2 := hdisc h
          rw [h2] at hcnt
          simp only [List.count_singleton, Bool.true_beq, Bool.false_eq_true,
            if_false, add_zero] at hcnt
          rw [hcnt]; rw [hrs] at hcount
          cases hcx : c x <;> simp only [hcx, Bool.false_eq_true, if_true, if_false] at hcount ⊢ <;>
            omega
      obtain ⟨hNL', hNX'⟩ := hcor' x hT hF hsort' hcount'
      have hnnsv : nns.map (fun f => f x) = (P.1.map (fun f => f x)).map not := by
        rw [hnns, List.map_take, hNL', hL'def]
        split_ifs
        · simp only [List.map_append]
          rw [List.take_append_of_le_length (by simp [hP1len])]
          rw [List.take_of_length_le (by simp [hP1len])]
        · rw [List.take_of_length_le (by simp [hP1len])]
      have hncfv : ncf x = !(P.2 x) := by
        rw [hncf]; split_ifs with h
        · have hl : L.length < NL'.length := by rw [hlen', hL']; omega
          rw [List.getD_eq_getElem _ _ hl]
          have e := congrArg (fun l => l[L.length]?) hNL'
          simp only [List.getElem?_map, List.getElem?_eq_getElem hl] at e
          have hl2 : L.length < L'.length := by rw [hL']; omega
          rw [List.getElem?_eq_getElem hl2] at e
          simp only [Option.map_some, Option.some.injEq] at e
          rw [e]
          congr 1
          have e2 : L'[L.length]? = some P.2 := by
            rw [hL'def, if_pos h, List.getElem?_append_right (by simp [hP1len])]
            simp [hP1len]
          rw [List.getElem?_eq_getElem hl2] at e2
          rw [Option.some.injEq] at e2
          rw [e2]
        · rw [hdisc h]; exact hF
      obtain ⟨hR1, hR2⟩ := rev_eval L c nns ncf x hnnsv hncfv
      refine ⟨hR1, ?_⟩
      intro i hi1 hi2
      by_cases hij : i = j
      · subst hij; simp only [if_true]; exact hR2
      · simp only [hij, if_false]; exact hNX' i (by omega) hi2

end Construct3

open Build068

theorem gather {n : Nat} {I : Type} [Fintype I] (A : Set (Sig n)) (f : I → Sig n)
    (b : Nat) (hf : ∀ i, BuildN A {f i} b 0) :
    BuildN A (Set.range f) (Fintype.card I * b) 0 := by
  let e := (Fintype.equivFin I).symm
  have H := finG (fun j => f (e j)) b 0 (fun j => hf (e j))
  exact relax H le_rfl (by rintro _ ⟨i,rfl⟩; exact ⟨e.symm i,by simp⟩) le_rfl (by simp)

theorem reduceG {n : Nat} {I : Type} (all : Bool) (A : Set (Sig n)) (f : I → Sig n)
    (l : List I) (hf : ∀ i ∈ l, f i ∈ A) :
    BuildN A {fun x => if all then l.all (fun i => f i x) else l.any (fun i => f i x)}
      (l.length+1) 0 := by
  induction l with
  | nil => simpa using constG (A := A) all
  | cons i l ih =>
    have H := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    have hi := hf i List.mem_cons_self
    cases all
    · simp only [Bool.false_eq_true,ite_false] at H ⊢
      exact relax (seq H (orG (Or.inl hi) (Or.inr rfl))) le_rfl
        (by rintro _ rfl; exact Or.inr rfl) (by simp) le_rfl
    · simp only [ite_true] at H ⊢
      exact relax (seq H (andG (Or.inl hi) (Or.inr rfl))) le_rfl
        (by rintro _ rfl; exact Or.inr rfl) (by simp) le_rfl

theorem invertSet {n m r : Nat} (A : Set (Sig n)) (f : Fin m → Sig n)
    (hf : ∀ i, f i ∈ A) (h : m < 2^r) :
    BuildN A (Set.range (fun i => bnt (f i))) (6*m*m+8*(m+1)+2) r := by
  classical
  let q := Nat.find (show ∃ j : Nat, m < 2^j from ⟨r,h⟩)
  have hq : m < 2^q := Nat.find_spec (show ∃ j : Nat, m < 2^j from ⟨r,h⟩)
  have qr : q ≤ r := Nat.find_min' (show ∃ j : Nat, m < 2^j from ⟨r,h⟩) h
  have cap : 2^q ≤ 2*(m+1) := by
    cases eq : q with
    | zero => simp; omega
    | succ j =>
      have hsmall := Nat.find_min (show ∃ j : Nat, m < 2^j from ⟨r,h⟩)
        (show j < q by omega)
      rw [pow_succ]; omega
  let inp (i : Nat) : Sig n := if hi : i < m then f ⟨i,hi⟩ else fun _ => decide (i=m+1)
  let F : Sig n := fun _ => false
  let T : Sig n := fun _ => true
  have H := seq (constG (A:=A) false) (constG (A:=A ∪ {F}) true)
  obtain ⟨_,NX,_,J,cor⟩ := Construct3.rest_build inp m m q hq le_rfl m 0 (by omega)
    (A ∪ ({F} ∪ {T})) [] (by simp) (by simp) (by
      intro i hi
      by_cases hm : i < m
      · exact Or.inl (by simpa [inp,hm] using hf ⟨i,hm⟩)
      · by_cases e : i=m+1
        · exact Or.inr (Or.inr (by simp [inp,hm,e,T]))
        · exact Or.inr (Or.inl (by simp [inp,hm,e,F])))
  apply relax (seq H J) le_rfl _ _ (by omega)
  · rintro _ ⟨i,rfl⟩
    refine Or.inr (Or.inr ⟨i,by omega,i.isLt,?_⟩)
    funext x
    have arg : Construct3.restC inp m 0 x ≤ m := by
      exact (Finset.card_filter_le ..).trans (by simp)
    have e := (cor x (by simp [inp]) (by simp [inp]) (by simp) (by simpa using arg)).2
      i.val (Nat.zero_le _) i.isLt
    simpa [bnt,inp,i.isLt] using e.symm
  · have ht := Construct.T_add q
    have sum : ∑ i ∈ Finset.Ico 0 m, min i m ≤ m*m :=
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.Ico 0 m) => min_le_right i m)).trans
        (by simp)
    unfold Construct3.costC
    rw [Nat.mul_assoc]
    omega

def keep {b : Nat} (w : Nat) (x : Finset (Fin b)) := x.filter
  (fun j => ∀ z ∈ x, j.val / w ≤ z.val / w)

theorem keep_spec {b w : Nat} (hw : 0 < w) {x : Finset (Fin b)} (hx : x.Nonempty) :
    (keep w x).Nonempty ∧ (keep w x).card ≤ w := by
  let j := x.min' hx
  have hj : j ∈ keep w x := Finset.mem_filter.mpr
    ⟨x.min'_mem hx,fun z hz => Nat.div_le_div_right (x.min'_le _ hz)⟩
  refine ⟨⟨j,hj⟩,?_⟩
  have bound := Finset.card_le_card_of_injOn (fun z : Fin b => z.val % w)
    (s:=keep w x) (t:=Finset.range w)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hw)) (by
      intro u hu v hv eq
      obtain ⟨um,ul⟩ := Finset.mem_filter.mp hu
      obtain ⟨vm,vl⟩ := Finset.mem_filter.mp hv
      have div := le_antisymm (ul v vm) (vl u um)
      apply Fin.ext
      have h := Nat.mod_add_div u.val w
      change u.val % w = v.val % w at eq
      rw [eq,div] at h
      exact h.symm.trans (Nat.mod_add_div ..))
  simpa using bound

theorem pack {k w : Nat} {a : Fin k → Nat} (s : (i : Fin k) → Finset (Fin (a i)))
    (hne : ∀ i, (s i).Nonempty) (hc : ∀ i, (s i).card ≤ w) (hw : 0 < w) :
    ∃ W : Finset ((i : Fin k) → Fin (a i)), W.Nonempty ∧ W.card ≤ w ∧
      (∀ t ∈ W, ∀ i, t i ∈ s i) ∧
      ∀ i z, z ∈ s i → ∃ t ∈ W, t i = z := by
  classical
  let e i := Fintype.equivFin ↥(s i)
  have pos i : 0 < Fintype.card ↥(s i) := by simpa using Finset.card_pos.mpr (hne i)
  let col (j : Fin w) (i : Fin k) := ((e i).symm ⟨j.val % _, Nat.mod_lt _ (pos i)⟩).val
  refine ⟨Finset.univ.image col,⟨col ⟨0,hw⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro t ht i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact ((e i).symm _).property
  · intro i z hz
    let q := e i ⟨z,hz⟩
    let j : Fin w := ⟨q.val,q.isLt.trans_le (by simpa using hc i)⟩
    exact ⟨col j,Finset.mem_image_of_mem _ (Finset.mem_univ _),by
      have eq : (⟨j.val % _, Nat.mod_lt _ (pos i)⟩ : Fin (Fintype.card ↥(s i))) = q :=
        Fin.ext (Nat.mod_eq_of_lt q.isLt)
      change ((e i).symm _).val = z
      rw [eq]; exact congrArg Subtype.val ((e i).symm_apply_apply _)⟩

theorem peel {k w : Nat} {a : Fin k → Nat} (hw : 0 < w)
    (rank : ((i : Fin k) → Finset (Fin (a i))) → Nat)
    (step : ∀ x : (i : Fin k) → Finset (Fin (a i)), (∀ i, (x i).Nonempty) →
      ∀ j, w < (x j).card →
      ∃ y : (i : Fin k) → Finset (Fin (a i)),
        (∀ i, (y i).Nonempty) ∧ (∀ i, i ≠ j → y i = x i) ∧
        (x j).card ≤ (y j).card + w ∧ rank y < rank x)
    (x : (i : Fin k) → Finset (Fin (a i))) (hx : ∀ i, (x i).Nonempty) :
    ∑ i, ((x i).card - 1) / w ≤ rank x := by
  classical
  by_cases small : ∀ i, (x i).card ≤ w
  · have zero (i) : ((x i).card - 1) / w = 0 :=
      Nat.div_eq_of_lt (by have := small i; omega)
    simp [zero]
  · obtain ⟨j,hj⟩ := not_forall.mp small
    obtain ⟨y,hy,heq,hcard,hlt⟩ := step x hx j (by omega)
    have ih := peel hw rank step y hy
    have pos := Finset.card_pos.mpr (hy j)
    have h : ((x j).card - 1) / w ≤ ((y j).card - 1) / w + 1 := by
      rw [← Nat.add_div_right _ hw]
      exact Nat.div_le_div_right (by omega)
    have same : ∑ i ∈ Finset.univ.erase j, ((x i).card - 1) / w =
        ∑ i ∈ Finset.univ.erase j, ((y i).card - 1) / w :=
      Finset.sum_congr rfl fun i hi => by rw [heq i (Finset.ne_of_mem_erase hi)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at ih ⊢
    omega
termination_by rank x

end PEqualNP.Outside.L_lib_2272

open PEqualNP.Outside.L_lib_2272 PEqualNP.Outside.L_lib_2272.Build068

theorem PEqualNP.Outside.L_lib_2272 : (∀ (k : Nat) (a : Fin k → Nat) (w r : Nat), 0 < k → (∀ i, 0 < a i) → 0 < w →
  let P := (i : Fin k) × Fin (a i)
  let D := (i : Fin k) → Fin (a i)
  let M := (i : Fin k) → Finset (Fin (a i))
  let N := Fintype.card P
  let d := Finset.univ.sum (fun i => (a i - 1) / w)
  ∀ idx : Fin N ≃ P,
    let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+2) C ∧
      C.output < N+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
      ∃ tap : P → Fin (N+2+C.size), ∀ x : M,
        let wires := List.ofFn (fun j : Fin N => decide ((idx j).2 ∈ x (idx j).1)) ++ [false,true]
        let live := Finset.univ.filter (fun t : D => ∀ i, t i ∈ x i)
        (C.eval wires = true ↔ live.Nonempty) ∧
        ∃ W : Finset D, W ⊆ live ∧ W.card ≤ w ∧ (W.Nonempty ↔ live.Nonempty) ∧
          ∀ p : P, ((C.wires wires).getD (tap p).val false = true ↔ ∃ t ∈ W, t p.1 = p.2)
    ((∃ C, works C) ↔ d < 2^r) ∧
      (d < 2^r → ∃ C, works C ∧ C.size ≤ 32*(N+1)^2)) := by
  intro k a w r hk ha hw P D M N d idx works
  classical
  suffices upper : d < 2^r → ∃ C, works C ∧ C.size ≤ 32*(N+1)^2 by
    refine ⟨⟨?_, fun h => (upper h).imp fun _ t => t.1⟩, upper⟩
    rintro ⟨C,fan,_,_,hn,tap,hwork⟩
    let bits (x : M) (j : Fin N) := decide ((idx j).2 ∈ x (idx j).1)
    obtain ⟨rank,hmono,hcap,hsame⟩ := PEqualNP.Outside.L_lib_2272.circuit_rank (n := N) C fan
    let top : M := fun _ => Finset.univ
    have peel := PEqualNP.Outside.L_lib_2272.peel hw (fun x => rank (bits x)) ?_ top ?_
    · have h := hcap (bits top)
      have bound : d ≤ rank (bits top) := by simpa [d,top] using peel
      exact (bound.trans_lt h).trans_le (Nat.pow_le_pow_right (by decide) hn)
    · intro x hx j large
      let live (u : M) := Finset.univ.filter (fun t : D => ∀ i, t i ∈ u i)
      have nonempty (u : M) (hu : ∀ i, (u i).Nonempty) : (live u).Nonempty :=
        ⟨fun i => (hu i).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (hu i).choose_spec⟩⟩
      obtain ⟨W,hW,hcard,_,ht⟩ := (hwork x).2
      let used := W.image (fun t => t j)
      have small : used.card ≤ w := Finset.card_image_le.trans hcard
      let y : M := Function.update x j (x j \ used)
      have yj : y j = x j \ used := Function.update_self ..
      have yi : ∀ i, i ≠ j → y i = x i := fun i h => Function.update_of_ne h ..
      have card : (x j).card ≤ (y j).card + used.card := by
        rw [yj]
        have h := Finset.le_card_sdiff used (x j)
        omega
      have hy : ∀ i, (y i).Nonempty := by
        intro i
        by_cases h : i = j
        · subst i; apply Finset.card_pos.mp; omega
        · rw [yi i h]; exact hx i
      have sub : ∀ i, y i ⊆ x i := by
        intro i
        by_cases h : i = j
        · subst i; rw [yj]; exact Finset.sdiff_subset
        · rw [yi i h]
      have le : bits y ≤ bits x := by
        intro i
        apply Bool.le_iff_imp.mpr
        simp only [bits, decide_eq_true_eq]
        exact fun h => sub (idx i).1 h
      refine ⟨y,hy,yi,by omega,lt_of_le_of_ne (hmono le) ?_⟩
      intro eq
      obtain ⟨V,hV,_,hv,ht'⟩ := (hwork y).2
      obtain ⟨t,htV⟩ := hv.mpr (nonempty y hy)
      let p : P := ⟨j,t j⟩
      have on := (ht' p).mpr ⟨t,htV,rfl⟩
      obtain ⟨u,hu,e⟩ := (ht p).mp (hsame _ _ le eq (tap p).val on)
      have tin : t j ∈ x j \ used := yj ▸ (Finset.mem_filter.mp (hV htV)).2 j
      exact (Finset.mem_sdiff.mp tin).2 (Finset.mem_image.mpr ⟨u,hu,e⟩)
    · intro i; exact ⟨⟨0,ha i⟩,Finset.mem_univ _⟩
  intro room
  let Q := (i : Fin k) × Fin ((a i - 1) / w)
  have cardQ : Fintype.card Q = d := by simp [Q,d]
  let e : Fin d ≃ Q := (Fintype.equivFinOfCardEq cardQ).symm
  have nsum : N = ∑ i, a i := by simp [N,P]
  have ai (i : Fin k) : a i ≤ N := nsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  have kn : k ≤ N := by
    rw [nsum]
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => 1) (g:=a) (fun i _ => ha i))
  have dn : d ≤ N := by
    rw [nsum]
    exact Finset.sum_le_sum fun i _ => (Nat.div_le_self ..).trans (Nat.sub_le ..)
  let S := Sig (N+2)
  let raw (p : P) : S := fun x => x (Fin.castAdd 2 (idx.symm p))
  let A : Set S := Set.range (fun i : Fin (N+2) => (fun x => x i : S))
  have rawA (p) : raw p ∈ A := ⟨_,rfl⟩
  let row (i : Fin k) : S := fun x => (List.finRange (a i)).any (fun z => raw ⟨i,z⟩ x)
  let prefList (c : Q) := (List.finRange (a c.1)).filter (fun z => decide (z.val/w ≤ c.2.val))
  let pre (l : Fin d) : S := fun x => (prefList (e l)).any (fun z => raw ⟨(e l).1,z⟩ x)
  let alive : S := fun x => (List.finRange k).all (fun i => row i x)
  have Hr : BuildN A (Set.range row) (k*(N+1)) 0 := by
    have b := gather A row (N+1) (fun i => relax
      (reduceG false A (fun z => raw ⟨i,z⟩) (List.finRange _) (fun z _ => rawA _))
      le_rfl (by exact le_rfl) (by simp; exact ai i) le_rfl)
    simpa using b
  have Ha := reduceG true (A ∪ Set.range row) row (List.finRange k)
    (fun i _ => Or.inr ⟨i,rfl⟩)
  change BuildN _ {alive} _ _ at Ha
  let B := A ∪ (Set.range row ∪ {alive})
  have Hp := gather B pre (N+1) (fun l => relax
    (reduceG false B (fun z => raw ⟨(e l).1,z⟩) (prefList (e l)) (fun z _ => Or.inl (rawA _)))
    le_rfl (by exact le_rfl) (by
      have len := List.length_filter_le (fun z : Fin (a (e l).1) => decide (z.val/w ≤ (e l).2.val))
        (List.finRange _)
      simp only [List.length_finRange] at len
      have := ai (e l).1
      change (prefList (e l)).length+1 ≤ N+1
      exact Nat.add_le_add_right (len.trans this) _) le_rfl)
  let B' := A ∪ ((Set.range row ∪ {alive}) ∪ Set.range pre)
  have Hi := invertSet B' pre (fun l => Or.inr (Or.inr ⟨l,rfl⟩)) room
  have H := seq (seq (seq Hr Ha) Hp) Hi
  let B'' := A ∪ (((Set.range row ∪ {alive}) ∪ Set.range pre) ∪ Set.range (fun i => bnt (pre i)))
  have liveB : alive ∈ B'' := Or.inr (Or.inl (Or.inl (Or.inr rfl)))
  let cut (p : P) (h : p.2.val/w ≠ 0) : Q := ⟨p.1,⟨p.2.val/w-1,by
    have bound : p.2.val/w ≤ (a p.1-1)/w := Nat.div_le_div_right (by have := p.2.isLt; omega)
    exact (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans_le bound⟩⟩
  let base (p : P) := ban alive (raw p)
  let report (p : P) := if h : p.2.val/w = 0 then base p
    else ban (base p) (bnt (pre (e.symm (cut p h))))
  have Ht := gather B'' report 2 (fun p => by
    have b := andG liveB (Or.inl (rawA p))
    by_cases h : p.2.val/w = 0
    · exact relax b le_rfl (by simp only [report,dif_pos h]; exact le_rfl) (by decide) le_rfl
    · have c := andG (A:=B'' ∪ {base p}) (f:=base p) (Or.inr rfl)
        (g:=bnt (pre (e.symm (cut p h)))) (Or.inl (Or.inr (Or.inr ⟨_,rfl⟩)))
      exact relax (seq b c) le_rfl (by simp only [report,dif_neg h]; exact Set.subset_union_right)
        (by decide) le_rfl)
  have start : GateBridgeN.Scheduled (N+2) id 0 0 A := GateBridgeN.start _ (fun _ _ => rfl)
  obtain ⟨cost,hcost,neg,hneg,gs,hsize,hnot,back,fan,wire⟩ := (seq H Ht).run start le_rfl
  obtain ⟨out,hout,houtval⟩ := wire alive (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  have taps (p : P) := wire (report p) (Or.inr (Or.inr ⟨p,rfl⟩))
  choose t ht htv using taps
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs,out⟩
  have size : C.size = cost := by simpa [C,PEqualNP.CircuitLowerBounds.Circuit.size] using hsize
  refine ⟨C,⟨fan,back,by simpa [C,size] using hout,by change PEqualNP.NotBracket.notCount ⟨gs,0⟩ ≤ r; omega,
    fun p => ⟨t p,by simpa [size] using ht p⟩,?_⟩,?_⟩
  · intro x
    let bit (j : Fin N) := decide ((idx j).2 ∈ x (idx j).1)
    let u := Fin.append bit (fun i : Fin 2 => decide (i.val = 1))
    have wires : List.ofFn u = List.ofFn bit ++ [false,true] := by
      rw [List.ofFn_fin_append]; rfl
    have rval (p : P) : raw p u = true ↔ p.2 ∈ x p.1 := by
      simp [raw,u,bit]
      exact Iff.of_eq (congrArg (fun z : P => z.2 ∈ x z.1) (idx.apply_symm_apply p))
    have aval : alive u = true ↔ ∀ i, (x i).Nonempty := by
      simp [alive,row,List.all_eq_true,List.any_eq_true,rval,Finset.Nonempty]
    let live := Finset.univ.filter (fun t : D => ∀ i, t i ∈ x i)
    have liveEq : live.Nonempty ↔ ∀ i, (x i).Nonempty :=
      ⟨fun ⟨v,hv⟩ i => ⟨v i,(Finset.mem_filter.mp hv).2 i⟩,
       fun h => ⟨fun i => (h i).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (h i).choose_spec⟩⟩⟩
    have rep (p : P) : report p u = true ↔ alive u = true ∧ p.2 ∈ keep w (x p.1) := by
      by_cases h : p.2.val/w = 0
      · simp only [report,dif_pos h,base,ban,Bool.and_eq_true,rval,keep,Finset.mem_filter,h,
          Nat.zero_le,implies_true,and_true]
      · have cp : pre (e.symm (cut p h)) u = true ↔
            ∃ z ∈ x p.1, z.val/w ≤ p.2.val/w-1 := by
          let pred (c : Q) := (prefList c).any (fun z => raw ⟨c.1,z⟩ u)
          change pred (e (e.symm (cut p h))) = true ↔ _
          rw [e.apply_symm_apply]
          simp only [pred,prefList,cut,List.any_eq_true,List.mem_filter,List.mem_finRange,
            true_and,decide_eq_true_eq,rval]
          exact exists_congr fun z => and_comm
        simp only [report,dif_neg h,ban,base,bnt,Bool.and_eq_true,Bool.not_eq_true',
          rval,keep,Finset.mem_filter,← Bool.not_eq_true,cp]
        constructor
        · rintro ⟨⟨al,mem⟩,no⟩
          refine ⟨al,mem,fun z hz => ?_⟩
          by_contra! lt
          exact no ⟨z,hz,by omega⟩
        · rintro ⟨al,mem,minimal⟩
          refine ⟨⟨al,mem⟩,?_⟩
          rintro ⟨z,hz,lt⟩
          exact (not_lt_of_ge (minimal z hz))
            (lt.trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one))
    change (C.eval (List.ofFn bit ++ [false,true]) = true ↔ live.Nonempty) ∧ _
    rw [← wires]
    constructor
    · change ((PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires _).getD out false = true ↔ _
      rw [houtval u]; exact aval.trans liveEq.symm
    · by_cases al : live.Nonempty
      · have ne := liveEq.mp al
        obtain ⟨W,hW,hc,hm,hs⟩ := pack (fun i => keep w (x i))
          (fun i => (keep_spec hw (ne i)).1) (fun i => (keep_spec hw (ne i)).2) hw
        refine ⟨W,fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i => (Finset.mem_filter.mp (hm v hv i)).1⟩,hc,iff_of_true hW al,fun p => ?_⟩
        change ((PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires _).getD (t p) false = true ↔ _
        rw [htv p u,show id (report p) u = report p u from rfl,rep]
        constructor
        · exact fun h => hs _ _ h.2
        · rintro ⟨v,hv,e⟩
          exact ⟨aval.mpr ne,e ▸ hm v hv p.1⟩
      · refine ⟨∅,Finset.empty_subset _,by simp,iff_of_false (by simp) al,fun p => ?_⟩
        change ((PEqualNP.CircuitLowerBounds.Circuit.mk gs 0).wires _).getD (t p) false = true ↔ _
        rw [htv p u]
        simpa [rep,show alive u ≠ true from fun h => al (liveEq.mpr (aval.mp h))]
  · rw [size]
    simp only [List.length_finRange,Fintype.card_fin] at hcost
    have dd : d*d ≤ N*N := Nat.mul_le_mul dn dn
    have kd : k*(N+1) ≤ N*(N+1) := Nat.mul_le_mul_right _ kn
    have nd : d*(N+1) ≤ N*(N+1) := Nat.mul_le_mul_right _ dn
    change cost ≤ k*(N+1)+(k+1)+d*(N+1)+(6*d*d+8*(d+1)+2)+N*2 at hcost
    nlinarith
