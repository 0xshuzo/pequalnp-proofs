import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_42698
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

private def inp (x : Fin 256) := (List.ofFn (fun j : Fin 8 => x.val.testBit j.val)) ++ [false,true]
private def covers (x : Fin 256) : Prop :=
  ∀ i j : Fin 8, i < j → (134067336 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true →
  x.val.testBit i.val = true ∨ x.val.testBit j.val = true
private def exceptional (x : Fin 256) : Bool := x == 254 || x == 247 || x == 223
private theorem testRows : ∀ x : Fin 256, exceptional x = true →
    covers x ∧ covers 255 ∧ (∀ i : Fin 8, x.val.testBit i.val = true → (255 : Nat).testBit i.val = true) ∧
    (xor (x.val.testBit 0) (x.val.testBit 5) = true ∨ xor (x.val.testBit 5) (x.val.testBit 3) = true) := by
  unfold exceptional covers
  decide +kernel

private theorem changed {C : Circuit} (fan : PEqualNP.MetaComplexity.FanInTwo C) {p q : Nat}
    (good : ∀ x : Fin 256, covers x →
        (C.wires (inp x)).getD p false = xor (x.val.testBit 0) (x.val.testBit 5) ∧
        (C.wires (inp x)).getD q false = xor (x.val.testBit 5) (x.val.testBit 3))
    {x : Fin 256} (hx : exceptional x = true) : code C.gates (inp x) ≠ code C.gates (inp 255) := by
  intro same
  obtain ⟨cx,ct,ord,flip⟩ := testRows x hx
  have mono := output_order (gs := C.gates) (fun g hg => (fan g hg).1)
    (input_order (x := fun i : Fin 8 => x.val.testBit i.val) (y := fun i : Fin 8 => (255 : Nat).testBit i.val) ord) same
  change ordered (C.wires (inp x)) (C.wires (inp 255)) at mono
  have gx := good x cx
  have gt := good 255 ct
  have tp : (C.wires (inp 255)).getD p false = false := gt.1
  have tq : (C.wires (inp 255)).getD q false = false := gt.2
  rcases flip with hf | hf
  · exact Bool.noConfusion (tp.symm.trans (mono.2 p (gx.1.trans hf)))
  · exact Bool.noConfusion (tq.symm.trans (mono.2 q (gx.2.trans hf)))

private theorem mono_prefix {gs : List Gate} (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    ∀ w, code gs w = [] := by
  induction gs with
  | nil => intro; rfl
  | cons g gs ih =>
    intro w
    have rest : ∀ z ∈ gs, z.op = .and ∨ z.op = .or := fun z hz => ops z (List.mem_cons_of_mem _ hz)
    rcases ops g List.mem_cons_self with h|h <;> simp [code,h,ih rest]

private theorem code_append (pre tail : List Gate) (w : List Bool) :
    code (pre ++ tail) w = code pre w ++ code tail (run pre w) := by
  induction pre generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have h := ih (tick w g)
    cases ht : g.op <;> simp [code,ht,run,tick] at h ⊢ <;> exact h

private def signal (pre : List Gate) (g : Gate) (w : List Bool) :=
  g.op.eval (g.inputs.map fun i => (run pre w).getD i false)

private theorem single_code {pre tail : List Gate} {g : Gate} (hn : g.op = .not)
    (hp : ∀ z ∈ pre, z.op = .and ∨ z.op = .or) (ht : ∀ z ∈ tail, z.op = .and ∨ z.op = .or)
    (w : List Bool) : code (pre ++ g :: tail) w = [signal pre g w] := by
  simp [code_append,mono_prefix hp,code,hn,mono_prefix ht,signal]

private theorem signal_antitone {pre : List Gate} {g : Gate} (hn : g.op = .not)
    (hp : ∀ z ∈ pre, z.op = .and ∨ z.op = .or)
    {w u : List Bool} (hwu : ordered w u) : signal pre g u = true → signal pre g w = true := by
  have ord := output_order (gs := pre) (fun z hz => (hp z hz).elim Or.inl (Or.inr ∘ Or.inl))
     hwu (by rw [mono_prefix hp,mono_prefix hp])
  cases hi : g.inputs with
  | nil => simp [signal,hn,hi,GateOp.eval]
  | cons j tail =>
    intro yes
    cases h : (run pre w).getD j false with
    | false => simp [signal,hn,hi,GateOp.eval]; exact h
    | true =>
      have high := ord.2 j h
      simp [signal,hn,hi,GateOp.eval] at yes
      exact False.elim (Bool.noConfusion (yes.symm.trans high))

theorem single_inverter_high_on_missing_marks {C : Circuit} (fan : PEqualNP.MetaComplexity.FanInTwo C)
    {p q : Nat} (good : ∀ x : Fin 256, covers x →
        (C.wires (inp x)).getD p false = xor (x.val.testBit 0) (x.val.testBit 5) ∧
        (C.wires (inp x)).getD q false = xor (x.val.testBit 5) (x.val.testBit 3))
    {pre tail : List Gate} {g : Gate} (hc : C.gates = pre ++ g :: tail) (hn : g.op = .not)
    (hp : ∀ z ∈ pre, z.op = .and ∨ z.op = .or) (ht : ∀ z ∈ tail, z.op = .and ∨ z.op = .or) :
    signal pre g (inp 255) = false ∧
    ∀ x : Fin 256, (x.val.testBit 0 = false ∨ x.val.testBit 3 = false ∨ x.val.testBit 5 = false) →
      signal pre g (inp x) = true := by
  have distinct (x : Fin 256) (hx : exceptional x = true) :
      signal pre g (inp x) ≠ signal pre g (inp 255) := by
    have h := changed fan good hx
    rw [hc,single_code hn hp ht,single_code hn hp ht] at h
    exact fun e => h (congrArg (fun b => [b]) e)
  have top (x : Fin 256) (hx : exceptional x = true) : signal pre g (inp 255) = true → signal pre g (inp x) = true :=
    signal_antitone hn hp (input_order (testRows x hx).2.2.1)
  have hmax : signal pre g (inp 255) = false := by
    cases h : signal pre g (inp 255) with
    | false => rfl
    | true => exact False.elim (distinct 254 (by decide) ((top 254 (by decide) h).trans h.symm))
  refine ⟨hmax, ?_⟩
  let near (x : Fin 256) : Fin 256 := if x.val.testBit 0 = false then 254 else if x.val.testBit 3 = false then 247 else 223
  have nearer : ∀ x : Fin 256, (x.val.testBit 0 = false ∨ x.val.testBit 3 = false ∨ x.val.testBit 5 = false) →
      exceptional (near x) = true ∧ ∀ i : Fin 8, x.val.testBit i.val = true → (near x).val.testBit i.val = true := by
    dsimp only [near,exceptional]
    decide +kernel
  intro x hx
  let z := near x
  obtain ⟨hz,le⟩ := nearer x hx
  apply signal_antitone hn hp (input_order le)
  change signal pre g (inp z) = true
  cases hh : signal pre g (inp z) with
  | true => rfl
  | false => exact False.elim (distinct z hz (hh.trans hmax.symm))
def miss42698 (x : Fin 256) : Prop := x.val.testBit 0 = false ∨ x.val.testBit 3 = false ∨ x.val.testBit 5 = false
def le42698 (x y : Fin 256) : Prop :=
  ∀ i : Fin 8, x.val.testBit i.val = true → y.val.testBit i.val = true
def forced42698 (x : Fin 256) : Prop := le42698 235 x ∨ le42698 249 x
def tap42698 (x : Fin 256) (t : Bool) : Bool × Bool :=
  let shared := t && x.val.testBit 6 && x.val.testBit 7
  (shared && x.val.testBit 3, shared && x.val.testBit 0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem calibrated42698 : ∀ (x : Fin 256) (v : Bool), covers x →
    (miss42698 x → v=true) → (forced42698 x → v=false) →
    tap42698 x v = (xor (x.val.testBit 0) (x.val.testBit 5), xor (x.val.testBit 5) (x.val.testBit 3)) := by
  unfold covers miss42698 forced42698 le42698 tap42698
  decide +kernel

theorem physicalProfile42698 {C : Circuit} (fan : PEqualNP.MetaComplexity.FanInTwo C)
    {p q : Nat} (good : ∀ x : Fin 256, covers x →
        (C.wires (inp x)).getD p false = xor (x.val.testBit 0) (x.val.testBit 5) ∧
        (C.wires (inp x)).getD q false = xor (x.val.testBit 5) (x.val.testBit 3))
    {pre tail : List Gate} {g : Gate} (hc : C.gates = pre ++ g :: tail) (hn : g.op = .not)
    (hp : ∀ z ∈ pre, z.op = .and ∨ z.op = .or) (ht : ∀ z ∈ tail, z.op = .and ∨ z.op = .or) :
    (∀ x, miss42698 x → signal pre g (inp x)=true) ∧
    (∀ x, forced42698 x → signal pre g (inp x)=false) ∧
    ∀ x, covers x → tap42698 x (signal pre g (inp x)) =
      (xor (x.val.testBit 0) (x.val.testBit 5),xor (x.val.testBit 5) (x.val.testBit 3)) := by
  have high := (single_inverter_high_on_missing_marks fan good hc hn hp ht).2
  have changeAt (u v : Fin 256) (cu : covers u) (cv : covers v) (ord : le42698 u v)
      (pu : xor (u.val.testBit 0) (u.val.testBit 5)=true)
      (pv : xor (v.val.testBit 0) (v.val.testBit 5)=false)
      (mu : miss42698 u) : signal pre g (inp v)=false := by
    cases h : signal pre g (inp v) with
    | false => rfl
    | true =>
      exfalso
      have same : code C.gates (inp u) = code C.gates (inp v) := by
        rw [hc,single_code hn hp ht,single_code hn hp ht,high u mu,h]
      have mono := output_order (gs:=C.gates) (fun z hmem => (fan z hmem).1)
        (input_order (x:=fun i : Fin 8=>u.val.testBit i.val) (y:=fun i : Fin 8=>v.val.testBit i.val) ord) same
      change ordered (C.wires (inp u)) (C.wires (inp v)) at mono
      exact Bool.noConfusion (((good v cv).1.trans pv).symm.trans (mono.2 p ((good u cu).1.trans pu)))
  have a : signal pre g (inp 235)=false :=
    changeAt 234 235 (by unfold covers; decide) (by unfold covers; decide)
      (by unfold le42698; decide) (by decide) (by decide) (by unfold miss42698; decide)
  have b : signal pre g (inp 249)=false :=
    changeAt 248 249 (by unfold covers; decide) (by unfold covers; decide)
      (by unfold le42698; decide) (by decide) (by decide) (by unfold miss42698; decide)
  have low (x : Fin 256) (hf : forced42698 x) : signal pre g (inp x)=false := by
    cases hx : signal pre g (inp x) with
    | false => rfl
    | true =>
      rcases hf with ha|hb
      · exact False.elim (Bool.noConfusion (a.symm.trans (signal_antitone hn hp (input_order ha) hx)))
      · exact False.elim (Bool.noConfusion (b.symm.trans (signal_antitone hn hp (input_order hb) hx)))
  exact ⟨high,low,fun x cx=>calibrated42698 x _ cx (high x) (low x)⟩
end PEqualNP.Outside.L_meta_42698
