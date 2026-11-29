import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_162

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


abbrev W := BitVec 16
def ops (x y : W) : List W := [x &&& y, x ||| y]

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 16 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 16) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 16) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 16, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 16 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))


def goals : Finset W := {855, 64680}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (855 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 855 = A (samp k).1 (samp k).2 ∧
    bit k 64680 = !(A (samp k).1 (samp k).2) := by decide +kernel

private theorem finish (w : List W) (av : Finset W) (hw : represents av w) (out : ℕ)
    (z : W) (hz : z ≠ 0) (hz' : z ≠ BitVec.allOnes 16)
    (he : ∀ k, (w.map (bit k)).getD out false = bit k z) : z ∈ av := by
  have hval : w.getD out 0 = z := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [read_bit, bit] using he ⟨i, hi⟩
  have hr := read_wire w out
  rw [hval] at hr
  rcases hr with h | hm
  · exact False.elim (hz h)
  · exact ((hw z hm).resolve_left hz).resolve_left hz'

private theorem compile (gs : List Gate) (out : W → ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ z ∈ goals, ∀ k, (gs.foldl step (w.map (bit k))).getD (out z) false = bit k z) :
    build basicOps goals gs.length av := by
  induction gs generalizing w av with
  | nil =>
    intro z hz
    exact finish w av hw (out z) z (fun eq => (by decide : (0 : W) ∉ goals) (eq ▸ hz))
      (fun eq => (by decide : BitVec.allOnes 16 ∉ goals) (eq ▸ hz)) (he z hz)
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ t ∈ goals, ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD (out t) false = bit k t := by
      intro t ht k; simpa only [List.foldl_cons, hstep] using he t ht k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all


theorem joint_live (C : Circuit) (j : ℕ) (hg : Monotone2 C)
    (hr : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    ∃ s ⊆ inputs.toFinset, live basicOps goals C.gates.length s := by
  apply compress
  apply compile C.gates (fun t => if t = 855 then C.output else j) hg inputs _
  · exact fun _ hu => .inr (.inr (List.mem_toFinset.mpr hu))
  · intro z hz k
    simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [if_pos rfl, input_rows k, (goal_rows k).1]
      exact hr (samp k).1 (samp k).2
    · rw [if_neg (by decide), input_rows k, (goal_rows k).2]
      exact hc (samp k).1 (samp k).2


abbrev Small := BitVec 4
def localOps (a b : Small) : Finset Small := ([a &&& b, a ||| b] : List Small).toFinset
abbrev allBits : Small := BitVec.allOnes 4
def constant (w : Small) : Prop := w = 0 ∨ w = allBits
instance (w : Small) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → Small) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → Small) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → Small) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset Small} {d : ℕ} (h : build localOps T d U) (hu : U ⊆ S) :
    build localOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → Small) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → Small) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → Small) {a b z : W} (hz : φ z ∈ localOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [localOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : Small) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : Small) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : Small) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : Small) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → Small) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ localOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build localOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset Small) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [localOps] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def atRow (code : Nat) (i : Fin 4) := (code >>> (4*i.val)) % 16
def proj (code : Nat) (w : W) : Small :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 4 => w.getLsbD (atRow code i))).cast List.length_ofFn
theorem proj_bit (code : Nat) (w : W) (i : Fin 4) :
    (proj code w).getLsbD i.val = w.getLsbD (atRow code i) := by
  simp only [proj,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem proj_hom (code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    proj code z∈localOps (proj code a) (proj code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  simp only [localOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rcases hz with rfl|rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
def member (bank : BitVec 16) (v : Small) := bank.getLsbD v.toNat
def put (bank : BitVec 16) (v : Small) := bank ||| ((1 : BitVec 16) <<< v.toNat)
def board (ws : List Small) : BitVec 16 := ws.foldr (fun v b => put b v) 0
theorem member_put (s : BitVec 16) (v w : Small) :
    member (put s v) w = (member s w || (v==w)) := by
  simp only [member,put,BitVec.getLsbD_or]
  congr 1
  revert v w
  decide +kernel
theorem member_board (ws : List Small) (v : Small) : member (board ws) v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [board,member]
  | cons a ws ih =>
    simp only [board,List.foldr_cons,member_put,Bool.or_eq_true,beq_iff_eq,List.mem_cons]
    change (member (board ws) v=true ∨ a=v) ↔ _
    rw [ih]; tauto
def allSmall : List Small := List.ofFn (fun i : Fin 16 => BitVec.ofNat 4 i.val)
theorem in_allSmall (w : Small) : w ∈ allSmall := by
  revert w; decide +kernel
def ready (T : List Small) (bank : BitVec 16) := T.all fun u => member bank u
def nextSmall (bank : BitVec 16) (rec : BitVec 16 → Bool) := allSmall.any fun a =>
  member bank a && allSmall.any fun b => member bank b &&
    ([a &&& b,a ||| b] : List Small).any fun z => !(member bank z) && rec (put bank z)
def smallSearch (T : List Small) : Nat → BitVec 16 → Bool
  | 0, bank => ready T bank
  | k+1, bank => ready T bank || nextSmall bank (smallSearch T k)
def extendSmall {S : Finset Small} {k n : Nat} {T : Finset Small} (h : build localOps T k S) (le : k ≤ n) :
    build localOps T n S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem first_build {T S : Finset Small} {k : Nat} (h : build localOps T (k+1) S) :
    T⊆S ∨ ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T k (insert z S) := by
  induction k with
  | zero =>
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact Or.inl hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact Or.inl tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
  | succ k ih =>
    have lift (hh : build localOps T (k+1) S) : T ⊆ S ∨
        ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T (k+1) (insert z S) := by
      rcases ih hh with h|⟨a,ha,b,hb,z,hz,hm,ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,Or.inl ht⟩
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact lift hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact lift tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
def members (s : BitVec 16) := (allSmall.filter fun w => member s w).toFinset
theorem mem_members {s : BitVec 16} {w : Small} : w ∈ members s ↔ member s w=true := by
  simp [members,in_allSmall]
theorem small_complete (T : List Small) (k : Nat) (bank : BitVec 16)
    (h : build localOps T.toFinset k (members bank)) : smallSearch T k bank=true := by
  induction k generalizing bank with
  | zero =>
    apply List.all_eq_true.mpr
    exact fun v hv => mem_members.mp (h (List.mem_toFinset.mpr hv))
  | succ k ih =>
    rcases first_build h with done|⟨a,ha,b,hb,z,hz,hn,tail⟩
    · simp only [smallSearch,Bool.or_eq_true]; left
      apply List.all_eq_true.mpr
      exact fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    · have eq : members (put bank z) = insert z (members bank) := by
        apply Finset.ext; intro t
        simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
        constructor <;> rintro (h|h)
        · right; exact h
        · left; exact h.symm
        · right; exact h.symm
        · left; exact h
      simp only [smallSearch,Bool.or_eq_true]; right
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · have hh : member bank z ≠ true := fun hx => hn (mem_members.mpr hx)
        cases e : member bank z <;> simp_all
      · apply ih; rw [eq]; exact tail


def subStock (u v : BitVec 16) : Bool := (u &&& v) == u
theorem subStock_iff (u v : BitVec 16) (h : subStock u v=true) : members u ⊆ members v := by
  have eq : u &&& v = u := beq_iff_eq.mp h
  intro t ht; apply mem_members.mpr
  have yes := mem_members.mp ht
  have hb := congrArg (fun x : BitVec 16 => x.getLsbD t.toNat) eq
  change (u &&& v).getLsbD t.toNat = u.getLsbD t.toNat at hb
  simp only [BitVec.getLsbD_and] at hb
  change u.getLsbD t.toNat=true at yes
  change v.getLsbD t.toNat=true
  rwa [yes,Bool.true_and] at hb

def below (xs : List (BitVec 16)) (s : BitVec 16) := xs.any (subStock s)
def goodFloor (T : List Small) (k : Nat) (xs : List (BitVec 16)) :=
  ∀ s, below xs s=true → ¬build localOps T.toFinset k (members s)
def nextFloor (T : List Small) (prev : List (BitVec 16)) (s : BitVec 16) : Bool :=
  !ready T s && !nextSmall s (fun n => !(below prev n))
theorem floor_step (T : List Small) (k : Nat) (curr prev : List (BitVec 16)) (old : goodFloor T k prev)
    (checks : curr.all (nextFloor T prev)=true) : goodFloor T (k+1) curr := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have hx := build_lift hs (subStock_iff _ _ sub)
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks u hu)
  rcases first_build hx with done|⟨a,ha,b,hb,z,hz,hn,ht⟩
  · have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    simpa [rr] using ok.1
  · have eq : members (put u z) = insert z (members u) := by
      apply Finset.ext; intro t
      simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
      grind
    have nope : below prev (put u z)=false := by
      apply Bool.eq_false_iff.mpr; intro hh
      exact old _ hh (eq.symm ▸ ht)
    have yes : nextSmall u (fun n => !(below prev n))=true := by
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,by simp [nope]⟩⟩
      have hh : member u z ≠ true := fun hh => hn (mem_members.mpr hh)
      cases h : member u z <;> simp_all
    simpa [yes] using ok.2
theorem floor_zero (T : List Small) (xs : List (BitVec 16)) (hh : xs.all (fun s => !(ready T s))=true) :
    goodFloor T 0 xs := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have sup := build_lift hs (subStock_iff _ _ sub)
  have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (sup (List.mem_toFinset.mpr hv))
  simpa [rr] using List.all_eq_true.mp hh u hu
def stock1_0 : List (BitVec 16) := [49151, 65533]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_0 : goodFloor ([1, 14] : List Small) 0 stock1_0 :=
  floor_zero _ _ (by decide +kernel)
def stock1_1 : List (BitVec 16) := [43775, 43967, 44975, 48059, 49149, 56797, 62965, 64981, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_1 : goodFloor ([1, 14] : List Small) 1 stock1_1 :=
  floor_step _ 0 _ _ floor1_0 (by decide +kernel)
def stock1_2 : List (BitVec 16) := [43775, 43965, 44975, 48059, 48597, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_2 : goodFloor ([1, 14] : List Small) 2 stock1_2 :=
  floor_step _ 1 _ _ floor1_1 (by decide +kernel)
def stock1_3 : List (BitVec 16) := [43413, 43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_3 : goodFloor ([1, 14] : List Small) 3 stock1_3 :=
  floor_step _ 2 _ _ floor1_2 (by decide +kernel)
def stock1_4 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_4 : goodFloor ([1, 14] : List Small) 4 stock1_4 :=
  floor_step _ 3 _ _ floor1_3 (by decide +kernel)
def stock1_5 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_5 : goodFloor ([1, 14] : List Small) 5 stock1_5 :=
  floor_step _ 4 _ _ floor1_4 (by decide +kernel)
def stock1_6 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_6 : goodFloor ([1, 14] : List Small) 6 stock1_6 :=
  floor_step _ 5 _ _ floor1_5 (by decide +kernel)
def stock1_7 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_7 : goodFloor ([1, 14] : List Small) 7 stock1_7 :=
  floor_step _ 6 _ _ floor1_6 (by decide +kernel)
def stock1_8 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_8 : goodFloor ([1, 14] : List Small) 8 stock1_8 :=
  floor_step _ 7 _ _ floor1_7 (by decide +kernel)
def stock1_9 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_9 : goodFloor ([1, 14] : List Small) 9 stock1_9 :=
  floor_step _ 8 _ _ floor1_8 (by decide +kernel)
def stock1_10 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_10 : goodFloor ([1, 14] : List Small) 10 stock1_10 :=
  floor_step _ 9 _ _ floor1_9 (by decide +kernel)
def stock1_11 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_11 : goodFloor ([1, 14] : List Small) 11 stock1_11 :=
  floor_step _ 10 _ _ floor1_10 (by decide +kernel)
def stock3_0 : List (BitVec 16) := [61439, 65527]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_0 : goodFloor ([3, 12] : List Small) 0 stock3_0 :=
  floor_zero _ _ (by decide +kernel)
def stock3_1 : List (BitVec 16) := [44799, 45039, 52991, 53231, 61431, 63475, 63477, 65395, 65397]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_1 : goodFloor ([3, 12] : List Small) 1 stock3_1 :=
  floor_step _ 0 _ _ floor3_0 (by decide +kernel)
def stock3_2 : List (BitVec 16) := [36591, 43775, 44791, 44975, 45031, 52479, 52983, 53199, 53223, 59379, 59381, 61299, 61301, 62451, 62965, 63345, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_2 : goodFloor ([3, 12] : List Small) 2 stock3_2 :=
  floor_step _ 1 _ _ floor3_1 (by decide +kernel)
def stock3_3 : List (BitVec 16) := [36583, 42739, 42741, 42979, 42981, 43775, 44659, 44661, 44899, 44901, 44975, 50931, 50933, 51171, 51173, 52479, 52851, 52853, 53091, 53093, 53199, 59249, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_3 : goodFloor ([3, 12] : List Small) 3 stock3_3 :=
  floor_step _ 2 _ _ floor3_2 (by decide +kernel)
def stock3_4 : List (BitVec 16) := [34531, 34533, 36451, 36453, 42609, 42849, 43775, 44975, 50801, 51041, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_4 : goodFloor ([3, 12] : List Small) 4 stock3_4 :=
  floor_step _ 3 _ _ floor3_3 (by decide +kernel)
def stock3_5 : List (BitVec 16) := [34401, 43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_5 : goodFloor ([3, 12] : List Small) 5 stock3_5 :=
  floor_step _ 4 _ _ floor3_4 (by decide +kernel)
def stock3_6 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_6 : goodFloor ([3, 12] : List Small) 6 stock3_6 :=
  floor_step _ 5 _ _ floor3_5 (by decide +kernel)
def stock3_7 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_7 : goodFloor ([3, 12] : List Small) 7 stock3_7 :=
  floor_step _ 6 _ _ floor3_6 (by decide +kernel)
def stock3_8 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_8 : goodFloor ([3, 12] : List Small) 8 stock3_8 :=
  floor_step _ 7 _ _ floor3_7 (by decide +kernel)
def stock3_9 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_9 : goodFloor ([3, 12] : List Small) 9 stock3_9 :=
  floor_step _ 8 _ _ floor3_8 (by decide +kernel)
def stock3_10 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_10 : goodFloor ([3, 12] : List Small) 10 stock3_10 :=
  floor_step _ 9 _ _ floor3_9 (by decide +kernel)
def stock3_11 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_11 : goodFloor ([3, 12] : List Small) 11 stock3_11 :=
  floor_step _ 10 _ _ floor3_10 (by decide +kernel)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind


def unitSep (i j : Nat) (w : W) := w.getLsbD i && !(w.getLsbD j)
theorem unitSep_gate (i j : Nat) (a b z : W) (h : z ∈ basicOps a b)
    (hd : unitSep i j z = true) : unitSep i j a = true ∨ unitSep i j b = true := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold unitSep at hd ⊢
  rcases h with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD i <;> cases a.getLsbD j <;>
    cases b.getLsbD i <;> cases b.getLsbD j <;> simp

def cover (pairs : List (Nat × Nat)) (ws : List W) : Bool :=
  pairs.all fun ij => ws.any (unitSep ij.1 ij.2)

def validPairs (T : Finset W) (pairs : List (Nat × Nat)) : Prop :=
  ∀ ij ∈ pairs, ∃ w ∈ T, unitSep ij.1 ij.2 w = true

theorem cover_live {T : Finset W} {pairs : List (Nat × Nat)} (hp : validPairs T pairs)
    {k : Nat} {ws : List W} (h : live basicOps T k ws.toFinset) : cover pairs ws = true := by
  apply List.all_eq_true.mpr
  intro ij hij
  obtain ⟨w,hw,hd⟩ := live_separates (fun v => unitSep ij.1 ij.2 v = true)
    (hp ij hij) (unitSep_gate ij.1 ij.2) h
  exact List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp hw,hd⟩

def finalBank (T ws : List W) : Bool := T.all fun w => ws.contains w

theorem finalBank_true {T ws : List W} (hd : ws.toFinset=T.toFinset) : finalBank T ws=true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.contains_iff_mem.mpr
  exact List.mem_toFinset.mp (hd.symm ▸ List.mem_toFinset.mpr hw)

def stepTest (ws : List W) (next : List W → Bool) :=
  (pairs ws).any fun (a,b,r) =>
    (ops a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept => next (z::kept)

theorem stepTest_pos {T : Finset W} {ws : List W} (hn : ws.Nodup) {k : Nat}
    (h : live basicOps T (k+1) ws.toFinset) (nd : ws.toFinset ≠ T)
    (next : List W → Bool) (ht : ∀ xs, xs.Nodup → live basicOps T k xs.toFinset → next xs=true) :
    stepTest ws next=true := by
  rcases first_live h with done|⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact False.elim (nd done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : W} (perm : ws.Perm (a::b::r)) (hs : ws.toFinset=insert a (insert b needed))
      (hz : z∈basicOps a b) : (ops a b).any (fun z => !(ws.contains z) &&
      (keepChoices a b r).any (fun kept => next (z::kept))) = true := by
    obtain ⟨kept,hk,hnd,heq⟩ := recover_kept perm hn hs
    have hneg : z ∉ ws := fun hh => hout (List.mem_toFinset.mpr hh)
    have hneg' : z ∉ kept := by
      intro hh; apply hout; rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ List.mem_toFinset.mpr hh))
    have hst : live basicOps T k (z::kept).toFinset := by simpa only [List.toFinset_cons, heq] using tail
    apply List.any_eq_true.mpr
    refine ⟨z,List.mem_toFinset.mp hz,?_⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa using hneg,List.any_eq_true.mpr ⟨kept,hk,ht _ (List.nodup_cons.mpr ⟨hneg',hnd⟩) hst⟩⟩
  apply List.any_eq_true.mpr
  rcases hm with hh|hh
  · exact ⟨(a,b,r),hh,go hp hs hz⟩
  · exact ⟨(b,a,r),hh,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (T : List W) (ps : List (Nat × Nat)) : Nat → List W → Bool
  | 0, ws => finalBank T ws
  | k+1, ws => decide (ws.length ≤ k+1+T.length) && cover ps ws && (finalBank T ws || stepTest ws (search T ps k))

theorem search_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (k : Nat) (ws : List W) (hn : ws.Nodup) (hl : live basicOps T.toFinset k ws.toFinset) :
    search T ps k ws=true := by
  induction k generalizing ws with
  | zero => exact finalBank_true hl
  | succ k ih =>
    have hc := live_card hl
    rw [List.toFinset_card_of_nodup hn] at hc
    have hs : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have hw : ws.length ≤ k+1+T.length := by omega
    simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨hw,cover_live hp hl⟩,?_⟩
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn hl done _ ih)

theorem all_start (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (ins : List W) (hn : ins.Nodup) (k : Nat)
    (h : ∃ s ⊆ ins.toFinset, live basicOps T.toFinset k s) :
    ins.sublists.any (search T ps k)=true := by
  obtain ⟨s,hsub,hl⟩ := h
  let ws := ins.filter (fun w => decide (w∈s))
  have he : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hv => ⟨List.mem_toFinset.mp (hsub hv),hv⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨ws,List.mem_sublists.mpr List.filter_sublist,search_live T ps hp k ws (hn.filter _) (he ▸ hl)⟩

def targets : List W := [855,64680]
def flags : List (Nat × Nat) :=
  ((List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)).filter
    fun ij => targets.any (unitSep ij.1 ij.2)
theorem valid_flags : validPairs targets.toFinset flags := by
  intro ij hij
  obtain ⟨_, hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,good⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,good⟩
theorem lift_live_budget {d n : Nat} {T s : Finset W} (h : live basicOps T d s) (le : d≤n) :
    live basicOps T n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem force_search {C : Circuit} {j k : Nat} (hm : Monotone2 C) (hs : C.size ≤ k)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    inputs.sublists.any (search targets flags k)=true := by
  obtain ⟨s,hu,hl⟩ := joint_live C j hm hf hc
  apply all_start targets flags valid_flags inputs (by decide) k
  exact ⟨s,hu,by simpa [goals,targets] using lift_live_budget hl hs⟩


def shape (b : Bool) : List Small := if b then [3,12] else [1,14]
def floors (b : Bool) : Nat → List (BitVec 16)
  | 0 => if b then stock3_0 else stock1_0
  | 1 => if b then stock3_1 else stock1_1
  | 2 => if b then stock3_2 else stock1_2
  | 3 => if b then stock3_3 else stock1_3
  | 4 => if b then stock3_4 else stock1_4
  | 5 => if b then stock3_5 else stock1_5
  | 6 => if b then stock3_6 else stock1_6
  | 7 => if b then stock3_7 else stock1_7
  | 8 => if b then stock3_8 else stock1_8
  | 9 => if b then stock3_9 else stock1_9
  | 10 => if b then stock3_10 else stock1_10
  | 11 => if b then stock3_11 else stock1_11
  | _ => []
theorem floors_safe (b : Bool) (k : Nat) : goodFloor (shape b) k (floors b k) := by
  by_cases lim : k ≤ 11
  · interval_cases k <;> cases b <;> first
    | exact floor1_0
    | exact floor3_0
    | exact floor1_1
    | exact floor3_1
    | exact floor1_2
    | exact floor3_2
    | exact floor1_3
    | exact floor3_3
    | exact floor1_4
    | exact floor3_4
    | exact floor1_5
    | exact floor3_5
    | exact floor1_6
    | exact floor3_6
    | exact floor1_7
    | exact floor3_7
    | exact floor1_8
    | exact floor3_8
    | exact floor1_9
    | exact floor3_9
    | exact floor1_10
    | exact floor3_10
    | exact floor1_11
    | exact floor3_11
  · have e : ∃ n, k=n+12 := ⟨k-12,by omega⟩
    obtain ⟨n,rfl⟩ := e
    intro s h; simp [floors,below] at h

def imageTargets (T : List W) (code : Nat) := (T.map (proj code)).toFinset
def gateCredit (ws : List W) (code : Nat) := mass (proj code) ws.toFinset
def projectedStock (ws : List W) (code : Nat) := board (0::allBits::ws.map (proj code))
def checkCut (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat) : Bool :=
  decide (imageTargets T code = (shape b).toFinset) &&
   (decide (k < gateCredit ws code) || below (floors b (k-gateCredit ws code)) (projectedStock ws code))
theorem checkCut_sound (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat)
    (chk : checkCut T k ws b code=true) : ¬live basicOps T.toFinset k ws.toFinset := by
  intro h
  have H := Bool.and_eq_true_iff.mp chk
  have im : T.toFinset.image (proj code) = (shape b).toFinset := by
    have eq := of_decide_eq_true H.1
    change imageTargets T code = (shape b).toFinset at eq
    rw [←eq]; ext t; simp [imageTargets]
  have nc : ∀ t∈T.toFinset, ¬constant (proj code t) := by
    intro t ht hc
    have hm : proj code t ∈ (shape b).toFinset := im ▸ Finset.mem_image_of_mem _ ht
    have nn : ∀ u ∈ (shape b).toFinset, ¬constant u := by cases b <;> decide +kernel
    exact nn _ hm hc
  obtain ⟨q,hb,le⟩ := contract_aux (proj code) (proj_hom code) nc h
  change q + gateCredit ws code ≤ k at le
  have casesCut := H.2
  rw [Bool.or_eq_true] at casesCut
  rcases casesCut with cc|bad
  · have := of_decide_eq_true cc; omega
  · apply floors_safe b _ _ bad
    apply extendSmall _ (show q ≤ k-gateCredit ws code by omega)
    rw [im] at hb
    apply build_lift hb
    intro v hv
    apply mem_members.mpr
    apply (member_board _ _).mpr
    simpa [stock] using hv

theorem blockedConst {T : Finset W} (nc : ∀ w ∈ T, w ≠ 0 ∧ w ≠ BitVec.allOnes 16)
    {k : Nat} {s : Finset W} (h : live basicOps T k s) :
    ∀ w∈s, w≠0 ∧ w≠BitVec.allOnes 16 := by
  induction k generalizing s with
  | zero => change s=T at h; exact h ▸ nc
  | succ k ih =>
    rcases h with h|⟨a,ha,b,hb,hn,z,hz,notOld,r,eq,tail⟩
    · exact ih h
    · intro w hw
      by_cases hr : w∈r
      · exact ih tail w (Finset.mem_insert_of_mem hr)
      · have hp : w=a ∨ w=b := by rw [eq] at hw; simpa [hr] using hw
        have child := ih tail z (Finset.mem_insert_self _ _)
        have za : z ≠ a := fun h => notOld (h ▸ ha)
        have zb : z ≠ b := fun h => notOld (h ▸ hb)
        simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
        have la (x : W) : BitVec.allOnes 16 &&& x=x := BitVec.allOnes_and
        have ra (x : W) : x &&& BitVec.allOnes 16=x := BitVec.and_allOnes
        have lo (x : W) : BitVec.allOnes 16 ||| x=BitVec.allOnes 16 := BitVec.allOnes_or
        have ro (x : W) : x ||| BitVec.allOnes 16=BitVec.allOnes 16 := BitVec.or_allOnes
        rcases hp with rfl|rfl <;> constructor <;> intro bad <;>
          rcases hz with hz|hz <;> rw [bad] at hz <;>
          (try simp only [la,ra,lo,ro] at hz) <;> simp_all



theorem nonconstantList (T : List W)
    (small : T.all (fun w => decide (w≠0 ∧ w≠BitVec.allOnes 16))=true) :
    ∀ w ∈ T.toFinset, w≠0 ∧ w≠BitVec.allOnes 16 := by
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp small w (List.mem_toFinset.mp hw))

def sortBank (ws : List W) := ws.insertionSort (fun a b => a.toNat ≤ b.toNat)
def bankLT : List W → List W → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | a::aa,b::bb => decide (a.toNat < b.toNat) || ((a==b) && bankLT aa bb)
inductive Cache where
  | leaf
  | node (src : List W) (tag : Nat) (left right : Cache)
def Cache.contains : Cache → List W → Bool
  | .leaf,_ => false
  | .node src _ l r,ws => if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws
def Cache.inspect (p : List W → Nat → Bool) : Cache → Bool
  | .leaf => true
  | .node src tag l r => p src tag && l.inspect p && r.inspect p
theorem Cache.sound {p : List W → Nat → Bool} {tree : Cache} (hp : tree.inspect p=true)
    (ws : List W) (hit : tree.contains ws=true) : ∃ tag,p ws tag=true := by
  induction tree with
  | leaf => simp [Cache.contains] at hit
  | node src tag l r ihL ihR =>
    simp only [Cache.inspect,Bool.and_eq_true] at hp
    change (if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws)=true at hit
    split at hit
    · rename_i eq; exact ⟨tag,eq ▸ hp.1.1⟩
    · split at hit
      · exact ihL hp.1.2 hit
      · exact ihR hp.2 hit

def knownSafe (T : List W) (k : Nat) (tree : Cache) := ∀ w, tree.contains w=true →
  w.Nodup → ¬live basicOps T.toFinset k w.toFinset

def candidate (T : List W) (flags : List (Nat × Nat)) (k : Nat) (prev : Cache) (ws : List W) :=
  decide (ws.length ≤ k+T.length) && !(ws.contains 0 || ws.contains (BitVec.allOnes 16)) &&
    cover flags ws && (if k=0 then finalBank T ws else !(prev.contains (sortBank ws)))

theorem candidate_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev : Cache)
    (old : knownSafe T k prev) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    candidate T ps k prev ws=true := by
  have cap := live_card h
  rw [List.toFinset_card_of_nodup hn] at cap
  have len := List.toFinset_card_le T
  have clip := blockedConst nc h
  have hz : (0 : W) ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).1 rfl
  have ho : BitVec.allOnes 16 ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).2 rfl
  simp only [candidate,Bool.and_eq_true]
  refine ⟨⟨⟨by exact decide_eq_true (by omega),by simp [hz,ho] <;> exact ⟨hz,ho⟩⟩,cover_live hp h⟩,?_⟩
  split
  · rename_i eq; subst k; exact finalBank_true h
  · have sort : (sortBank ws).Perm ws := List.perm_insertionSort _ _
    have eq : (sortBank ws).toFinset=ws.toFinset := by ext u; exact List.mem_toFinset.trans (sort.mem_iff.trans List.mem_toFinset.symm)
    have no : prev.contains (sortBank ws) ≠ true := fun hit => old _ hit (sort.nodup_iff.mpr hn) (eq.symm ▸ h)
    cases e : prev.contains (sortBank ws) <;> simp_all

def audit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache) (ws : List W) (tag : Nat) :=
  if tag=0 then !(finalBank T ws || stepTest ws (candidate T ps k prev))
  else checkCut T (k+1) ws (decide (65536 ≤ tag-1)) ((tag-1) % 65536)
theorem safe_layer (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (old : knownSafe T k prev)
    (ok : next.inspect (audit T ps k prev)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  by_cases eq : tag=0
  · simp only [audit,if_pos eq,Bool.not_eq_true'] at good
    have yes : (finalBank T ws || stepTest ws (candidate T ps k prev))=true := by
      rw [Bool.or_eq_true]
      by_cases done : ws.toFinset=T.toFinset
      · exact Or.inl (finalBank_true done)
      · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => candidate_live T ps hp nc k prev old hnd run))
    simp_all
  · simp only [audit,if_neg eq] at good
    exact checkCut_sound _ _ _ _ _ good h

def pairList (T : List W) (m : Nat) :=
  ((List.range m).flatMap fun i => (List.range m).map fun j => (i,j)).filter
    fun ij => T.any (unitSep ij.1 ij.2)
theorem pairList_ok (T : List W) (m : Nat) : validPairs T.toFinset (pairList T m) := by
  intro ij hij
  obtain ⟨_,hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,ok⟩

namespace Minor0
def minorT := ([65053, 482] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [316, 482, 65097, 65175] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [34, 316, 448, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 482, 65031, 65097] 0 (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 (.node [2, 32, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65031, 65497] 86323 .leaf .leaf) .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 292, 450, 65097, 65175] 86339 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 316, 480, 65031, 65097] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)))) (.node [20, 56, 146, 448, 65097, 65319] 91441 (.node [16, 56, 292, 450, 65097, 65175] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [8, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 480, 65031, 65097] 86323 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65031, 65101] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf)) (.node [32, 56, 448, 466, 65031, 65101] 86337 (.node [32, 56, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 60, 146, 480, 65031, 65097] 86339 (.node [56, 58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 130, 292, 450, 65097, 65175] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf))) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 448, 65031, 65117] 90433 .leaf .leaf) .leaf) (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 292, 482, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf)))) (.node [56, 146, 448, 65101, 65319, 65343] 86337 (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65101, 65511] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65103, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65247, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65101] 86339 .leaf .leaf)))))) (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [56, 292, 450, 65047, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65113] 86323 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 186, 448, 484, 65031, 65113] 86323 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65031, 65113] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65097, 65175, 65463] 86339 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [60, 146, 480, 65031, 65097] 86339 (.node [56, 448, 466, 65101, 65319] 86337 (.node [56, 448, 466, 65031, 65101, 65319] 86337 (.node [56, 292, 450, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [58, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 (.node [64, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [128, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf))))) (.node [186, 292, 316, 448, 65031, 65113] 86323 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 186, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65389] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65031, 65097, 65513] 86339 (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)))) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 466, 65031, 65113] 86323 (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 292, 448, 504, 65031, 65113] 86323 (.node [186, 292, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65113, 65119] 86323 (.node [186, 292, 448, 65031, 65087, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65145] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65275] 86323 (.node [186, 292, 448, 65031, 65113, 65243] 86323 (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65319] 90417 .leaf .leaf)) (.node [186, 316, 448, 65097, 65175, 65319] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf) .leaf) (.node [186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 448, 65047, 65097] 86323 (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 16, 56, 292, 448, 65031, 65481] 86323 (.node [2, 16, 56, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [2, 16, 58, 292, 448, 65031, 65097] 86323 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 16, 56, 448, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [2, 18, 56, 292, 448, 65031, 65097] 86339 (.node [2, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf)) (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 186, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 (.node [2, 56, 292, 448, 450, 65097, 65175] 86339 (.node [2, 56, 292, 316, 448, 65097, 65175] 0 (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 438, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65097, 65175] 86339 (.node [2, 56, 292, 448, 464, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65113] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65247] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf))) (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65087, 65097, 65175] 86323 (.node [2, 56, 292, 448, 65031, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [2, 56, 292, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65103, 65175] 86339 (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 .leaf .leaf) .leaf))))) (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [2, 56, 448, 484, 65031, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf))) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)))) (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf)))))) (.node [16, 186, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 58, 292, 448, 65031, 65097] 86323 (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097] 0 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65031, 65097, 65319] 86337 (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 18, 56, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 32, 186, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [16, 56, 292, 448, 506, 65031, 65097] 86323 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65497] 86323 .leaf .leaf)) (.node [16, 56, 146, 448, 484, 65031, 65113] 86323 (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [16, 56, 186, 448, 484, 65031, 65097] 86323 (.node [16, 56, 186, 292, 448, 65031, 65113] 86323 (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 56, 186, 292, 448, 65031, 65481] 86323 .leaf .leaf)) (.node [16, 56, 292, 448, 466, 65031, 65113] 86323 (.node [16, 56, 292, 448, 450, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [16, 146, 186, 448, 484, 65031, 65097] 86323 (.node [16, 128, 186, 292, 448, 65031, 65097] 86323 (.node [16, 58, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65097] 0 .leaf .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65113] 86323 (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 316, 448, 65031, 65097] 86323 (.node [16, 186, 292, 308, 448, 65031, 65097] 86323 (.node [16, 186, 256, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 186, 292, 446, 448, 65031, 65097] 86323 (.node [16, 186, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65101] 90433 (.node [16, 186, 292, 448, 65031, 65097, 65243] 86323 (.node [16, 186, 292, 448, 65031, 65087, 65097] 86323 (.node [16, 186, 292, 448, 506, 65031, 65097] 86323 (.node [16, 186, 292, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 466, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 504, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65047, 65097] 86323 (.node [16, 186, 292, 448, 65025, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65145] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65103] 86323 (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65113] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65215] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65175] 86323 .leaf .leaf) .leaf))) (.node [16, 186, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65479] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65275] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65389] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65481] 86323 .leaf .leaf) .leaf)) (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [18, 56, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 308, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 316, 448, 65031, 65481] 86339 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf))) (.node [32, 146, 186, 316, 448, 65031, 65097] 86339 (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 56, 316, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))))) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65087, 65097] 86337 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 86339 (.node [32, 146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65145] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65389] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 (.node [56, 58, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65101] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 146, 292, 308, 448, 65031, 65113] 86339 (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 464, 65031, 65113] 86323 (.node [56, 146, 292, 448, 450, 65097, 65175] 86339 (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65113] 86339 (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65215] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 (.node [56, 146, 292, 448, 65031, 65101, 65247] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65099, 65175] 86339 (.node [56, 146, 292, 448, 65063, 65097, 65175] 86339 .leaf .leaf) .leaf)))))) (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 0 (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 480, 65031, 65097] 86339 (.node [56, 146, 294, 316, 448, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf))))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097] 86339 (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 464, 65031, 65097] 86323 (.node [56, 178, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65113] 0 (.node [56, 186, 292, 448, 65031, 65097, 65247] 86339 (.node [56, 186, 292, 448, 65031, 65097, 65113] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 186, 292, 448, 65031, 65175, 65481] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 (.node [56, 186, 448, 484, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf) (.node [56, 292, 448, 450, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65175] 0 (.node [56, 292, 450, 466, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)))) (.node [146, 292, 316, 448, 65031, 65097, 65129] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65405] 86339 (.node [146, 186, 292, 308, 448, 65031, 65097] 86339 (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 186, 292, 448, 65031, 65097, 65113] 86339 (.node [146, 186, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 316, 448, 484, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 506, 65031, 65097] 86339 (.node [146, 292, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [186, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 292, 316, 480, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 .leaf .leaf) (.node [146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65097, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 448, 65031, 65097, 65145, 65175] 86339 .leaf .leaf) .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [32, 146, 316, 448, 65031, 65097] 0 (.node [4, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [2, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [2, 32, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 16, 56, 146, 292, 448, 65031, 65097] 91443 (.node [2, 8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 16, 56, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 128, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 448, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [2, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [2, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 0 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))))) (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [4, 32, 56, 146, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf)))))) (.node [16, 56, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [16, 56, 64, 146, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [8, 32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 16, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [16, 32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [16, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [16, 56, 146, 256, 292, 448, 65031, 65097] 86323 (.node [16, 56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 128, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 308, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf)))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65047, 65097] 86339 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 86323 (.node [16, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65087, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [16, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [32, 56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [16, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 64, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [32, 56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf)))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65129] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [32, 56, 146, 448, 484, 65031, 65097] 86339 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf) (.node [32, 56, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 56, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf))))))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 316, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 64, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 186, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 186, 292, 446, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 186, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 186, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 504, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65481] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 308, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 316, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65405] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 464, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf))))) (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65405] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 186, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [146, 186, 292, 316, 448, 65031, 65097] 0 (.node [56, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
def bank8 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (audit minorT minorPairs 7 bank7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ safe7 audit8
theorem lower : ¬ build basicOps minorT.toFinset 8 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 8 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 bank8 safe8 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Minor1
def minorT := ([10, 65525] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor1

namespace Minor2
def minorT := ([65035, 500] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [186, 500, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [56, 146, 484, 65031, 65099] 91186 (.node [16, 186, 484, 65031, 65097] 0 (.node [8, 146, 484, 65031, 65145] 82449 (.node [2, 56, 484, 65097, 65175] 91185 .leaf .leaf) .leaf) (.node [56, 146, 484, 65025, 65103] 82482 .leaf .leaf)) (.node [186, 292, 464, 65031, 65097] 0 (.node [56, 146, 500, 65031, 65097] 0 (.node [56, 146, 484, 65039, 65097] 82482 .leaf .leaf) .leaf) (.node [186, 308, 448, 65031, 65097] 0 .leaf .leaf)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 484, 504, 65031, 65097] 0 (.node [56, 146, 256, 484, 65031, 65097] 82482 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 484, 65031, 65097] 91186 (.node [2, 56, 292, 448, 65097, 65175] 91185 (.node [2, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 82482 .leaf .leaf)) (.node [8, 146, 292, 448, 65031, 65145] 82449 (.node [8, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 484, 65031, 65097] 0 .leaf .leaf))) (.node [56, 64, 146, 484, 65031, 65097] 82482 (.node [32, 146, 316, 448, 65031, 65097] 82482 (.node [32, 56, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 64, 146, 292, 65031, 65481] 82482 .leaf .leaf)) (.node [56, 128, 292, 466, 65031, 65097] 82482 (.node [56, 128, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 186, 484, 65031, 65097] 0 .leaf .leaf)))) (.node [56, 146, 308, 448, 65031, 65097] 0 (.node [56, 146, 292, 464, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65099] 91186 (.node [56, 146, 292, 448, 65025, 65103] 82482 .leaf .leaf) (.node [56, 146, 292, 448, 65039, 65097] 82482 .leaf .leaf)) (.node [56, 146, 292, 484, 65031, 65481] 91186 (.node [56, 146, 292, 466, 65031, 65481] 90641 .leaf .leaf) (.node [56, 146, 292, 484, 65097, 65319] 91186 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65481] 82482 (.node [56, 146, 316, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 438, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65097] 0 (.node [56, 146, 448, 484, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 484, 502, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 292, 448, 466, 65031, 65481] 82482 (.node [56, 146, 484, 65031, 65097, 65319] 0 (.node [56, 146, 484, 65031, 65097, 65103] 0 (.node [56, 146, 484, 65025, 65031, 65097] 82482 (.node [56, 146, 484, 508, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65087, 65097] 82482 .leaf .leaf)) (.node [56, 146, 484, 65031, 65097, 65175] 0 (.node [56, 146, 484, 65031, 65097, 65145] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65243] 91186 .leaf .leaf))) (.node [56, 146, 484, 65031, 65097, 65511] 0 (.node [56, 146, 484, 65031, 65097, 65479] 0 (.node [56, 146, 484, 65031, 65097, 65389] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 484, 65031, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65517] 0 .leaf .leaf) (.node [56, 146, 484, 65097, 65319] 0 .leaf .leaf)))) (.node [146, 292, 316, 484, 65031, 65097] 91186 (.node [56, 292, 466, 65031, 65481] 90641 (.node [56, 292, 466, 504, 65031, 65097] 0 (.node [56, 292, 466, 484, 65031, 65097] 91186 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65481] 90641 .leaf .leaf)) (.node [56, 466, 484, 65031, 65097] 0 (.node [56, 448, 466, 484, 65031, 65097] 82482 .leaf .leaf) (.node [146, 292, 316, 448, 65097, 65319] 82482 .leaf .leaf))) (.node [146, 316, 448, 65097, 65319] 82482 (.node [146, 316, 448, 484, 65031, 65097] 82482 (.node [146, 316, 438, 448, 65031, 65097] 0 .leaf .leaf) (.node [146, 316, 448, 65031, 65097, 65319] 82482 .leaf .leaf)) (.node [292, 316, 448, 466, 65031, 65097] 82482 (.node [146, 316, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [56, 146, 292, 448, 65031, 65087, 65097] 82482 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 91186 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 82482 (.node [32, 56, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 128, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65031, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65097] 82482 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65243] 91186 (.node [56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65389] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65479] 0 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor2

namespace Minor3
def minorT := ([65333, 202] : List W)
def minorRaw := ([65295, 240, 65297, 34, 68, 136] : List W)
def minorPairs := pairList minorT 8
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [34, 68, 136, 240, 65295, 65297] 90451 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor3

namespace Minor4
def minorT := ([10, 65525] : List W)
def minorRaw := ([65479, 56, 65481, 18, 36] : List W)
def minorPairs := pairList minorT 6
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [18, 36, 56, 65479, 65481] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor4

namespace Wide
abbrev allBits : W := BitVec.allOnes 16
def constant (w : W) : Prop := w = 0 ∨ w = allBits
instance (w : W) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → W) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → W) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → W) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset W} {d : ℕ} (h : build basicOps T d U) (hu : U ⊆ S) :
    build basicOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → W) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → W) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → W) {a b z : W} (hz : φ z ∈ basicOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : W) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : W) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : W) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : W) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → W) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ basicOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build basicOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset W) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [basicOps,ops] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rectangle (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rectangle_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rectangle m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rectangle,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem rectangle_hom (m code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    rectangle m code z ∈ basicOps (rectangle m code a) (rectangle m code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]

def rawPlus (R : List W) := 0 :: (BitVec.allOnes 16) :: R
def onceBank (R : List W) := R ++ (R.flatMap fun a => R.flatMap fun b => ops a b)
def expense (R V : List W) := V.countP fun v => !(R.contains v)
theorem makeBank (T : Finset W) (R V : List W)
    (hv : ∀ w∈V, w∈onceBank R) {U : Finset W} (hr : R.toFinset ⊆ U) (q : Nat)
    (tail : build basicOps T q (V.toFinset ∪ U)) :
    build basicOps T (q + expense R V) U := by
  induction V generalizing U with
  | nil => simpa [expense] using tail
  | cons z zs ih =>
    have cut : build basicOps T q (zs.toFinset ∪ insert z U) := by
      have eq : zs.toFinset ∪ insert z U = (z::zs).toFinset ∪ U := by
        ext w
        simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
        tauto
      rw [eq]; exact tail
    have after := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (U:=insert z U) (fun u hu => Finset.mem_insert_of_mem (hr hu)) cut
    by_cases h : z ∈ R
    · have zz := hr (List.mem_toFinset.mpr h)
      rw [Finset.insert_eq_of_mem zz] at after
      simpa [expense,List.countP_cons,h] using after
    · have got := hv z (by simp)
      simp only [onceBank,List.mem_append,List.mem_flatMap] at got
      rcases got with e|⟨a,ha,b,hb,hop⟩
      · exact False.elim (h e)
      · have ne : a ≠ b := by
          intro same; subst b
          have eq : z=a := by simpa [ops] using hop
          exact h (eq ▸ ha)
        have use : build basicOps T ((q+expense R zs)+1) U :=
          Or.inr ⟨a,hr (List.mem_toFinset.mpr ha),b,hr (List.mem_toFinset.mpr hb),ne,z,List.mem_toFinset.mpr hop,after⟩
        simpa [expense,List.countP_cons,h,Nat.add_assoc] using use

theorem baseWithoutConstants (T R : List W) (k : Nat) (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16)
    (h : build basicOps T.toFinset k (rawPlus R).toFinset) :
    build basicOps T.toFinset k R.toFinset := by
  obtain ⟨S,sub,hr⟩ := compress h
  have small : S ⊆ R.toFinset := by
    intro w hw
    have nn := blockedConst nc hr w hw
    have hm := List.mem_toFinset.mp (sub hw)
    simp only [rawPlus,List.mem_cons] at hm
    exact List.mem_toFinset.mpr ((hm.resolve_left nn.1).resolve_left nn.2)
  have bridge {d : Nat} {Z : Finset W} (run : live basicOps T.toFinset d Z) :
      build basicOps T.toFinset d Z := by
    induction d generalizing Z with
    | zero => change Z=T.toFinset at run; exact run ▸ Finset.Subset.rfl
    | succ d ih =>
      rcases run with skip|⟨a,ha,b,hb,ne,z,hz,hnc,rest,eq,tail⟩
      · exact Or.inl (ih skip)
      · refine Or.inr ⟨a,ha,b,hb,ne,z,hz,build_lift (ih tail) ?_⟩
        apply Finset.insert_subset_insert
        intro x hx; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  exact build_lift (bridge hr) small

theorem extend_budget_build {T B : Finset W} {d k : Nat} (h : build basicOps T d B) (le : d≤k) : build basicOps T k B := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def chartCheck (T A R : List W) (k p m code : Nat) (ws : List W) :=
  let V := ws.map (rectangle m code)
  let U := rawPlus R
  decide (V.length ≤ 16) && decide ((T.map (rectangle m code)).toFinset=A.toFinset) &&
    decide (k + expense U V < p + mass (rectangle m code) ws.toFinset) &&
      V.all fun v => (onceBank U).contains v

theorem chartCheck_sound (T A R : List W) (k p m code : Nat) (ws : List W)
    (hbase : ¬ build basicOps A.toFinset (p-1) R.toFinset)
    (nn : ∀ w∈A.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (h : chartCheck T A R k p m code ws=true) :
    ¬live basicOps T.toFinset k ws.toFinset := by
  intro held
  simp only [chartCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let φ := rectangle m code
  have im : T.toFinset.image φ=A.toFinset := by
    rw [←h.1.1.2]; ext w; simp [φ]
  have nc : ∀ w∈T.toFinset, ¬constant (φ w) := by
    intro w hw cw
    have n := nn _ (im ▸ Finset.mem_image_of_mem φ hw)
    exact cw.elim n.1 n.2
  obtain ⟨q,hb,le⟩ := contract_aux φ (rectangle_hom m code) nc held
  rw [im] at hb
  let V := ws.map φ
  let R' := rawPlus R
  have sub : stock φ ws.toFinset ⊆ V.toFinset ∪ R'.toFinset := by
    intro w hw; simp only [stock,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hm
    · simp [R',rawPlus]
    · simp [R',rawPlus,allBits]
    · exact Finset.mem_union_left _ (by simpa [V] using hm)
  have gen := makeBank A.toFinset R' V (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 w hw))
    (U:=R'.toFinset) (fun _ hh => hh) q (build_lift hb sub)
  have rel : q+expense R' V ≤ p-1 := by
    have hh := h.1.2
    change k + expense R' V < p + mass φ ws.toFinset at hh
    omega
  apply hbase
  apply baseWithoutConstants A R (p-1) nn
  exact extend_budget_build gen rel


end Wide

def moves (ws : List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z => if ws.contains z then [] else (keepChoices a b r).map (z::·)
theorem moves_spec (ws : List W) (next : List W → Bool) :
    stepTest ws next=true ↔ ∃ xs∈moves ws, next xs=true := by
  simp only [stepTest, moves, List.any_eq_true, List.mem_flatMap, List.mem_map, Prod.exists,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,r,hm,z,hz,hn,kept,hk,ht⟩
    refine ⟨z::kept,⟨a,b,r,hm,z,hz,?_⟩,ht⟩
    have no : ws.contains z=false := by simpa using hn
    simp only [no,Bool.false_eq_true,if_false,List.mem_map]
    exact ⟨kept,hk,rfl⟩
  · rintro ⟨xs,⟨a,b,r,hm,z,hz,hk⟩,ht⟩
    by_cases old : ws.contains z=true
    · simp only [if_pos old,List.not_mem_nil] at hk
    · have no : ws.contains z=false := Bool.eq_false_iff.mpr old
      simp only [no,Bool.false_eq_true,if_false,List.mem_map] at hk
      obtain ⟨kept,hke,rfl⟩ := hk
      exact ⟨a,b,r,hm,z,hz,by rw [no] <;> rfl,kept,hke,ht⟩

def zipReject (cut : Nat → List W → Bool) : List Nat → List (List W) → Bool
  | [], [] => true
  | h::hs,w::ws => cut h w && zipReject cut hs ws
  | _,_ => false
theorem zipReject_mem (cut : Nat → List W → Bool) {hs : List Nat} {ws : List (List W)}
    (h : zipReject cut hs ws=true) {w : List W} (hm : w∈ws) : ∃ tag,cut tag w=true := by
  induction hs generalizing ws with
  | nil => cases ws <;> simp_all [zipReject]
  | cons t ts ih =>
    cases ws with
    | nil => simp at hm
    | cons a as =>
      have ok := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with rfl|hrest
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 hrest

def nodeTest (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (tags : Nat → List Nat) (cut : Nat → List W → Bool) (ws : List W) (i : Nat) :=
  !(finalBank T ws) && zipReject cut (tags i) ((moves ws).filter (candidate T ps k prev))
theorem certifiedNode (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache)
    (old : knownSafe T k prev) (tags : Nat → List Nat) (cut : Nat → List W → Bool)
    (sound : ∀ tag ws, cut tag ws=true → ¬live basicOps T.toFinset k ws.toFinset)
    (ok : next.inspect (nodeTest T ps k prev tags cut)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨i,good⟩ := Cache.sound ok ws hit
  have checked := Bool.and_eq_true_iff.mp good
  by_cases done : ws.toFinset=T.toFinset
  · have e := finalBank_true done
    simpa [e] using checked.1
  · classical
    have yes := stepTest_pos hn h done
      (fun xs => decide (xs.Nodup ∧ live basicOps T.toFinset k xs.toFinset))
      (fun xs hh hr => decide_eq_true ⟨hh,hr⟩)
    obtain ⟨xs,hm,test⟩ := (moves_spec _ _).mp yes
    obtain ⟨hnd,hl⟩ := of_decide_eq_true test
    have could := candidate_live T ps hp nc k prev old hnd hl
    obtain ⟨tag,rr⟩ := zipReject_mem cut checked.2 (List.mem_filter.mpr ⟨hm,could⟩)
    exact sound tag xs rr hl

def cutMain : Nat → Nat → List W → Bool
  | 0, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396156772 ws
  | 1, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123184024 ws
  | 2, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68412936993 ws
  | 3, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396155680 ws
  | 4, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68156744466 ws
  | 5, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123181840 ws
  | 6, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 15363477 ws
  | 7, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 1659558 ws
  | 8, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 12228453 ws
  | 9, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 9020502 ws
  | 10, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3932346705 ws
  | 11, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 68412938085 ws
  | 12, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 311010390 ws
  | 13, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3130553940 ws
  | 14, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 63831639636 ws
  | 15, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 49184909649 ws
  | 16, k, ws => checkCut targets k ws true 21281
  | 17, k, ws => checkCut targets k ws true 21313
  | 18, k, ws => checkCut targets k ws true 21345
  | 19, k, ws => checkCut targets k ws true 30017
  | 20, k, ws => checkCut targets k ws true 21377
  | 21, k, ws => checkCut targets k ws true 21393
  | 22, k, ws => checkCut targets k ws true 21394
  | 23, k, ws => checkCut targets k ws true 21398
  | 24, k, ws => checkCut targets k ws true 30100
  | 25, k, ws => checkCut targets k ws true 30102
  | 26, k, ws => checkCut targets k ws true 41761
  | 27, k, ws => checkCut targets k ws true 41794
  | 28, k, ws => checkCut targets k ws true 41825
  | 29, k, ws => checkCut targets k ws true 41826
  | 30, k, ws => checkCut targets k ws true 42337
  | 31, k, ws => checkCut targets k ws true 41858
  | 32, k, ws => checkCut targets k ws true 42374
  | 33, k, ws => checkCut targets k ws true 42886
  | 34, k, ws => checkCut targets k ws true 41874
  | 35, k, ws => checkCut targets k ws true 42386
  | 36, k, ws => checkCut targets k ws true 42388
  | 37, k, ws => checkCut targets k ws true 42390
  | 38, k, ws => checkCut targets k ws true 42902
  | 39, k, ws => checkCut targets k ws true 46486
  | 40, k, ws => checkCut targets k ws true 47746
  | 41, k, ws => checkCut targets k ws true 47750
  | 42, k, ws => checkCut targets k ws true 49936
  | 43, k, ws => checkCut targets k ws true 49952
  | 44, k, ws => checkCut targets k ws true 50497
  | 45, k, ws => checkCut targets k ws true 50564
  | 46, k, ws => checkCut targets k ws true 50566
  | 47, k, ws => checkCut targets k ws true 51076
  | 48, k, ws => checkCut targets k ws true 51842
  | 49, k, ws => checkCut targets k ws true 51844
  | 50, k, ws => checkCut targets k ws true 51860
  | 51, k, ws => checkCut targets k ws true 54049
  | 52, k, ws => checkCut targets k ws true 54593
  | 53, k, ws => checkCut targets k ws true 54625
  | 54, k, ws => checkCut targets k ws true 55958
  | 55, k, ws => checkCut targets k ws true 58774
  | 56, k, ws => checkCut targets k ws true 60034
  | 57, k, ws => checkCut targets k ws true 60050
  | _, k, ws => false
theorem cutMain_ok (tag k : Nat) (ws : List W) (hh : cutMain tag k ws=true) : ¬live basicOps targets.toFinset k ws.toFinset := by
  by_cases lim : tag < 58
  · interval_cases tag <;> first
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor1.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor2.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor3.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor4.lower (nonconstantList _ (by decide +kernel)) hh
    | exact checkCut_sound _ _ _ _ _ hh
  · have e : ∃ n, tag=n+58 := ⟨tag-58,by omega⟩
    obtain ⟨n,rfl⟩ := e
    simp [cutMain] at hh
namespace ExtraPrice
abbrev T := Minor0.minorT
abbrev ps := Minor0.minorPairs
theorem inspectBranch (p : List W → Nat → Bool) (w : List W) (n : Nat) (l r : Cache)
    (hn : p w n=true) (hl : l.inspect p=true) (hr : r.inspect p=true) :
    (Cache.node w n l r).inspect p=true := by simp only [Cache.inspect,hn,hl,hr,Bool.and_self]
def bank0 : Cache := .leaf
theorem safe0 : knownSafe T 0 bank0 := by intro w h; simp [bank0,Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank1_ok : bank1.inspect (audit T ps 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe T 1 bank1 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 bank1_ok
def bank2 : Cache := (.node [316, 482, 65031, 65113] 0 (.node [60, 482, 65097, 65175] 0 (.node [56, 482, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [316, 482, 65097, 65175] 0 (.node [316, 482, 65047, 65097] 0 .leaf .leaf) .leaf))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank2_ok : bank2.inspect (audit T ps 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe T 2 bank2 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 bank2_ok
def bank3L : Cache := (.node [32, 316, 482, 65097, 65175] 0 (.node [16, 316, 482, 65031, 65097] 0 (.node [2, 316, 480, 65097, 65175] 0 (.node [2, 316, 480, 65031, 65113] 0 (.node [2, 60, 480, 65097, 65175] 0 (.node [2, 56, 480, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [2, 316, 480, 65047, 65097] 0 .leaf .leaf)) (.node [4, 56, 482, 65097, 65175] 0 (.node [2, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [8, 292, 450, 65145, 65175] 86305 .leaf .leaf))) (.node [32, 60, 450, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [18, 316, 480, 65031, 65097] 86337 .leaf .leaf) (.node [32, 56, 450, 65101, 65175] 0 .leaf .leaf)) (.node [32, 316, 450, 65047, 65097] 0 (.node [32, 316, 450, 65031, 65113] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)))) (.node [56, 146, 480, 65031, 65357] 86337 (.node [34, 316, 448, 65097, 65175] 0 (.node [34, 316, 448, 65031, 65113] 0 (.node [34, 60, 448, 65097, 65175] 0 (.node [34, 56, 448, 65101, 65175] 0 .leaf .leaf) .leaf) (.node [34, 316, 448, 65047, 65097] 0 .leaf .leaf)) (.node [36, 56, 450, 65097, 65175] 86323 (.node [34, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65101] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65241] 86323 (.node [56, 146, 482, 65101, 65319] 0 (.node [56, 146, 480, 65101, 65319] 86337 .leaf .leaf) (.node [56, 292, 450, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 292, 450, 65117, 65175] 91443 (.node [56, 292, 450, 65097, 65175] 86323 .leaf .leaf) (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3L_ok : bank3L.inspect (audit T ps 2 bank2)=true := by decide +kernel
def bank3R : Cache := (.node [146, 504, 65101, 65343, 65511] 86337 (.node [146, 316, 480, 65025, 65103] 86337 (.node [56, 466, 65087, 65101, 65511] 86337 (.node [56, 466, 65029, 65101, 65511] 86337 (.node [56, 466, 484, 65031, 65117] 90433 (.node [56, 466, 480, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 466, 65031, 65101, 65511] 86337 .leaf .leaf)) (.node [56, 482, 65097, 65175, 65389] 0 (.node [56, 466, 65101, 65319, 65511] 86337 .leaf .leaf) (.node [130, 316, 480, 65097, 65175] 0 .leaf .leaf))) (.node [146, 316, 482, 65031, 65097] 0 (.node [146, 316, 480, 65031, 65117] 90433 (.node [146, 316, 480, 65031, 65097] 86337 .leaf .leaf) (.node [146, 316, 480, 65097, 65159] 86337 .leaf .leaf)) (.node [146, 504, 65087, 65101, 65511] 86337 (.node [146, 316, 482, 65097, 65175] 0 .leaf .leaf) (.node [146, 504, 65087, 65357, 65511] 86337 .leaf .leaf)))) (.node [316, 450, 482, 65097, 65175] 0 (.node [292, 316, 482, 65097, 65175] 0 (.node [288, 316, 450, 65097, 65175] 0 (.node [186, 316, 482, 65097, 65175] 0 (.node [162, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [292, 312, 450, 65097, 65175] 86323 .leaf .leaf)) (.node [292, 506, 65087, 65241, 65479] 86323 (.node [292, 506, 65087, 65113, 65479] 86323 .leaf .leaf) (.node [316, 448, 482, 65097, 65175] 0 .leaf .leaf))) (.node [316, 482, 65097, 65175] 0 (.node [316, 482, 65031, 65097, 65175] 0 (.node [316, 480, 482, 65097, 65175] 0 .leaf .leaf) (.node [316, 482, 65031, 65097, 65243] 0 .leaf .leaf)) (.node [316, 498, 65097, 65175, 65511] 0 (.node [316, 486, 506, 65097, 65175] 0 .leaf .leaf) (.node [316, 506, 65097, 65175, 65511] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3R_ok : bank3R.inspect (audit T ps 2 bank2)=true := by decide +kernel
def bank3 : Cache := .node [56, 316, 482, 65097, 65175] 0 bank3L bank3R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank3_ok : bank3.inspect (audit T ps 2 bank2)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank3L_ok bank3R_ok
theorem safe3 : knownSafe T 3 bank3 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 bank3_ok
def bank4LLLLL : Cache := (.node [2, 56, 292, 482, 65097, 65175] 0 (.node [2, 56, 292, 448, 65031, 65497] 86323 (.node [2, 32, 316, 448, 65097, 65175] 0 (.node [2, 16, 316, 480, 65031, 65097] 0 (.node [2, 4, 56, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf)) (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf))) (.node [2, 56, 448, 65101, 65247, 65319] 86337 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 448, 466, 65101, 65319] 86337 (.node [2, 56, 316, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 448, 65101, 65243, 65319] 86337 .leaf .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 480, 65097, 65175, 65389] 0 (.node [2, 56, 466, 484, 65031, 65101] 91443 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLLL_ok : bank4LLLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLLR : Cache := (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [2, 316, 480, 65031, 65097, 65243] 0 (.node [2, 292, 316, 480, 65097, 65175] 0 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 146, 316, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 316, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [4, 34, 56, 448, 65097, 65175] 0 (.node [4, 32, 56, 450, 65097, 65175] 0 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 56, 128, 466, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 482, 65097, 65319] 0 (.node [4, 56, 146, 480, 65101, 65319] 86337 (.node [4, 56, 146, 480, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 65031, 65497] 90401 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLLR_ok : bank4LLLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLL : Cache := .node [2, 146, 316, 480, 65097, 65175] 0 bank4LLLLL bank4LLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLL_ok : bank4LLLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLLL_ok bank4LLLLR_ok
def bank4LLLRL : Cache := (.node [4, 56, 466, 65025, 65097, 65511] 86337 (.node [4, 56, 466, 484, 65031, 65097] 86337 (.node [4, 56, 450, 486, 65097, 65175] 86339 (.node [4, 56, 450, 484, 65097, 65175] 86339 (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 480, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 466, 484, 65101, 65319] 86337 (.node [4, 56, 466, 484, 65031, 65113] 90433 (.node [4, 56, 466, 484, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 486, 65031, 65097] 86339 .leaf .leaf))) (.node [4, 56, 466, 65097, 65319, 65511] 86337 (.node [4, 56, 466, 65087, 65097, 65511] 86337 (.node [4, 56, 466, 65031, 65101, 65511] 86337 (.node [4, 56, 466, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 466, 65097, 65175, 65511] 86337 .leaf .leaf)) (.node [4, 60, 146, 480, 65097, 65319] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 (.node [4, 56, 466, 65097, 65319, 65517] 86337 .leaf .leaf) .leaf) (.node [4, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLRL_ok : bank4LLLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLRR : Cache := (.node [8, 146, 316, 480, 65031, 65097] 86337 (.node [8, 56, 146, 448, 65029, 65319] 86337 (.node [4, 186, 448, 484, 65031, 65113] 90417 (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 504, 65097, 65343, 65511] 86337 .leaf .leaf) .leaf) (.node [6, 56, 292, 450, 65097, 65175] 86339 .leaf .leaf)) (.node [8, 56, 448, 466, 65101, 65319] 86337 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [8, 56, 466, 484, 65031, 65101] 86337 .leaf .leaf))) (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [16, 34, 316, 448, 65031, 65097] 0 (.node [16, 32, 316, 450, 65031, 65097] 0 (.node [12, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [16, 42, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 56, 292, 450, 65031, 65113] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 186, 448, 65101, 65319] 90417 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLRR_ok : bank4LLLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLLR : Cache := .node [4, 146, 504, 65087, 65097, 65511] 86337 bank4LLLRL bank4LLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLLR_ok : bank4LLLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLRL_ok bank4LLLRR_ok
def bank4LLL : Cache := .node [4, 56, 292, 450, 65097, 65175] 86339 bank4LLLL bank4LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLL_ok : bank4LLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLLL_ok bank4LLLR_ok
def bank4LLRLL : Cache := (.node [16, 186, 448, 65097, 65101, 65319] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 (.node [16, 56, 484, 498, 65031, 65097] 86339 (.node [16, 56, 466, 484, 65031, 65101] 91443 (.node [16, 56, 448, 466, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [16, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf)) (.node [16, 186, 292, 480, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 .leaf .leaf) .leaf) (.node [16, 186, 448, 484, 65031, 65101] 90417 .leaf .leaf))) (.node [20, 56, 146, 484, 65031, 65481] 90401 (.node [16, 316, 480, 498, 65031, 65097] 86339 (.node [16, 292, 506, 65087, 65097, 65479] 86323 (.node [16, 186, 448, 65101, 65319] 90417 .leaf .leaf) .leaf) (.node [20, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [20, 146, 316, 480, 65031, 65097] 0 (.node [20, 56, 466, 484, 65031, 65097] 0 (.node [20, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRLL_ok : bank4LLRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRLR : Cache := (.node [32, 56, 146, 480, 65101, 65319] 90433 (.node [32, 56, 146, 448, 65031, 65357] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [24, 178, 292, 448, 65031, 65113] 86339 (.node [24, 56, 146, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 86337 .leaf .leaf)) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf))) (.node [32, 56, 448, 466, 65101, 65319] 86337 (.node [32, 56, 316, 450, 65097, 65175] 0 (.node [32, 56, 292, 482, 65097, 65175] 0 (.node [32, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 56, 448, 466, 65031, 65101] 86337 .leaf .leaf)) (.node [32, 60, 146, 448, 65101, 65319] 86337 (.node [32, 56, 466, 484, 65031, 65101] 90433 (.node [32, 56, 450, 65097, 65175, 65389] 0 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRLR_ok : bank4LLRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRL : Cache := .node [20, 186, 448, 484, 65031, 65097] 90417 bank4LLRLL bank4LLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRL_ok : bank4LLRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRLL_ok bank4LLRLR_ok
def bank4LLRRL : Cache := (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 292, 316, 450, 65097, 65175] 0 (.node [32, 146, 316, 482, 65031, 65097] 0 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [32, 146, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [32, 316, 450, 65097, 65175] 0 (.node [32, 316, 450, 65031, 65097, 65243] 0 (.node [32, 316, 450, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [34, 56, 146, 448, 65101, 65319] 0 .leaf .leaf))) (.node [34, 146, 316, 448, 65097, 65175] 0 (.node [34, 56, 448, 65097, 65175, 65389] 0 (.node [34, 56, 316, 448, 65097, 65175] 0 (.node [34, 56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [34, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [34, 292, 316, 448, 65097, 65175] 0 (.node [34, 186, 316, 448, 65097, 65175] 0 (.node [34, 146, 316, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [34, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRRL_ok : bank4LLRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRRR : Cache := (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [56, 58, 292, 448, 65031, 65113] 86323 (.node [42, 56, 292, 448, 65097, 65175] 86323 (.node [36, 56, 146, 448, 65101, 65319] 86337 (.node [34, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [48, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 60, 466, 484, 65031, 65101] 86339 (.node [56, 60, 448, 466, 65101, 65319] 86337 (.node [56, 60, 146, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 68, 466, 484, 65031, 65101] 86337 (.node [56, 64, 466, 484, 65031, 65101] 86337 (.node [56, 64, 448, 466, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 68, 146, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 72, 292, 450, 65097, 65175] 86339 (.node [56, 72, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 128, 146, 466, 65101, 65319] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRRR_ok : bank4LLRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LLRR : Cache := .node [34, 316, 448, 65031, 65097, 65243] 0 bank4LLRRL bank4LLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLRR_ok : bank4LLRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRRL_ok bank4LLRRR_ok
def bank4LLR : Cache := .node [32, 146, 316, 450, 65031, 65097] 0 bank4LLRL bank4LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LLR_ok : bank4LLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLRL_ok bank4LLRR_ok
def bank4LL : Cache := .node [16, 56, 292, 450, 65097, 65175] 86323 bank4LLL bank4LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LL_ok : bank4LL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LLL_ok bank4LLR_ok
def bank4LRLLL : Cache := (.node [56, 134, 292, 450, 65097, 65175] 86339 (.node [56, 130, 292, 448, 65097, 65175] 86323 (.node [56, 128, 466, 65101, 65319] 86337 (.node [56, 128, 466, 484, 65031, 65101] 86337 (.node [56, 128, 448, 466, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 130, 292, 448, 65031, 65113] 86323 (.node [56, 130, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf)) (.node [56, 130, 292, 466, 65097, 65175] 86339 (.node [56, 130, 292, 464, 65031, 65097] 86323 (.node [56, 130, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 480, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 148, 448, 65097, 65319] 91441 (.node [56, 144, 292, 450, 65031, 65241] 86323 (.node [56, 144, 292, 450, 65031, 65097] 86323 (.node [56, 144, 146, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [56, 144, 292, 450, 65097, 65175] 86323 .leaf .leaf)) (.node [56, 146, 186, 448, 65101, 65319] 91441 (.node [56, 146, 178, 448, 65101, 65319] 0 (.node [56, 146, 160, 448, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 190, 448, 65101, 65319] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLLL_ok : bank4LRLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLLR : Cache := (.node [56, 146, 288, 452, 65031, 65097] 86337 (.node [56, 146, 260, 480, 65031, 65097] 86337 (.node [56, 146, 258, 448, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 146, 192, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 288, 448, 65031, 65485] 86337 (.node [56, 146, 288, 448, 65031, 65101] 86337 (.node [56, 146, 260, 480, 65031, 65357] 86337 .leaf .leaf) .leaf) (.node [56, 146, 288, 448, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65117] 90433 (.node [56, 146, 292, 448, 65031, 65101] 86337 (.node [56, 146, 292, 448, 65031, 65097] 86323 (.node [56, 146, 288, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65357] 86337 (.node [56, 146, 292, 448, 65031, 65245] 90433 (.node [56, 146, 292, 448, 65031, 65241] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65485] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLLR_ok : bank4LRLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLL : Cache := .node [56, 146, 190, 484, 65031, 65481] 86323 bank4LRLLL bank4LRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLL_ok : bank4LRLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLLL_ok bank4LRLLR_ok
def bank4LRLRL : Cache := (.node [56, 146, 292, 482, 65031, 65097] 0 (.node [56, 146, 292, 466, 65097, 65159] 86339 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 450, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 480, 65031, 65101] 90433 (.node [56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65097, 65159] 86339 .leaf .leaf))) (.node [56, 146, 294, 448, 65101, 65175] 86339 (.node [56, 146, 294, 448, 65031, 65485] 86339 (.node [56, 146, 294, 448, 65029, 65101] 86339 (.node [56, 146, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 294, 448, 65087, 65101] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 294, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLRL_ok : bank4LRLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLRR : Cache := (.node [56, 146, 448, 502, 65101, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86337 (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 480, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 484, 65101, 65319] 86337 (.node [56, 146, 448, 484, 65063, 65101] 86337 (.node [56, 146, 448, 484, 65031, 65117] 91443 .leaf .leaf) .leaf) (.node [56, 146, 448, 486, 65031, 65101] 86339 .leaf .leaf))) (.node [56, 146, 448, 65027, 65101, 65319] 86337 (.node [56, 146, 448, 506, 65101, 65319] 91441 (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 448, 504, 65063, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 508, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65029, 65243, 65319] 86321 (.node [56, 146, 448, 65029, 65101, 65511] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65029, 65247, 65319] 86321 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLRR_ok : bank4LRLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRLR : Cache := .node [56, 146, 316, 482, 65031, 65097] 0 bank4LRLRL bank4LRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRLR_ok : bank4LRLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLRL_ok bank4LRLRR_ok
def bank4LRL : Cache := .node [56, 146, 292, 448, 65101, 65287] 86337 bank4LRLL bank4LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRL_ok : bank4LRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRLL_ok bank4LRLR_ok
def bank4LRRLL : Cache := (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 (.node [56, 146, 448, 65031, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65319, 65485] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65031, 65101, 65511] 86337 .leaf .leaf)) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65485, 65511] 86337 (.node [56, 146, 448, 65031, 65357, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65085, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65103, 65319] 86337 (.node [56, 146, 448, 65093, 65101, 65319] 86337 (.node [56, 146, 448, 65087, 65319, 65357] 86337 (.node [56, 146, 448, 65087, 65101, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65133, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65175, 65511] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRLL_ok : bank4LRRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRLR : Cache := (.node [56, 146, 448, 65101, 65319, 65471] 86337 (.node [56, 146, 448, 65101, 65319] 86337 (.node [56, 146, 448, 65101, 65285, 65319] 86337 (.node [56, 146, 448, 65101, 65279, 65319] 86337 (.node [56, 146, 448, 65101, 65275, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65287, 65319] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 (.node [56, 146, 448, 65101, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65495] 86337 (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65479] 86337 (.node [56, 146, 448, 65101, 65319, 65477] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65487] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65511] 86337 (.node [56, 146, 448, 65101, 65319, 65503] 86337 (.node [56, 146, 448, 65101, 65319, 65499] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65517] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRLR_ok : bank4LRRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRL : Cache := .node [56, 146, 448, 65101, 65247, 65319] 86337 bank4LRRLL bank4LRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRL_ok : bank4LRRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRLL_ok bank4LRRLR_ok
def bank4LRRRL : Cache := (.node [56, 146, 450, 486, 65031, 65101] 91443 (.node [56, 146, 448, 65149, 65247, 65319] 90433 (.node [56, 146, 448, 65101, 65343, 65511] 86337 (.node [56, 146, 448, 65101, 65319, 65533] 86337 (.node [56, 146, 448, 65101, 65319, 65527] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65463, 65511] 86337 .leaf .leaf)) (.node [56, 146, 448, 65247, 65319, 65485] 86337 (.node [56, 146, 448, 65175, 65319, 65357] 86337 (.node [56, 146, 448, 65149, 65319, 65485] 86337 .leaf .leaf) .leaf) (.node [56, 146, 450, 484, 65031, 65101] 91443 .leaf .leaf))) (.node [56, 146, 466, 65101, 65319, 65479] 91441 (.node [56, 146, 466, 484, 65101, 65319] 91443 (.node [56, 146, 464, 484, 65031, 65101] 90435 (.node [56, 146, 452, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 466, 65031, 65101, 65511] 91441 .leaf .leaf)) (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 466, 65101, 65319, 65511] 91441 (.node [56, 146, 466, 65101, 65319, 65485] 91441 .leaf .leaf) .leaf) (.node [56, 146, 480, 484, 65031, 65101] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRRL_ok : bank4LRRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRRR : Cache := (.node [56, 146, 480, 65031, 65357, 65479] 0 (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [56, 146, 480, 65031, 65097, 65101] 86339 (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 504, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65357] 86339 .leaf .leaf)) (.node [56, 146, 480, 65031, 65101, 65511] 0 (.node [56, 146, 480, 65031, 65101, 65479] 0 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65357] 0 .leaf .leaf))) (.node [56, 146, 484, 504, 65031, 65101] 86339 (.node [56, 146, 484, 498, 65031, 65097] 86339 (.node [56, 146, 480, 65101, 65319] 0 (.node [56, 146, 480, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 484, 506, 65031, 65097] 86339 (.node [56, 146, 484, 504, 65101, 65319] 90435 (.node [56, 146, 484, 504, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 506, 65031, 65101] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRRR_ok : bank4LRRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4LRRR : Cache := .node [56, 146, 480, 498, 65031, 65101] 0 bank4LRRRL bank4LRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRRR_ok : bank4LRRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRRL_ok bank4LRRRR_ok
def bank4LRR : Cache := .node [56, 146, 448, 65101, 65319, 65519] 86337 bank4LRRL bank4LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LRR_ok : bank4LRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRRL_ok bank4LRRR_ok
def bank4LR : Cache := .node [56, 146, 448, 65029, 65319, 65357] 86337 bank4LRL bank4LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4LR_ok : bank4LR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LRL_ok bank4LRR_ok
def bank4L : Cache := .node [56, 128, 292, 466, 65031, 65101] 86337 bank4LL bank4LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4L_ok : bank4L.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4LL_ok bank4LR_ok
def bank4RLLLL : Cache := (.node [56, 162, 292, 466, 65031, 65097] 90433 (.node [56, 150, 450, 484, 65031, 65097] 86339 (.node [56, 146, 504, 65101, 65319, 65511] 0 (.node [56, 146, 504, 65101, 65319, 65479] 91441 (.node [56, 146, 504, 65031, 65357, 65511] 0 .leaf .leaf) .leaf) (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 150, 186, 484, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 150, 484, 506, 65031, 65097] 86339 (.node [56, 150, 466, 484, 65097, 65319] 86339 (.node [56, 150, 466, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 162, 292, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 178, 448, 484, 65031, 65113] 86339 (.node [56, 178, 292, 450, 65097, 65175] 86339 (.node [56, 178, 292, 448, 65031, 65497] 86339 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 186, 292, 482, 65097, 65175] 0 (.node [56, 186, 292, 466, 65097, 65159] 86339 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 186, 448, 466, 65101, 65319] 91457 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLLL_ok : bank4RLLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLLR : Cache := (.node [56, 288, 292, 450, 65097, 65175] 0 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 466, 484, 65031, 65101] 0 (.node [56, 186, 448, 65101, 65247, 65319] 90417 (.node [56, 186, 448, 65101, 65243, 65319] 90417 .leaf .leaf) .leaf) (.node [56, 190, 466, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 258, 448, 466, 65101, 65319] 86337 (.node [56, 256, 466, 484, 65031, 65101] 86337 (.node [56, 256, 448, 466, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 260, 466, 65031, 65097, 65511] 86337 .leaf .leaf))) (.node [56, 292, 448, 450, 65097, 65175] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 (.node [56, 288, 448, 466, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 292, 448, 450, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 292, 448, 482, 65097, 65175] 0 (.node [56, 292, 448, 466, 65101, 65319] 86337 (.node [56, 292, 448, 466, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 292, 448, 498, 65031, 65113] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLLR_ok : bank4RLLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLL : Cache := .node [56, 186, 448, 484, 65031, 65113] 86323 bank4RLLLL bank4RLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLL_ok : bank4RLLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLLL_ok bank4RLLLR_ok
def bank4RLLRL : Cache := (.node [56, 292, 450, 504, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65047, 65097] 86339 (.node [56, 292, 450, 482, 65097, 65175] 0 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 486, 65031, 65113] 0 .leaf .leaf)) (.node [56, 292, 450, 504, 65031, 65113] 0 (.node [56, 292, 450, 502, 65097, 65175] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 504, 65031, 65241] 0 .leaf .leaf))) (.node [56, 292, 450, 508, 65097, 65175] 91443 (.node [56, 292, 450, 506, 65047, 65097] 86339 (.node [56, 292, 450, 506, 65031, 65113] 0 (.node [56, 292, 450, 504, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 510, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLRL_ok : bank4RLLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLRR : Cache := (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65031, 65241] 0 (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65241] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)) (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 (.node [56, 292, 450, 65047, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65129, 65175] 0 .leaf .leaf))) (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 (.node [56, 292, 450, 65097, 65175, 65207] 86339 (.node [56, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 .leaf .leaf)) (.node [56, 292, 450, 65097, 65175, 65405] 91443 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65463] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLRR_ok : bank4RLLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLLR : Cache := .node [56, 292, 450, 65031, 65097, 65175] 86339 bank4RLLRL bank4RLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLLR_ok : bank4RLLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLRL_ok bank4RLLRR_ok
def bank4RLL : Cache := .node [56, 292, 448, 506, 65031, 65113] 86323 bank4RLLL bank4RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLL_ok : bank4RLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLLL_ok bank4RLLR_ok
def bank4RLRLL : Cache := (.node [56, 292, 466, 482, 65031, 65097] 0 (.node [56, 292, 450, 65097, 65175, 65511] 86339 (.node [56, 292, 450, 65097, 65175, 65495] 86339 (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65499] 86339 .leaf .leaf)) (.node [56, 292, 450, 65097, 65175, 65529] 86339 (.node [56, 292, 450, 65097, 65175, 65527] 86339 (.node [56, 292, 450, 65097, 65175, 65519] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65531] 86339 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65479] 86339 (.node [56, 292, 466, 486, 65097, 65175] 86339 (.node [56, 292, 466, 486, 65031, 65097] 86339 (.node [56, 292, 466, 484, 65101, 65319] 90433 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65159] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65101, 65517] 86339 (.node [56, 292, 466, 65031, 65101, 65511] 0 (.node [56, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65113, 65511] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRLL_ok : bank4RLRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRLR : Cache := (.node [56, 292, 480, 482, 65097, 65175] 0 (.node [56, 292, 466, 65097, 65175, 65483] 86339 (.node [56, 292, 466, 65097, 65159, 65319] 86339 (.node [56, 292, 466, 65097, 65159, 65175] 86339 (.node [56, 292, 466, 65097, 65159] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65097, 65159, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65101, 65319, 65479] 91457 (.node [56, 292, 466, 65097, 65215, 65479] 86323 (.node [56, 292, 466, 65097, 65175, 65519] 86323 .leaf .leaf) .leaf) (.node [56, 292, 466, 65101, 65319, 65511] 91457 .leaf .leaf))) (.node [56, 292, 498, 65097, 65175, 65479] 86339 (.node [56, 292, 486, 506, 65097, 65175] 0 (.node [56, 292, 482, 65097, 65175] 0 (.node [56, 292, 480, 498, 65031, 65113] 90433 .leaf .leaf) .leaf) (.node [56, 292, 486, 65097, 65175, 65483] 86339 .leaf .leaf)) (.node [56, 292, 506, 65031, 65241, 65479] 0 (.node [56, 292, 506, 65031, 65113, 65479] 0 (.node [56, 292, 498, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 292, 506, 65047, 65097, 65479] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRLR_ok : bank4RLRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRL : Cache := .node [56, 292, 466, 65047, 65097, 65511] 86339 bank4RLRLL bank4RLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRL_ok : bank4RLRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRLL_ok bank4RLRLR_ok
def bank4RLRRL : Cache := (.node [56, 448, 466, 484, 65101, 65319] 86337 (.node [56, 316, 466, 484, 65031, 65101] 86339 (.node [56, 308, 466, 65031, 65097, 65511] 86339 (.node [56, 294, 448, 466, 65031, 65101] 86339 (.node [56, 292, 506, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 316, 450, 486, 65097, 65175] 0 .leaf .leaf)) (.node [56, 438, 466, 484, 65031, 65101] 86339 (.node [56, 316, 466, 65097, 65175, 65511] 0 (.node [56, 316, 466, 486, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 448, 466, 484, 65031, 65101] 86337 .leaf .leaf))) (.node [56, 448, 466, 65031, 65101, 65511] 86337 (.node [56, 448, 466, 65029, 65101, 65319] 86337 (.node [56, 448, 466, 506, 65101, 65319] 91457 (.node [56, 448, 466, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65031, 65101, 65319] 86337 .leaf .leaf)) (.node [56, 448, 466, 65101, 65243, 65319] 86337 (.node [56, 448, 466, 65101, 65149, 65319] 86337 (.node [56, 448, 466, 65031, 65319, 65357] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65101, 65247, 65319] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRRL_ok : bank4RLRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRRR : Cache := (.node [56, 466, 470, 484, 65031, 65101] 86339 (.node [56, 448, 466, 65101, 65319, 65485] 86337 (.node [56, 448, 466, 65101, 65319, 65463] 86337 (.node [56, 448, 466, 65101, 65319, 65391] 86337 (.node [56, 448, 466, 65101, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [56, 448, 466, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 448, 466, 65101, 65319, 65527] 86337 (.node [56, 448, 466, 65101, 65319, 65511] 86337 (.node [56, 448, 466, 65101, 65319, 65503] 86337 .leaf .leaf) .leaf) (.node [56, 450, 486, 65097, 65175, 65389] 86339 .leaf .leaf))) (.node [56, 466, 484, 65029, 65031, 65101] 86339 (.node [56, 466, 484, 508, 65031, 65101] 86339 (.node [56, 466, 484, 506, 65031, 65101] 0 (.node [56, 466, 484, 502, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 466, 484, 510, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 466, 484, 65031, 65101, 65149] 86339 (.node [56, 466, 484, 65031, 65101, 65103] 86339 (.node [56, 466, 484, 65031, 65087, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 466, 484, 65031, 65101, 65175] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRRR_ok : bank4RLRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RLRR : Cache := .node [56, 448, 466, 65101, 65319] 86337 bank4RLRRL bank4RLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLRR_ok : bank4RLRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRRL_ok bank4RLRRR_ok
def bank4RLR : Cache := .node [56, 292, 506, 65097, 65175, 65479] 86339 bank4RLRL bank4RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RLR_ok : bank4RLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLRL_ok bank4RLRR_ok
def bank4RL : Cache := .node [56, 292, 450, 65097, 65175, 65471] 86323 bank4RLL bank4RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RL_ok : bank4RL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RLL_ok bank4RLR_ok
def bank4RRLLL : Cache := (.node [56, 466, 65031, 65101, 65319, 65511] 0 (.node [56, 466, 484, 65031, 65101, 65517] 86339 (.node [56, 466, 484, 65031, 65101, 65495] 86339 (.node [56, 466, 484, 65031, 65101, 65389] 86339 (.node [56, 466, 484, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 466, 484, 65031, 65101, 65511] 0 (.node [56, 466, 484, 65031, 65101, 65503] 86339 .leaf .leaf) .leaf)) (.node [56, 466, 65031, 65097, 65101, 65511] 86339 (.node [56, 466, 484, 65101, 65319] 91459 (.node [56, 466, 484, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 466, 65031, 65101, 65319, 65479] 91457 .leaf .leaf))) (.node [56, 466, 65101, 65319, 65485] 91457 (.node [56, 466, 65097, 65175, 65389, 65511] 86339 (.node [56, 466, 65031, 65319, 65357, 65479] 91457 (.node [56, 466, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 466, 65101, 65319, 65479] 91457 .leaf .leaf)) (.node [56, 484, 498, 65031, 65097, 65175] 86339 (.node [56, 470, 484, 506, 65031, 65097] 86339 (.node [56, 466, 65101, 65319, 65511] 91457 .leaf .leaf) .leaf) (.node [58, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLLL_ok : bank4RRLLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLLR : Cache := (.node [60, 146, 484, 504, 65031, 65101] 86339 (.node [60, 146, 480, 498, 65031, 65097] 86339 (.node [60, 146, 448, 504, 65101, 65319] 86337 (.node [60, 146, 186, 484, 65031, 65481] 86339 (.node [60, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [60, 146, 480, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [60, 146, 480, 65031, 65097, 65479] 86339 (.node [60, 146, 480, 65031, 65097] 86339 (.node [60, 146, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 480, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [64, 146, 316, 480, 65031, 65097] 86337 (.node [60, 186, 466, 484, 65031, 65097] 86339 (.node [60, 146, 504, 65031, 65097, 65511] 86339 (.node [60, 146, 484, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 466, 484, 506, 65031, 65097] 86339 .leaf .leaf)) (.node [128, 186, 292, 448, 65031, 65113] 86323 (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [130, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLLR_ok : bank4RRLLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLL : Cache := .node [58, 292, 448, 65031, 65113] 86323 bank4RRLLL bank4RRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLL_ok : bank4RRLL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLLL_ok bank4RRLLR_ok
def bank4RRLRL : Cache := (.node [146, 288, 312, 448, 65031, 65101] 86337 (.node [146, 186, 448, 484, 65031, 65113] 86323 (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 86323 (.node [146, 162, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 186, 316, 482, 65031, 65097] 0 .leaf .leaf)) (.node [146, 260, 316, 480, 65031, 65097] 86337 (.node [146, 186, 448, 65101, 65149, 65319] 91441 (.node [146, 186, 448, 65101, 65145, 65319] 90435 .leaf .leaf) .leaf) (.node [146, 260, 504, 65087, 65097, 65511] 86337 .leaf .leaf))) (.node [146, 292, 312, 450, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 288, 316, 450, 65031, 65097] 0 (.node [146, 288, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [146, 288, 316, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 292, 504, 65087, 65113, 65479] 86323 (.node [146, 292, 504, 65087, 65101, 65479] 86337 (.node [146, 292, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 65087, 65241, 65479] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLRL_ok : bank4RRLRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLRR : Cache := (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 448, 480, 65031, 65097] 86337 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 316, 318, 480, 65031, 65097] 86339 (.node [146, 304, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 450, 482, 65031, 65097] 0 (.node [146, 316, 448, 504, 65101, 65319] 86337 (.node [146, 316, 448, 482, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 316, 480, 482, 65031, 65097] 0 .leaf .leaf))) (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 (.node [146, 316, 480, 502, 65031, 65097] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 506, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65087, 65097] 86337 (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 510, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65089, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLRR_ok : bank4RRLRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRLR : Cache := .node [146, 292, 504, 65087, 65357, 65479] 86337 bank4RRLRL bank4RRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRLR_ok : bank4RRLR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLRL_ok bank4RRLRR_ok
def bank4RRL : Cache := .node [144, 292, 506, 65087, 65097, 65479] 86323 bank4RRLL bank4RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRL_ok : bank4RRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRLL_ok bank4RRLR_ok
def bank4RRRLL : Cache := (.node [146, 316, 480, 65031, 65097, 65405] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65145] 86339 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 65031, 65097, 65099] 0 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 (.node [146, 316, 480, 65031, 65097, 65247] 90433 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65389] 86339 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65487] 86339 (.node [146, 316, 480, 65031, 65097, 65479] 86339 (.node [146, 316, 480, 65031, 65097, 65471] 86337 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65495] 90433 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65519] 86339 (.node [146, 316, 480, 65031, 65097, 65517] 86339 (.node [146, 316, 480, 65031, 65097, 65513] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65527] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRLL_ok : bank4RRRLL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRLR : Cache := (.node [146, 316, 486, 506, 65031, 65097] 0 (.node [146, 316, 482, 65031, 65097] 0 (.node [146, 316, 480, 65097, 65175, 65479] 0 (.node [146, 316, 480, 65097, 65103, 65175] 0 (.node [146, 316, 480, 65087, 65097, 65479] 86337 .leaf .leaf) .leaf) (.node [146, 316, 480, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [146, 316, 484, 65031, 65097, 65513] 86339 (.node [146, 316, 484, 504, 65031, 65101] 86339 (.node [146, 316, 484, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 486, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [146, 316, 506, 65031, 65097, 65511] 0 (.node [146, 316, 504, 65031, 65097, 65511] 86339 (.node [146, 316, 498, 65031, 65097, 65513] 86339 (.node [146, 316, 498, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [146, 316, 504, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [146, 452, 504, 65087, 65097, 65319] 86337 (.node [146, 448, 504, 65101, 65319, 65343] 86337 (.node [146, 448, 504, 65087, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [146, 484, 504, 65031, 65087, 65101] 86337 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRLR_ok : bank4RRRLR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRL : Cache := .node [146, 316, 480, 65031, 65097, 65531] 86337 bank4RRRLL bank4RRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRL_ok : bank4RRRL.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRLL_ok bank4RRRLR_ok
def bank4RRRRL : Cache := (.node [186, 292, 448, 484, 65031, 65113] 86323 (.node [186, 292, 294, 448, 65031, 65113] 0 (.node [178, 316, 448, 65097, 65175, 65319] 0 (.node [178, 292, 448, 65031, 65087, 65113] 86339 (.node [178, 292, 316, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65031, 65113] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 504, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf)) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 65031, 65113, 65145] 86323 (.node [186, 292, 448, 65031, 65113, 65119] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRRL_ok : bank4RRRRL.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRRR : Cache := (.node [186, 316, 448, 65097, 65175, 65511] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65319] 90417 (.node [186, 292, 448, 65031, 65113, 65275] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf)) (.node [186, 294, 316, 448, 65097, 65175] 0 (.node [186, 292, 504, 65031, 65113, 65479] 90417 (.node [186, 292, 448, 65031, 65113, 65511] 90417 .leaf .leaf) .leaf) (.node [186, 316, 448, 65097, 65175, 65319] 0 .leaf .leaf))) (.node [292, 316, 450, 65097, 65145, 65175] 0 (.node [292, 316, 450, 504, 65097, 65175] 0 (.node [186, 448, 484, 65031, 65113] 86323 (.node [186, 316, 466, 65031, 65097, 65511] 99651 .leaf .leaf) .leaf) (.node [292, 316, 450, 506, 65097, 65175] 0 .leaf .leaf)) (.node [316, 480, 498, 65031, 65097, 65175] 0 (.node [292, 450, 504, 65087, 65097, 65175] 86323 (.node [292, 316, 506, 65097, 65175, 65479] 0 .leaf .leaf) .leaf) (.node [316, 480, 498, 65031, 65097, 65243] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRRR_ok : bank4RRRRR.inspect (audit T ps 3 bank3)=true := by decide +kernel
def bank4RRRR : Cache := .node [186, 292, 448, 65031, 65113, 65243] 86323 bank4RRRRL bank4RRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRRR_ok : bank4RRRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRRL_ok bank4RRRRR_ok
def bank4RRR : Cache := .node [178, 186, 292, 448, 65031, 65113] 86339 bank4RRRL bank4RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RRR_ok : bank4RRR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRRL_ok bank4RRRR_ok
def bank4RR : Cache := .node [146, 316, 480, 65031, 65097] 86339 bank4RRL bank4RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4RR_ok : bank4RR.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RRL_ok bank4RRR_ok
def bank4R : Cache := .node [56, 466, 484, 65031, 65101, 65247] 86339 bank4RL bank4RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4R_ok : bank4R.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4RL_ok bank4RR_ok
def bank4 : Cache := .node [56, 146, 504, 65031, 65101, 65511] 0 bank4L bank4R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank4_ok : bank4.inspect (audit T ps 3 bank3)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank4L_ok bank4R_ok
theorem safe4 : knownSafe T 4 bank4 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 bank4_ok
def bank5LLLLLL : Cache := (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 448, 466, 65097, 65319] 86337 (.node [2, 4, 56, 146, 484, 65031, 65481] 91443 (.node [2, 4, 56, 146, 448, 65101, 65319] 86337 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 4, 56, 466, 484, 65031, 65097] 95555 (.node [2, 4, 56, 448, 65097, 65243, 65319] 86337 (.node [2, 4, 56, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf))) (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 56, 128, 292, 466, 65097, 65175] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLLL_ok : bank5LLLLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLLLR : Cache := (.node [2, 56, 146, 448, 484, 65031, 65101] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 480, 65097, 65175] 0 (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 .leaf .leaf) .leaf) (.node [2, 56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [2, 56, 178, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 448, 65101, 65319] 91441 (.node [2, 56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [2, 56, 150, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 56, 292, 316, 448, 65097, 65175] 0 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLLR_ok : bank5LLLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLLL : Cache := .node [2, 56, 144, 292, 450, 65031, 65097] 91443 bank5LLLLLL bank5LLLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLL_ok : bank5LLLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLLLL_ok bank5LLLLLR_ok
def bank5LLLLR : Cache := (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 (.node [2, 56, 292, 448, 502, 65097, 65175] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 506, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65113] 0 (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf))) (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 450, 466, 65097, 65175] 95555 (.node [2, 56, 292, 448, 65097, 65175, 65511] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65499] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 504, 65097, 65175] 95555 (.node [2, 56, 292, 450, 486, 65097, 65175] 95555 .leaf .leaf) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 .leaf .leaf))) (.node [2, 56, 292, 466, 65031, 65097, 65511] 86339 (.node [2, 56, 292, 466, 486, 65031, 65097] 86339 (.node [2, 56, 292, 466, 484, 65097, 65175] 95555 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) .leaf) (.node [2, 56, 292, 466, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [2, 56, 292, 480, 65097, 65175] 0 (.node [2, 56, 292, 466, 65097, 65175, 65481] 86339 .leaf .leaf) (.node [2, 56, 292, 504, 65097, 65175, 65479] 95555 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLLR_ok : bank5LLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLL : Cache := .node [2, 56, 292, 448, 450, 65097, 65175] 86339 bank5LLLLL bank5LLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLL_ok : bank5LLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLLL_ok bank5LLLLR_ok
def bank5LLLRL : Cache := (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [4, 16, 56, 186, 448, 65097, 65319] 90417 (.node [4, 8, 56, 448, 466, 65097, 65319] 86337 (.node [4, 8, 56, 146, 448, 65101, 65319] 86337 (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 8, 56, 146, 484, 65031, 65481] 86337 .leaf .leaf)) (.node [4, 16, 56, 146, 448, 65101, 65319] 91441 (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [4, 8, 56, 466, 484, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 484, 65031, 65481] 90401 .leaf .leaf))) (.node [4, 16, 186, 448, 484, 65031, 65097] 90417 (.node [4, 16, 146, 186, 448, 65097, 65319] 91441 (.node [4, 16, 56, 466, 484, 65031, 65097] 0 (.node [4, 16, 56, 448, 466, 65097, 65319] 91441 .leaf .leaf) .leaf) (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf)) (.node [4, 24, 56, 146, 448, 65097, 65319] 91441 (.node [4, 16, 186, 448, 65097, 65319] 90417 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf)))) (.node [4, 32, 56, 448, 466, 65097, 65319] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 484, 65031, 65481] 90401 (.node [4, 32, 56, 146, 480, 65097, 65319] 90433 .leaf .leaf) (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 34, 56, 146, 448, 65097, 65319] 0 (.node [4, 32, 60, 146, 448, 65097, 65319] 86337 (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 466, 484, 65031, 65097] 90433 .leaf .leaf) .leaf) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 36, 56, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLRL_ok : bank5LLLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLRR : Cache := (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65101, 65319] 86337 (.node [4, 56, 64, 146, 448, 65101, 65319] 86337 (.node [4, 56, 60, 466, 484, 65031, 65097] 86339 (.node [4, 56, 60, 448, 466, 65097, 65319] 86337 (.node [4, 56, 60, 146, 484, 65031, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 72, 146, 448, 65097, 65319] 86337 (.node [4, 56, 64, 466, 484, 65031, 65097] 86337 (.node [4, 56, 64, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 128, 466, 484, 65031, 65097] 86337 (.node [4, 56, 128, 292, 466, 65031, 65097] 86337 (.node [4, 56, 128, 146, 484, 65031, 65481] 86337 (.node [4, 56, 128, 146, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 128, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 130, 146, 448, 65097, 65319] 86337 (.node [4, 56, 128, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 144, 146, 448, 65097, 65319] 91441 .leaf .leaf)))) (.node [4, 56, 146, 192, 448, 65097, 65319] 86337 (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 56, 146, 160, 448, 65031, 65097] 86337 (.node [4, 56, 146, 150, 484, 65031, 65481] 86339 (.node [4, 56, 146, 150, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 178, 448, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 186, 484, 65031, 65481] 0 (.node [4, 56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf) (.node [4, 56, 146, 190, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 256, 484, 65097, 65319] 86337 (.node [4, 56, 146, 256, 484, 65031, 65097] 86337 (.node [4, 56, 146, 256, 448, 65101, 65319] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 256, 484, 65031, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 260, 448, 65097, 65319] 86337 (.node [4, 56, 146, 258, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 288, 448, 65031, 65097] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLRR_ok : bank5LLLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLLR : Cache := .node [4, 56, 60, 146, 448, 65101, 65319] 86337 bank5LLLRL bank5LLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLLR_ok : bank5LLLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLRL_ok bank5LLLRR_ok
def bank5LLL : Cache := .node [2, 146, 292, 504, 65087, 65097, 65479] 86339 bank5LLLL bank5LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLL_ok : bank5LLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLLL_ok bank5LLLR_ok
def bank5LLRLL : Cache := (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65481] 86337 (.node [4, 56, 146, 288, 484, 65031, 65097] 90401 (.node [4, 56, 146, 288, 452, 65031, 65097] 86337 (.node [4, 56, 146, 288, 448, 65097, 65319] 86337 (.node [4, 56, 146, 288, 448, 65031, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 288, 480, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65241] 90433 .leaf .leaf))) (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65287] 86337 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 292, 502, 65031, 65481] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 294, 448, 65025, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 438, 484, 65031, 65481] 86339 (.node [4, 56, 146, 294, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65087, 65097] 86339 (.node [4, 56, 146, 294, 448, 65031, 65481] 86339 (.node [4, 56, 146, 294, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 294, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [4, 56, 146, 316, 484, 65031, 65481] 86339 (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 448, 470, 65097, 65319] 86337 (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65101, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 466, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 480, 65097, 65319] 86337 (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRLL_ok : bank5LLRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRLR : Cache := (.node [4, 56, 146, 448, 65029, 65097, 65319] 86337 (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65485] 86337 (.node [4, 56, 146, 448, 484, 65031, 65481] 86337 (.node [4, 56, 146, 448, 484, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 484, 65063, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 502, 65097, 65319] 86339 (.node [4, 56, 146, 448, 486, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 504, 65063, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65025, 65097, 65511] 86337 (.node [4, 56, 146, 448, 508, 65097, 65319] 86337 (.node [4, 56, 146, 448, 506, 65097, 65319] 91441 (.node [4, 56, 146, 448, 504, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65025, 65243, 65319] 86321 (.node [4, 56, 146, 448, 65025, 65101, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65027, 65097, 65319] 86337 .leaf .leaf)))) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65511] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65031, 65481, 65511] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [4, 56, 146, 448, 65089, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65129, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65149, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRLR_ok : bank5LLRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRL : Cache := .node [4, 56, 146, 448, 484, 65031, 65101] 86337 bank5LLRLL bank5LLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRL_ok : bank5LLRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRLL_ok bank5LLRLR_ok
def bank5LLRRL : Cache := (.node [4, 56, 146, 448, 65097, 65319, 65517] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 (.node [4, 56, 146, 448, 65097, 65287, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65247, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65275, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65097, 65319, 65487] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65471] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65485] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65499] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65495] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 .leaf .leaf)))) (.node [4, 56, 146, 448, 65101, 65247, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65463, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65529] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65527] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65519] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65343, 65511] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65101, 65149, 65319] 86337 (.node [4, 56, 146, 448, 65101, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65101, 65243, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 448, 65101, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65101, 65319, 65485] 86337 (.node [4, 56, 146, 448, 65101, 65319, 65481] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRRL_ok : bank5LLRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRRR : Cache := (.node [4, 56, 146, 480, 65097, 65319] 0 (.node [4, 56, 146, 466, 65097, 65319, 65479] 91441 (.node [4, 56, 146, 452, 504, 65097, 65319] 86337 (.node [4, 56, 146, 450, 486, 65031, 65097] 0 (.node [4, 56, 146, 450, 484, 65031, 65097] 0 (.node [4, 56, 146, 448, 65243, 65319, 65481] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 452, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 466, 484, 65097, 65319] 0 (.node [4, 56, 146, 466, 484, 65031, 65101] 0 (.node [4, 56, 146, 464, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 466, 65031, 65097, 65511] 91441 .leaf .leaf))) (.node [4, 56, 146, 480, 504, 65031, 65097] 0 (.node [4, 56, 146, 480, 484, 65031, 65097] 0 (.node [4, 56, 146, 466, 65097, 65319, 65511] 91441 (.node [4, 56, 146, 466, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 498, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097, 65479] 0 (.node [4, 56, 146, 480, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 480, 65031, 65097, 65511] 0 .leaf .leaf)))) (.node [4, 56, 146, 484, 65031, 65097, 65499] 86339 (.node [4, 56, 146, 484, 506, 65031, 65097] 0 (.node [4, 56, 146, 484, 504, 65031, 65101] 0 (.node [4, 56, 146, 484, 504, 65031, 65097] 86339 (.node [4, 56, 146, 484, 502, 65031, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 504, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 484, 65025, 65031, 65481] 86339 (.node [4, 56, 146, 484, 508, 65031, 65481] 86339 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65087, 65481] 86337 .leaf .leaf))) (.node [4, 56, 146, 484, 65031, 65481, 65487] 86339 (.node [4, 56, 146, 484, 65031, 65319, 65481] 98593 (.node [4, 56, 146, 484, 65031, 65175, 65481] 86339 (.node [4, 56, 146, 484, 65031, 65097, 65529] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 484, 65031, 65481, 65485] 86339 .leaf .leaf)) (.node [4, 56, 146, 484, 65031, 65481, 65511] 90401 (.node [4, 56, 146, 484, 65031, 65481, 65499] 86339 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65481, 65517] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRRR_ok : bank5LLRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LLRR : Cache := .node [4, 56, 146, 448, 65145, 65243, 65319] 90433 bank5LLRRL bank5LLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLRR_ok : bank5LLRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRRL_ok bank5LLRRR_ok
def bank5LLR : Cache := .node [4, 56, 146, 448, 65097, 65175, 65319] 86337 bank5LLRL bank5LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LLR_ok : bank5LLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLRL_ok bank5LLRR_ok
def bank5LL : Cache := .node [4, 56, 146, 288, 448, 65031, 65101] 86337 bank5LLL bank5LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LL_ok : bank5LL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LLL_ok bank5LLR_ok
def bank5LRLLL : Cache := (.node [4, 56, 292, 466, 484, 65031, 65101] 90433 (.node [4, 56, 186, 448, 65097, 65243, 65319] 90417 (.node [4, 56, 150, 186, 448, 65097, 65319] 91441 (.node [4, 56, 146, 504, 65097, 65319, 65479] 91441 (.node [4, 56, 146, 504, 65031, 65097, 65511] 0 (.node [4, 56, 146, 484, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 504, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [4, 56, 150, 466, 484, 65031, 65097] 86339 (.node [4, 56, 150, 448, 65097, 65243, 65319] 86337 (.node [4, 56, 150, 448, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 186, 448, 466, 65097, 65319] 91457 .leaf .leaf))) (.node [4, 56, 288, 448, 466, 65031, 65097] 86337 (.node [4, 56, 256, 466, 484, 65031, 65097] 86337 (.node [4, 56, 256, 448, 466, 65097, 65319] 86337 (.node [4, 56, 186, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 258, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 292, 448, 466, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf)))) (.node [4, 56, 438, 466, 484, 65031, 65097] 86339 (.node [4, 56, 292, 466, 65097, 65319, 65511] 91457 (.node [4, 56, 292, 466, 65031, 65097, 65517] 86339 (.node [4, 56, 292, 466, 65031, 65097, 65511] 0 (.node [4, 56, 292, 466, 484, 65097, 65319] 90433 .leaf .leaf) .leaf) (.node [4, 56, 292, 466, 65097, 65319, 65479] 91457 .leaf .leaf)) (.node [4, 56, 294, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 294, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 316, 466, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [4, 56, 448, 466, 484, 65097, 65319] 86337 (.node [4, 56, 448, 466, 484, 65031, 65097] 86337 (.node [4, 56, 448, 466, 470, 65097, 65319] 86337 (.node [4, 56, 448, 452, 466, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 484, 65031, 65101] 86337 .leaf .leaf)) (.node [4, 56, 448, 466, 506, 65097, 65319] 91457 (.node [4, 56, 448, 466, 504, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65025, 65097, 65319] 86337 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLLL_ok : bank5LRLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLLR : Cache := (.node [4, 56, 466, 484, 508, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65097, 65319, 65481] 86337 (.node [4, 56, 448, 466, 65097, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65145, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65101, 65319] 86337 (.node [4, 56, 448, 466, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 448, 466, 65097, 65319, 65463] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65391] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65097, 65319, 65479] 86337 .leaf .leaf))) (.node [4, 56, 452, 466, 65097, 65319] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65527] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65511] 86337 (.node [4, 56, 448, 466, 65097, 65319, 65499] 86337 .leaf .leaf) .leaf) (.node [4, 56, 448, 466, 65101, 65319] 86337 .leaf .leaf)) (.node [4, 56, 466, 484, 502, 65031, 65097] 86339 (.node [4, 56, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 466, 484, 506, 65031, 65097] 0 .leaf .leaf)))) (.node [4, 56, 466, 484, 65031, 65097, 65389] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65145] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65101] 86339 (.node [4, 56, 466, 484, 65031, 65087, 65097] 86337 (.node [4, 56, 466, 484, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 466, 484, 65031, 65097, 65243] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 466, 484, 65031, 65101] 0 (.node [4, 56, 466, 484, 65031, 65097, 65511] 0 (.node [4, 56, 466, 484, 65031, 65097, 65499] 86339 (.node [4, 56, 466, 484, 65031, 65097, 65495] 86339 .leaf .leaf) .leaf) (.node [4, 56, 466, 484, 65031, 65097, 65517] 86339 .leaf .leaf)) (.node [4, 56, 466, 65031, 65097, 65319, 65479] 91457 (.node [4, 56, 466, 484, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 466, 65031, 65097, 65319, 65511] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLLR_ok : bank5LRLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLL : Cache := .node [4, 56, 448, 466, 65031, 65097, 65319] 86337 bank5LRLLL bank5LRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLL_ok : bank5LRLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLLL_ok bank5LRLLR_ok
def bank5LRLRL : Cache := (.node [6, 56, 146, 292, 450, 65031, 65097] 86339 (.node [4, 146, 288, 312, 448, 65031, 65097] 86337 (.node [4, 60, 146, 288, 448, 65031, 65097] 86337 (.node [4, 56, 466, 65097, 65319, 65511] 91457 (.node [4, 56, 466, 65097, 65319, 65481] 86339 (.node [4, 56, 466, 65097, 65319, 65479] 91457 .leaf .leaf) .leaf) (.node [4, 60, 146, 186, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [4, 60, 146, 484, 504, 65031, 65097] 86339 (.node [4, 60, 146, 448, 65097, 65145, 65319] 86337 (.node [4, 60, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 146, 186, 448, 65097, 65145, 65319] 91441 .leaf .leaf))) (.node [4, 146, 448, 504, 65097, 65319, 65343] 86337 (.node [4, 146, 316, 484, 504, 65031, 65097] 86339 (.node [4, 146, 316, 448, 504, 65097, 65319] 86337 (.node [4, 146, 292, 504, 65087, 65097, 65479] 86337 .leaf .leaf) .leaf) (.node [4, 146, 448, 504, 65087, 65097, 65319] 86337 .leaf .leaf)) (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 146, 484, 504, 65031, 65087, 65097] 86337 .leaf .leaf) (.node [6, 56, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)))) (.node [8, 56, 146, 448, 65101, 65319] 86337 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 178, 292, 448, 65031, 65097] 86339 (.node [6, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf)) (.node [8, 56, 146, 448, 484, 65031, 65101] 86337 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) (.node [8, 56, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 (.node [16, 56, 130, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 (.node [8, 56, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf) (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLRL_ok : bank5LRLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLRR : Cache := (.node [16, 178, 186, 292, 448, 65031, 65097] 86339 (.node [16, 56, 292, 450, 486, 65031, 65097] 0 (.node [16, 56, 178, 292, 448, 65031, 65481] 86339 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [16, 56, 146, 448, 65097, 65101, 65319] 91441 .leaf .leaf) .leaf) (.node [16, 56, 178, 292, 448, 65031, 65113] 0 .leaf .leaf)) (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 (.node [16, 56, 178, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 178, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 292, 448, 498, 65031, 65097] 86339 .leaf .leaf))) (.node [16, 56, 292, 480, 498, 65031, 65097] 0 (.node [16, 56, 292, 450, 65031, 65097] 0 (.node [16, 56, 292, 450, 506, 65031, 65097] 0 (.node [16, 56, 292, 450, 504, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [16, 56, 292, 466, 65031, 65097, 65511] 0 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 506, 65031, 65097, 65479] 0 .leaf .leaf) (.node [16, 146, 292, 504, 65087, 65097, 65479] 86323 .leaf .leaf)))) (.node [16, 186, 292, 504, 65031, 65097, 65479] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 294, 448, 65031, 65097] 0 (.node [16, 178, 292, 448, 65031, 65087, 65097] 86339 (.node [16, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65511] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65391] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65097, 65175, 65479] 86323 .leaf .leaf))) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 448, 484, 65031, 65097] 0 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 260, 480, 65031, 65097] 90433 (.node [32, 56, 146, 260, 448, 65031, 65097] 86337 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLRR_ok : bank5LRLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRLR : Cache := .node [16, 56, 146, 448, 484, 65031, 65101] 91443 bank5LRLRL bank5LRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRLR_ok : bank5LRLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLRL_ok bank5LRLRR_ok
def bank5LRL : Cache := .node [4, 56, 466, 65031, 65097, 65511] 0 bank5LRLL bank5LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRL_ok : bank5LRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRLL_ok bank5LRLR_ok
def bank5LRRLL : Cache := (.node [32, 56, 146, 484, 498, 65031, 65097] 86339 (.node [32, 56, 146, 448, 504, 65031, 65101] 0 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 316, 450, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 484, 65031, 65101] 0 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 0 (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf)) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 452, 504, 65031, 65097] 94531 .leaf .leaf) (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)))) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 60, 146, 448, 504, 65031, 65097] 86339 (.node [32, 56, 292, 466, 65031, 65097, 65511] 86339 (.node [32, 56, 292, 466, 65031, 65097, 65479] 86339 (.node [32, 56, 292, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [32, 60, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [32, 146, 292, 504, 65087, 65097, 65479] 86339 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 484, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 .leaf .leaf)) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 294, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRLL_ok : bank5LRRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRLR : Cache := (.node [32, 146, 316, 466, 484, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 502, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf))) (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65391] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65517] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf)))) (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 146, 316, 484, 65031, 65097, 65481] 86339 (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 480, 498, 65031, 65097] 98627 (.node [32, 146, 316, 480, 484, 65031, 65097] 98627 .leaf .leaf) .leaf) (.node [32, 146, 316, 480, 65031, 65097, 65479] 98627 .leaf .leaf)) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 504, 65031, 65097, 65479] 98627 .leaf .leaf) (.node [34, 56, 186, 292, 448, 65097, 65175] 0 .leaf .leaf))) (.node [36, 56, 146, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 484, 65031, 65097] 86339 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 146, 186, 316, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [36, 56, 146, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [40, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [40, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [42, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRLR_ok : bank5LRRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRL : Cache := .node [32, 146, 316, 448, 480, 65031, 65097] 86339 bank5LRRLL bank5LRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRL_ok : bank5LRRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRLL_ok bank5LRRLR_ok
def bank5LRRRL : Cache := (.node [56, 60, 292, 466, 484, 65031, 65097] 86339 (.node [56, 60, 146, 448, 484, 65031, 65101] 86339 (.node [56, 60, 146, 288, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 146, 292, 316, 448, 65031, 65097] 86339 (.node [48, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 150, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [56, 60, 146, 294, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 484, 65031, 65481] 86339 (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf))) (.node [56, 60, 146, 448, 65101, 65319] 0 (.node [56, 60, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65511] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 448, 65097, 65319, 65479] 86339 .leaf .leaf)) (.node [56, 60, 146, 484, 504, 65031, 65097] 86339 (.node [56, 60, 146, 466, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 60, 146, 484, 65031, 65481] 86339 .leaf .leaf)))) (.node [56, 64, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 (.node [56, 60, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 448, 65097, 65101, 65319] 86337 (.node [56, 64, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 448, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 (.node [56, 72, 146, 292, 448, 65031, 65101] 86337 (.node [56, 68, 146, 448, 484, 65031, 65101] 86337 (.node [56, 68, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 72, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 .leaf .leaf) (.node [56, 128, 146, 292, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRRL_ok : bank5LRRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRRR : Cache := (.node [56, 144, 146, 292, 448, 65031, 65097] 86323 (.node [56, 130, 292, 448, 65097, 65175] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 (.node [56, 130, 146, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 128, 146, 448, 65097, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 130, 146, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 130, 186, 292, 448, 65097, 65175] 86339 (.node [56, 130, 146, 292, 480, 65031, 65097] 0 (.node [56, 130, 146, 292, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf))) (.node [56, 130, 292, 466, 65031, 65097, 65319] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 130, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 130, 292, 466, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 130, 292, 504, 65031, 65097, 65495] 90433 (.node [56, 130, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [56, 130, 292, 504, 65097, 65175, 65479] 0 .leaf .leaf)))) (.node [56, 146, 150, 292, 484, 65031, 65481] 86339 (.node [56, 144, 292, 506, 65031, 65097, 65479] 0 (.node [56, 144, 292, 450, 504, 65031, 65097] 0 (.node [56, 144, 146, 292, 450, 65031, 65097] 91443 (.node [56, 144, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf) (.node [56, 144, 292, 450, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 146, 148, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 150, 466, 484, 65031, 65097] 86339 (.node [56, 146, 150, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 150, 448, 484, 65097, 65319] 86339 (.node [56, 146, 150, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 150, 448, 65101, 65319] 91441 .leaf .leaf)) (.node [56, 146, 150, 484, 65031, 65481] 86339 (.node [56, 146, 150, 484, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 162, 292, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRRR_ok : bank5LRRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5LRRR : Cache := .node [56, 128, 146, 448, 484, 65031, 65101] 86337 bank5LRRRL bank5LRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRRR_ok : bank5LRRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRRL_ok bank5LRRRR_ok
def bank5LRR : Cache := .node [48, 56, 146, 292, 448, 65031, 65097] 86339 bank5LRRL bank5LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LRR_ok : bank5LRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRRL_ok bank5LRRR_ok
def bank5LR : Cache := .node [32, 56, 146, 292, 448, 65031, 65101] 90433 bank5LRL bank5LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5LR_ok : bank5LR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LRL_ok bank5LRR_ok
def bank5L : Cache := .node [4, 56, 146, 484, 65031, 65481, 65529] 86339 bank5LL bank5LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5L_ok : bank5L.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5LL_ok bank5LR_ok
def bank5RLLLL : Cache := (.node [56, 146, 256, 292, 486, 65031, 65097] 86339 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 65031, 65113] 0 (.node [56, 146, 178, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 182, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65097, 65159] 86339 (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 146, 186, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 190, 448, 484, 65031, 65097] 86323 (.node [56, 146, 186, 448, 65101, 65319] 0 (.node [56, 146, 186, 448, 65097, 65101, 65319] 0 (.node [56, 146, 186, 448, 484, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 260, 448, 65031, 65319, 65481] 86337 (.node [56, 146, 260, 292, 480, 65031, 65097] 90433 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65097, 65101, 65319] 86337 (.node [56, 146, 256, 448, 484, 65031, 65101] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 292, 448, 65031, 65097] 86337 .leaf .leaf)) (.node [56, 146, 260, 448, 65031, 65097, 65511] 86337 (.node [56, 146, 260, 448, 65031, 65097, 65319] 86337 .leaf .leaf) (.node [56, 146, 260, 448, 65031, 65319, 65357] 86337 .leaf .leaf))) (.node [56, 146, 260, 480, 65031, 65097, 65479] 0 (.node [56, 146, 260, 448, 65097, 65175, 65319] 86337 (.node [56, 146, 260, 448, 65097, 65103, 65319] 86337 (.node [56, 146, 260, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 260, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 288, 292, 448, 65031, 65097] 86339 (.node [56, 146, 260, 504, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 288, 292, 448, 65031, 65101] 90433 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLLL_ok : bank5RLLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLLR : Cache := (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 288, 508, 65031, 65097, 65479] 90401 (.node [56, 146, 288, 448, 508, 65031, 65097] 86339 (.node [56, 146, 288, 448, 452, 65031, 65097] 86337 (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 288, 292, 452, 65031, 65097] 90401 .leaf .leaf) .leaf) (.node [56, 146, 288, 448, 504, 65031, 65101] 0 .leaf .leaf)) (.node [56, 146, 288, 452, 504, 65031, 65097] 94531 (.node [56, 146, 288, 448, 65031, 65101] 0 (.node [56, 146, 288, 448, 65031, 65097, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 288, 452, 65031, 65097] 90401 .leaf .leaf))) (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65031, 65113] 0 (.node [56, 146, 292, 294, 448, 65031, 65101] 0 (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 310, 448, 65031, 65097] 86339 (.node [56, 146, 292, 300, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 (.node [56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLLR_ok : bank5RLLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLL : Cache := .node [56, 146, 288, 292, 450, 65031, 65097] 0 bank5RLLLL bank5RLLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLL_ok : bank5RLLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLLL_ok bank5RLLLR_ok
def bank5RLLRL : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65159] 86339 (.node [56, 146, 292, 448, 506, 65031, 65101] 0 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 502, 65031, 65101] 86339 (.node [56, 146, 292, 448, 486, 65097, 65175] 86339 (.node [56, 146, 292, 448, 484, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65101, 65319] 0 (.node [56, 146, 292, 448, 504, 65031, 65485] 86339 (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 (.node [56, 146, 292, 448, 510, 65031, 65097] 86323 (.node [56, 146, 292, 448, 508, 65031, 65101] 86339 (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65287] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65407] 86323 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65527] 86337 (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLRL_ok : bank5RLLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLRR : Cache := (.node [56, 146, 292, 448, 65031, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65391] 91443 (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65533] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65517] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65511] 0 (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65357] 0 .leaf .leaf)))) (.node [56, 146, 292, 448, 65097, 65175, 65287] 86339 (.node [56, 146, 292, 448, 65097, 65159] 86339 (.node [56, 146, 292, 448, 65047, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65159, 65319] 86339 (.node [56, 146, 292, 448, 65097, 65159, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65159, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65175, 65519] 86323 (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 (.node [56, 146, 292, 448, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 (.node [56, 146, 292, 448, 65097, 65215, 65479] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65101, 65319] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLRR_ok : bank5RLLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLLR : Cache := .node [56, 146, 292, 448, 65031, 65101, 65247] 86339 bank5RLLRL bank5RLLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLLR_ok : bank5RLLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLRL_ok bank5RLLRR_ok
def bank5RLL : Cache := .node [56, 146, 292, 448, 484, 65031, 65485] 86339 bank5RLLL bank5RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLL_ok : bank5RLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLLL_ok bank5RLLR_ok
def bank5RLRLL : Cache := (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 504, 65097, 65175] 0 (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65101, 65319, 65511] 0 (.node [56, 146, 292, 448, 65101, 65319, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65175, 65391, 65481] 86323 .leaf .leaf)) (.node [56, 146, 292, 450, 502, 65031, 65097] 86339 (.node [56, 146, 292, 450, 486, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 508, 65031, 65097] 91443 (.node [56, 146, 292, 450, 506, 65097, 65175] 0 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 510, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 .leaf .leaf)))) (.node [56, 146, 292, 450, 65031, 65097, 65519] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 452, 504, 65031, 65101] 0 (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65531] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65529] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 452, 506, 65031, 65097] 0 (.node [56, 146, 292, 452, 504, 65031, 65485] 0 .leaf .leaf) (.node [56, 146, 292, 452, 65031, 65097, 65529] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRLL_ok : bank5RLRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRLR : Cache := (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 466, 65031, 65097, 65519] 86339 (.node [56, 146, 292, 466, 486, 65031, 65097] 86339 (.node [56, 146, 292, 466, 484, 65031, 65101] 0 (.node [56, 146, 292, 464, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 466, 65097, 65175, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 502, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 480, 65031, 65089, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 506, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65495] 90433 (.node [56, 146, 292, 480, 65031, 65097, 65487] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 146, 292, 480, 65087, 65097, 65479] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65531] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65527] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65519] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65063, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 480, 65097, 65175, 65511] 0 (.node [56, 146, 292, 480, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 484, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRLR_ok : bank5RLRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRL : Cache := .node [56, 146, 292, 464, 65031, 65097, 65479] 86339 bank5RLRLL bank5RLRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRL_ok : bank5RLRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRLL_ok bank5RLRLR_ok
def bank5RLRRL : Cache := (.node [56, 146, 292, 504, 65097, 65175, 65511] 0 (.node [56, 146, 292, 504, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 486, 65031, 65097, 65483] 86339 (.node [56, 146, 292, 486, 504, 65031, 65097] 86339 (.node [56, 146, 292, 484, 65031, 65481, 65485] 86339 (.node [56, 146, 292, 484, 504, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 486, 506, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 498, 65031, 65097, 65513] 86339 (.node [56, 146, 292, 498, 65031, 65097, 65511] 0 (.node [56, 146, 292, 498, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 504, 65047, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65241, 65479] 0 (.node [56, 146, 292, 504, 65031, 65113, 65479] 0 (.node [56, 146, 292, 504, 65031, 65101, 65479] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 504, 65031, 65357, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65097, 65159, 65479] 86339 (.node [56, 146, 292, 504, 65063, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 504, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 146, 294, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 506, 65097, 65175, 65479] 0 (.node [56, 146, 292, 506, 65031, 65097, 65511] 0 (.node [56, 146, 292, 506, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65097, 65215, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 506, 65087, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 294, 316, 448, 65031, 65481] 86339 (.node [56, 146, 294, 308, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 294, 316, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 294, 448, 65031, 65101] 0 (.node [56, 146, 294, 448, 65031, 65097, 65101] 86339 (.node [56, 146, 294, 448, 508, 65031, 65097] 86339 (.node [56, 146, 294, 448, 484, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 294, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [56, 146, 300, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 294, 448, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRRL_ok : bank5RLRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRRR : Cache := (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 450, 486, 65031, 65097] 0 (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 486, 65031, 65097] 86339 (.node [56, 146, 316, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65481, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65097, 65175, 65511] 0 .leaf .leaf))) (.node [56, 146, 316, 480, 65031, 65097, 65511] 0 (.node [56, 146, 316, 480, 65031, 65097] 0 (.node [56, 146, 316, 480, 498, 65031, 65097] 0 (.node [56, 146, 316, 466, 65031, 65097, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 480, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 438, 448, 484, 65031, 65101] 86339 (.node [56, 146, 316, 504, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 448, 452, 484, 65031, 65101] 86337 .leaf .leaf)))) (.node [56, 146, 448, 484, 508, 65031, 65101] 86339 (.node [56, 146, 448, 466, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 452, 65101, 65319] 86337 (.node [56, 146, 448, 452, 65097, 65101, 65319] 86337 (.node [56, 146, 448, 452, 65031, 65097, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 466, 484, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 502, 65031, 65101] 86339 (.node [56, 146, 448, 466, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 448, 484, 504, 65031, 65101] 86339 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65101, 65149] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 (.node [56, 146, 448, 484, 65031, 65087, 65101] 86337 (.node [56, 146, 448, 484, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65103] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65101, 65247] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65175] 86339 .leaf .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65319] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRRR_ok : bank5RLRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RLRR : Cache := .node [56, 146, 308, 448, 65031, 65097, 65511] 86339 bank5RLRRL bank5RLRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLRR_ok : bank5RLRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRRL_ok bank5RLRRR_ok
def bank5RLR : Cache := .node [56, 146, 292, 484, 504, 65031, 65097] 86339 bank5RLRL bank5RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RLR_ok : bank5RLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLRL_ok bank5RLRR_ok
def bank5RL : Cache := .node [56, 146, 292, 448, 65101, 65319, 65391] 91443 bank5RLL bank5RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RL_ok : bank5RL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RLL_ok bank5RLR_ok
def bank5RRLLL : Cache := (.node [56, 146, 448, 65029, 65097, 65319] 86339 (.node [56, 146, 448, 484, 65101, 65319] 0 (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65511] 0 (.node [56, 146, 448, 484, 65031, 65101, 65485] 86339 (.node [56, 146, 448, 484, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65101, 65517] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 484, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65097, 65175, 65391] 86323 .leaf .leaf))) (.node [56, 146, 448, 508, 65031, 65097, 65511] 86339 (.node [56, 146, 448, 504, 65101, 65319] 0 (.node [56, 146, 448, 504, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 504, 65031, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 448, 65025, 65101, 65319] 86339 (.node [56, 146, 448, 65025, 65097, 65101, 65319] 86339 .leaf .leaf) (.node [56, 146, 448, 65029, 65097, 65101, 65319] 86339 .leaf .leaf)))) (.node [56, 146, 448, 65031, 65101, 65319, 65511] 0 (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65511] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65029, 65101, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65031, 65097, 65319, 65357] 86339 .leaf .leaf)) (.node [56, 146, 448, 65031, 65101, 65319] 0 (.node [56, 146, 448, 65031, 65097, 65405, 65511] 86339 .leaf .leaf) (.node [56, 146, 448, 65031, 65101, 65319, 65479] 0 .leaf .leaf))) (.node [56, 146, 448, 65097, 65101, 65149, 65319] 86339 (.node [56, 146, 448, 65031, 65319, 65357, 65479] 0 (.node [56, 146, 448, 65031, 65319, 65357] 0 (.node [56, 146, 448, 65031, 65101, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65145, 65319] 86339 .leaf .leaf)) (.node [56, 146, 448, 65097, 65101, 65247, 65319] 86339 (.node [56, 146, 448, 65097, 65101, 65243, 65319] 86339 .leaf .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLLL_ok : bank5RRLLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLLR : Cache := (.node [56, 146, 448, 65101, 65319, 65485] 0 (.node [56, 146, 448, 65101, 65149, 65319] 91441 (.node [56, 146, 448, 65097, 65101, 65319, 65485] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65479] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65097, 65101, 65319, 65391] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 448, 65097, 65175, 65389, 65511] 86339 (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 448, 65097, 65101, 65319, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65145, 65319] 91441 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65391] 91441 (.node [56, 146, 448, 65101, 65319] 0 (.node [56, 146, 448, 65101, 65247, 65319] 0 (.node [56, 146, 448, 65101, 65243, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65343] 86337 .leaf .leaf)) (.node [56, 146, 448, 65101, 65319, 65479] 0 (.node [56, 146, 448, 65101, 65319, 65463] 86337 .leaf .leaf) (.node [56, 146, 448, 65101, 65319, 65481] 86339 .leaf .leaf)))) (.node [56, 146, 480, 484, 498, 65031, 65097] 86339 (.node [56, 146, 466, 470, 484, 65031, 65097] 86339 (.node [56, 146, 452, 484, 504, 65031, 65097] 86339 (.node [56, 146, 450, 486, 65031, 65097, 65389] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 0 .leaf .leaf) .leaf) (.node [56, 146, 452, 504, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65101] 0 (.node [56, 146, 466, 484, 65031, 65097, 65101] 86339 .leaf .leaf) (.node [56, 146, 466, 65031, 65097, 65389, 65511] 86339 .leaf .leaf))) (.node [56, 146, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 480, 484, 65031, 65097, 65511] 86339 (.node [56, 146, 480, 484, 65031, 65097, 65479] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 480, 498, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 480, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 480, 65031, 65097, 65389, 65479] 86339 .leaf .leaf) (.node [56, 146, 484, 498, 65031, 65097] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLLR_ok : bank5RRLLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLL : Cache := .node [56, 146, 448, 65097, 65101, 65319, 65343] 86337 bank5RRLLL bank5RRLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLL_ok : bank5RRLL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLLL_ok bank5RRLLR_ok
def bank5RRLRL : Cache := (.node [56, 178, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 150, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 504, 508, 65031, 65097, 65511] 0 (.node [56, 146, 484, 504, 65031, 65101] 0 (.node [56, 146, 484, 504, 65031, 65097, 65101] 86339 (.node [56, 146, 484, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65481, 65485] 86339 .leaf .leaf)) (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 150, 178, 292, 448, 65031, 65097] 86339 (.node [56, 146, 504, 65031, 65097, 65389, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 150, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 178, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 178, 292, 448, 464, 65031, 65097] 86339 (.node [56, 150, 466, 484, 65031, 65097] 86339 (.node [56, 150, 292, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 178, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [56, 178, 292, 448, 65031, 65097, 65495] 86339 (.node [56, 178, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf) (.node [56, 178, 292, 448, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 186, 292, 448, 65097, 65159, 65175] 86339 (.node [56, 178, 448, 65031, 65097, 65175, 65389] 86339 (.node [56, 178, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 178, 292, 448, 65097, 65175, 65319] 0 (.node [56, 178, 292, 448, 65097, 65103, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 178, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 294, 448, 65097, 65175] 0 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65113] 0 .leaf .leaf))) (.node [56, 186, 292, 466, 65031, 65097, 65511] 0 (.node [56, 186, 292, 448, 65097, 65175, 65487] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65391] 86323 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [56, 186, 292, 504, 65097, 65175, 65479] 0 (.node [56, 186, 292, 466, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 186, 292, 506, 65097, 65175, 65479] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLRL_ok : bank5RRLRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLRR : Cache := (.node [56, 292, 448, 466, 65097, 65175, 65511] 86339 (.node [56, 292, 448, 450, 466, 65097, 65175] 86339 (.node [56, 292, 294, 448, 466, 65097, 65175] 86339 (.node [56, 260, 448, 466, 65031, 65097, 65319] 86337 (.node [56, 258, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 258, 292, 466, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 260, 466, 65031, 65097, 65319, 65479] 91457 .leaf .leaf)) (.node [56, 292, 316, 466, 65031, 65097, 65511] 99651 (.node [56, 292, 316, 450, 65097, 65175] 0 (.node [56, 292, 294, 448, 65097, 65175, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 292, 438, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 504, 65031, 65101] 86339 (.node [56, 292, 448, 466, 484, 65031, 65101] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 466, 65097, 65099, 65175] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65097, 65175, 65391] 86323 .leaf .leaf)))) (.node [56, 292, 450, 466, 65097, 65175] 0 (.node [56, 292, 450, 466, 506, 65031, 65097] 86339 (.node [56, 292, 450, 466, 486, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65097, 65175, 65479] 86339 (.node [56, 292, 448, 498, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 466, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 292, 450, 466, 65031, 65097, 65319] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 450, 466, 65031, 65097, 65511] 86339 .leaf .leaf))) (.node [56, 292, 450, 504, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 486, 65097, 65175] 0 (.node [56, 292, 450, 486, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 486, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 450, 504, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 292, 450, 506, 65031, 65097, 65175] 0 (.node [56, 292, 450, 504, 65097, 65175] 0 .leaf .leaf) (.node [56, 292, 450, 506, 65031, 65097, 65243] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLRR_ok : bank5RRLRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRLR : Cache := .node [56, 256, 292, 466, 65031, 65097, 65511] 86339 bank5RRLRL bank5RRLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRLR_ok : bank5RRLR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLRL_ok bank5RRLRR_ok
def bank5RRL : Cache := .node [56, 146, 484, 504, 508, 65031, 65097] 86339 bank5RRLL bank5RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRL_ok : bank5RRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRLL_ok bank5RRLR_ok
def bank5RRRLL : Cache := (.node [56, 292, 466, 65031, 65097, 65319, 65487] 86339 (.node [56, 292, 466, 65025, 65031, 65097, 65479] 86339 (.node [56, 292, 466, 484, 65031, 65097, 65101] 86339 (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 (.node [56, 292, 450, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 292, 466, 502, 65031, 65097, 65511] 86339 (.node [56, 292, 466, 486, 65031, 65097] 86339 (.node [56, 292, 466, 484, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 292, 466, 506, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65145, 65511] 86339 (.node [56, 292, 466, 65031, 65089, 65097, 65511] 86339 (.node [56, 292, 466, 65031, 65087, 65097, 65511] 86339 (.node [56, 292, 466, 65025, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65103, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65243, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65175, 65511] 0 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65287, 65479] 86339 .leaf .leaf)))) (.node [56, 292, 466, 65031, 65097, 65463, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65389, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65343, 65479] 86339 (.node [56, 292, 466, 65031, 65097, 65319, 65519] 86339 (.node [56, 292, 466, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65343, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65391, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65391, 65479] 86339 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65463, 65479] 86339 .leaf .leaf))) (.node [56, 292, 466, 65031, 65097, 65511] 86339 (.node [56, 292, 466, 65031, 65097, 65495, 65511] 0 (.node [56, 292, 466, 65031, 65097, 65479, 65527] 86339 (.node [56, 292, 466, 65031, 65097, 65479, 65511] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65499, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65511, 65527] 86339 (.node [56, 292, 466, 65031, 65097, 65511, 65519] 86339 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65519] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRLL_ok : bank5RRRLL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRLR : Cache := (.node [56, 316, 466, 65031, 65097, 65511] 99651 (.node [56, 292, 506, 65031, 65097, 65243, 65479] 86339 (.node [56, 292, 466, 65097, 65175, 65511] 0 (.node [56, 292, 466, 65097, 65175, 65319, 65479] 95555 (.node [56, 292, 466, 65097, 65103, 65319, 65511] 86339 (.node [56, 292, 466, 65097, 65103, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 292, 466, 65097, 65175, 65319, 65511] 0 .leaf .leaf)) (.node [56, 292, 504, 506, 65097, 65175, 65479] 0 (.node [56, 292, 480, 498, 65031, 65097, 65243] 86339 (.node [56, 292, 480, 498, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 506, 65031, 65097, 65175, 65479] 0 .leaf .leaf))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 294, 316, 448, 466, 65031, 65097] 86339 (.node [56, 292, 506, 65097, 65175, 65479] 0 (.node [56, 292, 506, 65031, 65097, 65479, 65495] 0 .leaf .leaf) .leaf) (.node [56, 294, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)) (.node [56, 316, 466, 65031, 65097, 65319, 65479] 95555 (.node [56, 316, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf) (.node [56, 316, 466, 65031, 65097, 65319, 65511] 99651 .leaf .leaf)))) (.node [56, 466, 65031, 65097, 65389, 65511] 86339 (.node [56, 466, 484, 65031, 65097, 65101] 86339 (.node [56, 448, 466, 65101, 65319] 0 (.node [56, 448, 466, 65097, 65101, 65319] 86339 (.node [56, 448, 466, 484, 65031, 65101] 86339 .leaf .leaf) .leaf) (.node [56, 466, 470, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 466, 65031, 65097, 65319, 65389, 65479] 86339 (.node [56, 466, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 466, 65031, 65097, 65319, 65389, 65511] 86339 .leaf .leaf))) (.node [60, 146, 186, 448, 484, 65031, 65097] 86339 (.node [60, 146, 178, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [58, 146, 292, 450, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [60, 146, 288, 448, 65031, 65097] 86339 (.node [60, 146, 288, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [60, 146, 292, 448, 504, 65031, 65101] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRLR_ok : bank5RRRLR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRL : Cache := .node [56, 292, 466, 65087, 65097, 65319, 65479] 86339 bank5RRRLL bank5RRRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRL_ok : bank5RRRL.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRLL_ok bank5RRRLR_ok
def bank5RRRRL : Cache := (.node [146, 288, 316, 504, 65031, 65097, 65479] 0 (.node [146, 178, 316, 448, 65031, 65097, 65389] 86339 (.node [60, 146, 484, 504, 65031, 65097] 86339 (.node [60, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [60, 146, 292, 484, 504, 65031, 65097] 86339 (.node [60, 146, 292, 452, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [60, 146, 448, 504, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 178, 316, 448, 484, 65031, 65097] 86339 (.node [144, 146, 292, 504, 65087, 65097, 65479] 86323 (.node [130, 146, 292, 504, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 178, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 292, 504, 65087, 65097, 65479] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 (.node [146, 186, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 186, 294, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 260, 292, 504, 65087, 65097, 65479] 86337 (.node [146, 186, 316, 448, 65031, 65097, 65511] 0 .leaf .leaf) (.node [146, 288, 292, 504, 65087, 65097, 65479] 86339 .leaf .leaf)))) (.node [146, 292, 316, 480, 498, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 292, 316, 448, 498, 65031, 65097] 86339 (.node [146, 292, 312, 504, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 504, 65031, 65101] 86339 .leaf .leaf)) (.node [146, 292, 316, 450, 506, 65031, 65097] 0 (.node [146, 292, 316, 450, 504, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 316, 452, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [146, 292, 316, 504, 65031, 65097, 65511] 0 (.node [146, 292, 316, 480, 65031, 65097, 65511] 0 (.node [146, 292, 316, 480, 65031, 65097, 65479] 0 (.node [146, 292, 316, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 504, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [146, 292, 316, 504, 65097, 65175, 65479] 0 (.node [146, 292, 316, 504, 65087, 65097, 65479] 86339 .leaf .leaf) (.node [146, 292, 316, 506, 65031, 65097, 65479] 0 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRRL_ok : bank5RRRRL.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRRR : Cache := (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 (.node [146, 292, 504, 65087, 65097, 65479, 65495] 86339 (.node [146, 292, 504, 65031, 65087, 65097, 65511] 86339 (.node [146, 292, 504, 506, 65087, 65097, 65479] 86339 (.node [146, 292, 452, 504, 65031, 65087, 65097] 86337 (.node [146, 292, 450, 504, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 508, 65087, 65097, 65479] 86339 .leaf .leaf)) (.node [146, 292, 504, 65087, 65097, 65175, 65479] 86339 (.node [146, 292, 504, 65031, 65097, 65343, 65511] 86339 (.node [146, 292, 504, 65031, 65097, 65343, 65479] 86339 .leaf .leaf) .leaf) (.node [146, 292, 504, 65087, 65097, 65319, 65479] 86339 .leaf .leaf))) (.node [146, 316, 448, 480, 65031, 65097] 86339 (.node [146, 294, 316, 448, 65031, 65097, 65145] 86339 (.node [146, 294, 316, 448, 504, 65031, 65097] 86339 (.node [146, 292, 504, 65087, 65097, 65479, 65511] 86339 .leaf .leaf) .leaf) (.node [146, 316, 448, 480, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 316, 448, 484, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [146, 316, 448, 504, 65031, 65097, 65511] 86339 .leaf .leaf)))) (.node [146, 316, 504, 65031, 65097, 65319, 65511] 0 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 498, 65031, 65097] 0 (.node [146, 316, 480, 484, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65511] 86305 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097, 65511] 0 (.node [146, 316, 480, 65031, 65097, 65479] 0 .leaf .leaf) (.node [146, 316, 504, 65031, 65097, 65319, 65479] 0 .leaf .leaf))) (.node [178, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [178, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 504, 65031, 65097, 65511] 0 (.node [146, 316, 504, 65031, 65097, 65479, 65511] 0 .leaf .leaf) .leaf) (.node [178, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 316, 448, 65097, 65175, 65479] 0 .leaf .leaf) (.node [186, 292, 448, 65097, 65145, 65175, 65479] 86339 .leaf .leaf)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRRR_ok : bank5RRRRR.inspect (audit T ps 4 bank4)=true := by decide +kernel
def bank5RRRR : Cache := .node [146, 292, 448, 504, 65031, 65087, 65101] 86337 bank5RRRRL bank5RRRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRRR_ok : bank5RRRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRRL_ok bank5RRRRR_ok
def bank5RRR : Cache := .node [60, 146, 292, 448, 506, 65031, 65097] 86339 bank5RRRL bank5RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RRR_ok : bank5RRR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRRL_ok bank5RRRR_ok
def bank5RR : Cache := .node [56, 292, 450, 506, 65097, 65175] 0 bank5RRL bank5RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5RR_ok : bank5RR.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RRL_ok bank5RRR_ok
def bank5R : Cache := .node [56, 146, 448, 484, 65031, 65101, 65389] 86339 bank5RL bank5RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5R_ok : bank5R.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5RL_ok bank5RR_ok
def bank5 : Cache := .node [56, 146, 178, 292, 448, 65031, 65097] 86339 bank5L bank5R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank5_ok : bank5.inspect (audit T ps 4 bank4)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank5L_ok bank5R_ok
theorem safe5 : knownSafe T 5 bank5 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 bank5_ok
def bank6LLLL : Cache := (.node [2, 56, 292, 448, 466, 65097, 65175] 0 (.node [2, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [2, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 448, 484, 65031, 65097] 0 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 4, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 504, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 450, 486, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [2, 56, 146, 292, 450, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) (.node [4, 8, 56, 146, 448, 484, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 16, 56, 146, 448, 484, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 .leaf .leaf))) (.node [4, 32, 56, 146, 448, 65097, 65319] 0 (.node [4, 32, 56, 146, 448, 504, 65031, 65097] 0 (.node [4, 32, 56, 146, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 60, 146, 448, 484, 65031, 65097] 86339 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLLL_ok : bank6LLLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLLR : Cache := (.node [4, 56, 146, 186, 448, 65097, 65319] 0 (.node [4, 56, 144, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 72, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 64, 146, 448, 484, 65031, 65097] 86337 (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 128, 146, 448, 484, 65031, 65097] 86337 (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf))) (.node [4, 56, 146, 178, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 150, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 91441 .leaf .leaf)) (.node [4, 56, 146, 186, 448, 484, 65031, 65097] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 288, 448, 65031, 65097] 0 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 (.node [4, 56, 146, 256, 292, 484, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 .leaf .leaf) (.node [4, 56, 146, 256, 448, 484, 65031, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 288, 292, 448, 65031, 65097] 90433 (.node [4, 56, 146, 256, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 288, 448, 504, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 294, 448, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLLR_ok : bank6LLLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLL : Cache := .node [4, 56, 60, 146, 448, 65097, 65319] 0 bank6LLLL bank6LLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLL_ok : bank6LLL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLLL_ok bank6LLLR_ok
def bank6LLRL : Cache := (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [4, 56, 146, 292, 448, 506, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 484, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 484, 65031, 65481] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 502, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 504, 65031, 65481] 86339 (.node [4, 56, 146, 292, 448, 504, 65031, 65101] 0 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65517] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65391] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65529] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65097, 65319, 65479] 0 (.node [4, 56, 146, 292, 448, 65097, 65319, 65391] 0 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLRL_ok : bank6LLRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLRR : Cache := (.node [4, 56, 146, 448, 484, 504, 65031, 65097] 86339 (.node [4, 56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 484, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 466, 484, 65031, 65097] 0 (.node [4, 56, 146, 292, 452, 504, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 292, 484, 504, 65031, 65097] 0 .leaf .leaf)) (.node [4, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [4, 56, 146, 292, 484, 65031, 65481] 0 .leaf .leaf) (.node [4, 56, 146, 294, 448, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 146, 448, 466, 484, 65031, 65097] 86339 (.node [4, 56, 146, 448, 452, 484, 65031, 65097] 86337 (.node [4, 56, 146, 438, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 502, 65031, 65097] 86339 (.node [4, 56, 146, 448, 466, 65097, 65319] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 484, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 448, 484, 508, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65087, 65097] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65103] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65101] 86339 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 484, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 448, 484, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLRR_ok : bank6LLRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LLR : Cache := .node [4, 56, 146, 292, 448, 65097, 65319, 65511] 0 bank6LLRL bank6LLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LLR_ok : bank6LLR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLRL_ok bank6LLRR_ok
def bank6LL : Cache := .node [4, 56, 146, 292, 448, 484, 65031, 65101] 0 bank6LLL bank6LLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LL_ok : bank6LL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LLL_ok bank6LLR_ok
def bank6LRLL : Cache := (.node [4, 56, 146, 448, 65097, 65243, 65319] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65101] 0 (.node [4, 56, 146, 448, 484, 65031, 65097, 65517] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 484, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 504, 65097, 65319] 0 (.node [4, 56, 146, 448, 504, 65031, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65025, 65097, 65319] 86339 .leaf .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319, 65479] 0 (.node [4, 56, 146, 448, 65031, 65097, 65319, 65391] 91441 .leaf .leaf) (.node [4, 56, 146, 448, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319] 91441 (.node [4, 56, 146, 448, 65097, 65101, 65319] 0 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65101, 65319] 0 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65391] 91441 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86339 (.node [4, 56, 146, 448, 65097, 65319, 65479] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65511] 0 .leaf .leaf))) (.node [4, 56, 146, 484, 65031, 65481] 0 (.node [4, 56, 146, 484, 504, 65031, 65097] 0 (.node [4, 56, 146, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 484, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [4, 56, 292, 448, 466, 504, 65031, 65097] 86339 (.node [4, 56, 292, 448, 466, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRLL_ok : bank6LRLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRLR : Cache := (.node [8, 56, 146, 292, 504, 65031, 65097, 65479] 86339 (.node [6, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [4, 56, 466, 484, 65031, 65097] 0 (.node [4, 56, 448, 466, 484, 65031, 65097] 86339 (.node [4, 56, 292, 466, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 0 .leaf .leaf)) (.node [4, 146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [4, 60, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [4, 146, 292, 448, 504, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [8, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65391] 86339 .leaf .leaf) .leaf))) (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [16, 56, 146, 292, 294, 448, 65031, 65097] 0 (.node [16, 56, 146, 178, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [16, 56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65511] 0 .leaf .leaf) (.node [16, 56, 178, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRLR_ok : bank6LRLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRL : Cache := .node [4, 56, 292, 448, 466, 65031, 65097] 86339 bank6LRLL bank6LRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRL_ok : bank6LRL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRLL_ok bank6LRLR_ok
def bank6LRRL : Cache := (.node [56, 64, 146, 178, 292, 448, 65031, 65097] 86339 (.node [40, 56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 0 (.node [32, 56, 146, 292, 480, 65031, 65097, 65479] 0 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) (.node [32, 56, 146, 292, 504, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [40, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [40, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 60, 146, 292, 448, 504, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [48, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 60, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 60, 146, 448, 484, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 64, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 64, 146, 292, 448, 65031, 65097, 65391] 86323 .leaf .leaf)) (.node [56, 128, 146, 178, 292, 448, 65031, 65097] 86339 (.node [56, 72, 146, 292, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 130, 146, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 448, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 130, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 130, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRRL_ok : bank6LRRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRRR : Cache := (.node [56, 146, 178, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 178, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 484, 65031, 65097] 86339 (.node [56, 144, 146, 292, 504, 65031, 65097, 65479] 0 .leaf .leaf) (.node [56, 146, 150, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 178, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 178, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 178, 292, 448, 498, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 178, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 178, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 178, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 178, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 178, 292, 448, 65031, 65097, 65207] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 178, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 448, 65031, 65481] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 178, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 146, 178, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 178, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRRR_ok : bank6LRRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6LRR : Cache := .node [56, 130, 146, 292, 504, 65031, 65097, 65479] 0 bank6LRRL bank6LRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LRR_ok : bank6LRR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRRL_ok bank6LRRR_ok
def bank6LR : Cache := .node [32, 56, 146, 292, 480, 498, 65031, 65097] 0 bank6LRL bank6LRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6LR_ok : bank6LR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LRL_ok bank6LRR_ok
def bank6L : Cache := .node [4, 56, 146, 448, 484, 65031, 65097, 65511] 0 bank6LL bank6LR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6L_ok : bank6L.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6LL_ok bank6LR_ok
def bank6RLLL : Cache := (.node [56, 146, 260, 448, 65031, 65097, 65319] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65511] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65391] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 186, 292, 448, 65097, 65175, 65479] 0 .leaf .leaf) (.node [56, 146, 256, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 256, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 256, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 260, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 260, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 294, 448, 486, 65031, 65097] 86339 (.node [56, 146, 292, 294, 318, 448, 65031, 65097] 86339 (.node [56, 146, 288, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 260, 448, 65031, 65097, 65319, 65479] 0 .leaf .leaf) (.node [56, 146, 292, 294, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 466, 65031, 65097] 86339 (.node [56, 146, 292, 294, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 484, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 294, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 294, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 294, 448, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLLL_ok : bank6RLLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLLR : Cache := (.node [56, 146, 292, 320, 448, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 294, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 294, 448, 65031, 65481] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 294, 448, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 292, 318, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65511] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65391] 0 .leaf .leaf) (.node [56, 146, 292, 316, 504, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 320, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 320, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 452, 484, 65031, 65097] 86339 (.node [56, 146, 292, 438, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 452, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLLR_ok : bank6RLLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLL : Cache := .node [56, 146, 292, 294, 448, 65031, 65097, 65243] 86339 bank6RLLL bank6RLLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLL_ok : bank6RLL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLLL_ok bank6RLLR_ok
def bank6RLRL : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097, 65391] 86323 (.node [56, 146, 292, 448, 504, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 504, 508, 65031, 65097] 86339 (.node [56, 146, 292, 448, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 146, 292, 448, 498, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65101] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65089, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65391] 86323 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65089, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65089, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65511] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLRL_ok : bank6RLRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLRR : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65511] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65391] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65243, 65391] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65287, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65287] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65287, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65495] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65407] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65487] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65519] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65527] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65343, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65343, 65391] 86323 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLRR_ok : bank6RLRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RLR : Cache := .node [56, 146, 292, 448, 65031, 65097, 65145, 65391] 86339 bank6RLRL bank6RLRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RLR_ok : bank6RLR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLRL_ok bank6RLRR_ok
def bank6RL : Cache := .node [56, 146, 292, 448, 484, 65031, 65097, 65511] 86339 bank6RLL bank6RLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RL_ok : bank6RL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RLL_ok bank6RLR_ok
def bank6RRLL : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65479, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65407] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389, 65391] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65391, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65463] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65391, 65481] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65463, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65407] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391, 65519] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65463, 65511] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511, 65527] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65481, 65511] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65511, 65519] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65527] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65519] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65319, 65481, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65319, 65479, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65319, 65391, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65481, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65391, 65481] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRLL_ok : bank6RRLL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRLR : Cache := (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65175, 65319, 65511] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65103, 65319, 65391] 86339 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65103, 65319, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319, 65391] 0 (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65319, 65479] 0 .leaf .leaf))) (.node [56, 146, 292, 450, 486, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 450, 506, 65031, 65097] 0 (.node [56, 146, 292, 450, 504, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 65031, 65097, 65479] 0 (.node [56, 146, 292, 466, 65031, 65097, 65511] 0 (.node [56, 146, 292, 466, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 452, 504, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097] 0 (.node [56, 146, 292, 480, 498, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 504, 65025, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 504, 506, 65031, 65097, 65479] 0 (.node [56, 146, 292, 480, 65031, 65097, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 508, 65031, 65097, 65479] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65089, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRLR_ok : bank6RRLR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRL : Cache := .node [56, 146, 292, 448, 65087, 65097, 65319, 65479] 86339 bank6RRLL bank6RRLR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRL_ok : bank6RRL.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRLL_ok bank6RRLR_ok
def bank6RRRL : Cache := (.node [56, 146, 294, 316, 448, 65031, 65097] 0 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65495] 0 (.node [56, 146, 292, 504, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 504, 65031, 65097, 65175, 65479] 0 (.node [56, 146, 292, 504, 65031, 65097, 65145, 65479] 86339 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65243, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65097, 65389, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65319, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65479, 65487] 86339 .leaf .leaf))) (.node [56, 146, 292, 504, 65087, 65097, 65479] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65529] 86339 (.node [56, 146, 292, 504, 65031, 65097, 65479, 65511] 0 .leaf .leaf) (.node [56, 146, 292, 504, 65031, 65097, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 506, 65031, 65097, 65479] 0 (.node [56, 146, 292, 504, 65097, 65175, 65479] 0 .leaf .leaf) .leaf))) (.node [56, 146, 448, 452, 484, 65031, 65097] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319, 65391] 0 (.node [56, 146, 294, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 294, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65319, 65511] 0 (.node [56, 146, 316, 448, 65031, 65097, 65319, 65479] 0 .leaf .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65511] 0 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65097, 65319, 65479] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65101] 86339 .leaf .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65319, 65391] 86339 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65097, 65391] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319, 65511] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRRL_ok : bank6RRRL.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRRR : Cache := (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 146, 448, 65101, 65319] 0 (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65479] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 448, 484, 65031, 65101] 0 .leaf .leaf) (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65391] 86339 .leaf .leaf)) (.node [56, 146, 448, 65031, 65097, 65389, 65511] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389, 65511] 86339 .leaf .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 0 .leaf .leaf))) (.node [56, 186, 292, 448, 65097, 65175, 65479] 0 (.node [56, 178, 292, 448, 65031, 65097, 65175] 0 (.node [56, 178, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 178, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf)) (.node [56, 292, 294, 448, 65031, 65097, 65243] 86339 (.node [56, 292, 294, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 466, 65031, 65097, 65319, 65511] 0 (.node [56, 292, 448, 466, 65031, 65097, 65391] 86339 (.node [56, 292, 448, 466, 65031, 65097, 65319, 65479] 86339 (.node [56, 292, 448, 466, 65031, 65097, 65319, 65391] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319, 65511] 86339 .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65319, 65479] 0 (.node [56, 292, 448, 466, 65031, 65097, 65511] 86339 .leaf .leaf) .leaf)) (.node [146, 292, 316, 504, 65031, 65097, 65479] 0 (.node [60, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 292, 466, 65031, 65097, 65511] 0 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [146, 292, 504, 65087, 65097, 65479] 86339 (.node [146, 292, 504, 65031, 65087, 65097, 65479] 86339 .leaf .leaf) .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRRR_ok : bank6RRRR.inspect (audit T ps 5 bank5)=true := by decide +kernel
def bank6RRR : Cache := .node [56, 146, 448, 484, 65031, 65097, 65511] 86339 bank6RRRL bank6RRRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RRR_ok : bank6RRR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRRL_ok bank6RRRR_ok
def bank6RR : Cache := .node [56, 146, 292, 504, 65031, 65097, 65103, 65479] 86339 bank6RRL bank6RRR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6RR_ok : bank6RR.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RRL_ok bank6RRR_ok
def bank6R : Cache := .node [56, 146, 292, 448, 65031, 65097, 65343, 65511] 86339 bank6RL bank6RR
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6R_ok : bank6R.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6RL_ok bank6RR_ok
def bank6 : Cache := .node [56, 146, 186, 292, 294, 448, 65031, 65097] 0 bank6L bank6R
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank6_ok : bank6.inspect (audit T ps 5 bank5)=true := inspectBranch _ _ _ _ _ (by decide +kernel) bank6L_ok bank6R_ok
theorem safe6 : knownSafe T 6 bank6 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 bank6_ok
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65031, 65097] 0 (.node [56, 146, 178, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 0 .leaf .leaf)) (.node [56, 146, 292, 504, 65031, 65097, 65479] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 0 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem bank7_ok : bank7.inspect (audit T ps 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe T 7 bank7 := safe_layer T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 bank7_ok
theorem stockLower (R : List W) (d : Nat) (b : Cache) (hb : knownSafe T d b)
    (nod : R.Nodup) (no : R.sublists.any (candidate T ps d b)=false) : ¬build basicOps T.toFinset d R.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := R.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := nod.filter _
  have hr : live basicOps T.toFinset d ws.toFinset := he.symm ▸ hrun
  have go := candidate_live T ps (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) d b hb hnd hr
  have yes : R.sublists.any (candidate T ps d b)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  exact Bool.noConfusion (yes.symm.trans no)
structure Ticket where
  signal : List W
  left : Nat
  bound : ¬build basicOps T.toFinset left signal.toFinset
def sig0 : List W := [2, 65031, 56, 65097, 146, 292, 450, 486]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade0 : ¬build basicOps T.toFinset 6 sig0.toFinset := stockLower sig0 6 bank6 safe6 (by decide) (by decide +kernel)
def sig1 : List W := [65031, 32, 56, 65097, 146, 292, 480, 498]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade1 : ¬build basicOps T.toFinset 6 sig1.toFinset := stockLower sig1 6 bank6 safe6 (by decide) (by decide +kernel)
def sig2 : List W := [65031, 56, 65097, 146, 292, 65319, 448, 65511]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade2 : ¬build basicOps T.toFinset 7 sig2.toFinset := stockLower sig2 7 bank7 safe7 (by decide) (by decide +kernel)
def sig3 : List W := [4, 65031, 56, 65097, 146, 292, 448, 484]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade3 : ¬build basicOps T.toFinset 7 sig3.toFinset := stockLower sig3 7 bank7 safe7 (by decide) (by decide +kernel)
def sig4 : List W := [65031, 34, 56, 65097, 146, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade4 : ¬build basicOps T.toFinset 5 sig4.toFinset := stockLower sig4 5 bank5 safe5 (by decide) (by decide +kernel)
def sig5 : List W := [65031, 56, 65113, 146, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade5 : ¬build basicOps T.toFinset 6 sig5.toFinset := stockLower sig5 6 bank6 safe6 (by decide) (by decide +kernel)
def sig6 : List W := [65031, 32, 56, 65097, 146, 316, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade6 : ¬build basicOps T.toFinset 5 sig6.toFinset := stockLower sig6 5 bank5 safe5 (by decide) (by decide +kernel)
def sig7 : List W := [2, 56, 65097, 146, 65175, 292, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade7 : ¬build basicOps T.toFinset 5 sig7.toFinset := stockLower sig7 5 bank5 safe5 (by decide) (by decide +kernel)
def sig8 : List W := [4, 56, 65097, 146, 65319, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade8 : ¬build basicOps T.toFinset 7 sig8.toFinset := stockLower sig8 7 bank7 safe7 (by decide) (by decide +kernel)
def sig9 : List W := [65031, 56, 65097, 146, 292, 65479, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade9 : ¬build basicOps T.toFinset 7 sig9.toFinset := stockLower sig9 7 bank7 safe7 (by decide) (by decide +kernel)
def sig10 : List W := [34, 56, 65097, 65175, 186, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade10 : ¬build basicOps T.toFinset 5 sig10.toFinset := stockLower sig10 5 bank5 safe5 (by decide) (by decide +kernel)
def sig11 : List W := [65031, 56, 65097, 146, 292, 450, 506]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade11 : ¬build basicOps T.toFinset 6 sig11.toFinset := stockLower sig11 6 bank6 safe6 (by decide) (by decide +kernel)
def sig12 : List W := [65031, 56, 65097, 146, 292, 480, 65511]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade12 : ¬build basicOps T.toFinset 6 sig12.toFinset := stockLower sig12 6 bank6 safe6 (by decide) (by decide +kernel)
def sig13 : List W := [4, 34, 56, 65097, 146, 65319, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade13 : ¬build basicOps T.toFinset 5 sig13.toFinset := stockLower sig13 5 bank5 safe5 (by decide) (by decide +kernel)
def sig14 : List W := [4, 56, 65097, 146, 292, 65319, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade14 : ¬build basicOps T.toFinset 6 sig14.toFinset := stockLower sig14 6 bank6 safe6 (by decide) (by decide +kernel)
def sig15 : List W := [65031, 56, 65097, 146, 178, 292, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade15 : ¬build basicOps T.toFinset 7 sig15.toFinset := stockLower sig15 7 bank7 safe7 (by decide) (by decide +kernel)
def sig16 : List W := [65031, 56, 65097, 146, 292, 65319, 65391, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade16 : ¬build basicOps T.toFinset 7 sig16.toFinset := stockLower sig16 7 bank7 safe7 (by decide) (by decide +kernel)
def sig17 : List W := [65031, 56, 65097, 146, 292, 294, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade17 : ¬build basicOps T.toFinset 7 sig17.toFinset := stockLower sig17 7 bank7 safe7 (by decide) (by decide +kernel)
def sig18 : List W := [2, 65031, 56, 65097, 146, 316, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade18 : ¬build basicOps T.toFinset 5 sig18.toFinset := stockLower sig18 5 bank5 safe5 (by decide) (by decide +kernel)
def sig19 : List W := [32, 56, 65097, 146, 65175, 292, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade19 : ¬build basicOps T.toFinset 5 sig19.toFinset := stockLower sig19 5 bank5 safe5 (by decide) (by decide +kernel)
def sig20 : List W := [65031, 34, 65097, 146, 186, 316, 448]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade20 : ¬build basicOps T.toFinset 5 sig20.toFinset := stockLower sig20 5 bank5 safe5 (by decide) (by decide +kernel)
def sig21 : List W := [4, 65031, 56, 65097, 146, 292, 448, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade21 : ¬build basicOps T.toFinset 7 sig21.toFinset := stockLower sig21 7 bank7 safe7 (by decide) (by decide +kernel)
def sig22 : List W := [2, 65031, 56, 65097, 146, 292, 450, 504]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade22 : ¬build basicOps T.toFinset 6 sig22.toFinset := stockLower sig22 6 bank6 safe6 (by decide) (by decide +kernel)
def sig23 : List W := [65031, 32, 56, 65097, 146, 292, 65479, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade23 : ¬build basicOps T.toFinset 6 sig23.toFinset := stockLower sig23 6 bank6 safe6 (by decide) (by decide +kernel)
def sig24 : List W := [56, 65097, 65175, 292, 316, 450]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade24 : ¬build basicOps T.toFinset 5 sig24.toFinset := stockLower sig24 5 bank5 safe5 (by decide) (by decide +kernel)
def sig25 : List W := [65031, 65097, 146, 65175, 316, 480]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade25 : ¬build basicOps T.toFinset 5 sig25.toFinset := stockLower sig25 5 bank5 safe5 (by decide) (by decide +kernel)
def sig26 : List W := [65031, 56, 65097, 146, 292, 65319, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade26 : ¬build basicOps T.toFinset 7 sig26.toFinset := stockLower sig26 7 bank7 safe7 (by decide) (by decide +kernel)
def sig27 : List W := [56, 65097, 146, 65175, 186, 292, 448, 65479]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade27 : ¬build basicOps T.toFinset 6 sig27.toFinset := stockLower sig27 6 bank6 safe6 (by decide) (by decide +kernel)
def sig28 : List W := [2, 56, 65097, 65175, 292, 448, 466]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade28 : ¬build basicOps T.toFinset 6 sig28.toFinset := stockLower sig28 6 bank6 safe6 (by decide) (by decide +kernel)
def sig29 : List W := [65031, 32, 65097, 146, 316, 448, 484]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem grade29 : ¬build basicOps T.toFinset 6 sig29.toFinset := stockLower sig29 6 bank6 safe6 (by decide) (by decide +kernel)
def rolls : Array Ticket := #[⟨sig0,6,grade0⟩, ⟨sig1,6,grade1⟩, ⟨sig2,7,grade2⟩, ⟨sig3,7,grade3⟩, ⟨sig4,5,grade4⟩, ⟨sig5,6,grade5⟩, ⟨sig6,5,grade6⟩, ⟨sig7,5,grade7⟩, ⟨sig8,7,grade8⟩, ⟨sig9,7,grade9⟩, ⟨sig10,5,grade10⟩, ⟨sig11,6,grade11⟩, ⟨sig12,6,grade12⟩, ⟨sig13,5,grade13⟩, ⟨sig14,6,grade14⟩, ⟨sig15,7,grade15⟩, ⟨sig16,7,grade16⟩, ⟨sig17,7,grade17⟩, ⟨sig18,5,grade18⟩, ⟨sig19,5,grade19⟩, ⟨sig20,5,grade20⟩, ⟨sig21,7,grade21⟩, ⟨sig22,6,grade22⟩, ⟨sig23,6,grade23⟩, ⟨sig24,5,grade24⟩, ⟨sig25,5,grade25⟩, ⟨sig26,7,grade26⟩, ⟨sig27,6,grade27⟩, ⟨sig28,6,grade28⟩, ⟨sig29,6,grade29⟩]
def spare : Ticket := ⟨Minor0.minorRaw,8,Minor0.lower⟩
def test (d : Ticket) (k code : Nat) (ws : List W) := Wide.chartCheck targets T d.signal k (d.left+1) 9 code ws
theorem test_ok (d : Ticket) (k code : Nat) (ws : List W) (h : test d k code ws=true) :
    ¬live basicOps targets.toFinset k ws.toFinset :=
  Wide.chartCheck_sound targets T d.signal k (d.left+1) 9 code ws (by simpa using d.bound) (nonconstantList _ (by decide +kernel)) h
def blended (i k : Nat) (ws : List W) : Bool :=
  if i<58 then cutMain i k ws else test (rolls[(i-58)/2]?.getD spare) k
    (if (i-58)%2=0 then 49184909649 else 63831639636) ws
theorem blended_ok (i k : Nat) (ws : List W) (h : blended i k ws=true) : ¬live basicOps targets.toFinset k ws.toFinset := by
  unfold blended at h
  split at h
  · exact cutMain_ok _ _ _ h
  · exact test_ok _ _ _ _ h
end ExtraPrice
def root0 : Cache := .leaf
theorem rootSafe0 : knownSafe targets 0 root0 := by intro ws h; simp [root0,Cache.contains] at h
def root1 : Cache := .leaf
set_option maxRecDepth 2400 in
def hints1 : Array (List Nat) := #[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck1 : root1.inspect (nodeTest targets flags 0 root0
    (fun i => hints1[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 0 ws))=true := by decide +kernel
theorem rootSafe1 : knownSafe targets 1 root1 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 0 _ _ rootSafe0 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck1
def root2 : Cache := .leaf
set_option maxRecDepth 2400 in
def hints2 : Array (List Nat) := #[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck2 : root2.inspect (nodeTest targets flags 1 root1
    (fun i => hints2[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 1 ws))=true := by decide +kernel
theorem rootSafe2 : knownSafe targets 2 root2 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 1 _ _ rootSafe1 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck2
def root3 : Cache := .leaf
set_option maxRecDepth 2400 in
def hints3 : Array (List Nat) := #[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck3 : root3.inspect (nodeTest targets flags 2 root2
    (fun i => hints3[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 2 ws))=true := by decide +kernel
theorem rootSafe3 : knownSafe targets 3 root3 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 2 _ _ rootSafe2 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck3
def root4 : Cache := (.node [15, 4369, 8946, 20292, 63656, 64648] 0 .leaf .leaf)
set_option maxRecDepth 2400 in
def hints4 : Array (List Nat) := #[[66]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck4 : root4.inspect (nodeTest targets flags 3 root3
    (fun i => hints4[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 3 ws))=true := by decide +kernel
theorem rootSafe4 : knownSafe targets 4 root4 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 3 _ _ rootSafe3 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck4
def root5 : Cache := (.node [15, 1024, 4369, 8946, 20292, 63624, 63656] 3 (.node [15, 32, 4369, 8946, 20292, 64716, 65416] 1 (.node [15, 32, 4369, 8946, 20292, 63624, 64648] 0 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 63656, 64648] 2 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63656, 64648] 5 (.node [15, 1024, 4369, 8946, 20292, 63736, 64170] 4 .leaf .leaf) .leaf))
set_option maxRecDepth 2400 in
def hints5 : Array (List Nat) := #[[78], [5], [66], [78], [3], [66]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck5 : root5.inspect (nodeTest targets flags 4 root4
    (fun i => hints5[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 4 ws))=true := by decide +kernel
theorem rootSafe5 : knownSafe targets 5 root5 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 4 _ _ rootSafe4 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck5
def root6 : Cache := (.node [15, 240, 3840, 4369, 8738, 20292, 36008, 61440] 35 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 62496] 17 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 64680] 8 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64648] 4 (.node [15, 32, 240, 4369, 8738, 20292, 64716, 65416] 2 (.node [15, 32, 240, 4369, 8738, 20292, 63624, 64648] 1 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64680] 0 .leaf .leaf) .leaf) (.node [15, 32, 1024, 4369, 8946, 20292, 63624] 3 .leaf .leaf)) (.node [15, 32, 3840, 4369, 8946, 20292, 63624, 64716] 6 (.node [15, 32, 3840, 4369, 8946, 17476, 64716, 65416] 5 .leaf .leaf) (.node [15, 32, 4369, 8946, 17476, 20292, 63624, 65416] 7 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64680] 13 (.node [15, 240, 1024, 4369, 8946, 20292, 63624, 64170] 11 (.node [15, 240, 1024, 4369, 8738, 20292, 63736, 64170] 10 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63656] 9 .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 64680] 12 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62496] 15 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64680] 14 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 64680] 16 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64680] 26 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 63656] 22 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62464] 20 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61472] 19 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64680] 18 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62496] 21 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64680] 24 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64648] 23 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 64680] 25 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64648] 31 (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64680] 29 (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64648] 28 (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 63656] 27 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64680] 30 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64680] 33 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64680] 32 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64680] 34 .leaf .leaf))))) (.node [15, 1024, 4369, 8738, 8946, 20292, 63624, 63736] 53 (.node [15, 240, 4369, 8738, 8946, 20292, 64716, 65416] 44 (.node [15, 240, 3840, 8738, 17476, 20817, 63736, 64170] 40 (.node [15, 240, 3840, 4881, 12066, 17476, 63624, 63736] 38 (.node [15, 240, 3840, 4433, 8738, 17476, 63961, 64170] 37 (.node [15, 240, 3840, 4369, 8946, 17476, 34952, 62496] 36 .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 64764] 39 .leaf .leaf)) (.node [15, 240, 3840, 8738, 17652, 20817, 63624, 63736] 42 (.node [15, 240, 3840, 8738, 17476, 20817, 63736, 65416] 41 .leaf .leaf) (.node [15, 240, 4369, 8738, 8946, 20292, 63624, 64648] 43 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 64716, 65416, 65450] 49 (.node [15, 240, 4369, 8738, 20292, 64648, 65484] 47 (.node [15, 240, 4369, 8738, 20292, 64648, 64716, 65416] 46 (.node [15, 240, 4369, 8738, 17476, 20292, 34952, 62496] 45 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 64716, 64764, 65416] 48 .leaf .leaf)) (.node [15, 1024, 3840, 4369, 8946, 17476, 63624, 63656] 51 (.node [15, 240, 4369, 8946, 12066, 20292, 63624, 64716] 50 .leaf .leaf) (.node [15, 1024, 3840, 4369, 8946, 17476, 63736, 64170] 52 .leaf .leaf)))) (.node [15, 4369, 8738, 8946, 17652, 20292, 63624, 65416] 62 (.node [15, 3840, 4369, 8946, 17476, 63656, 64250] 58 (.node [15, 3840, 4369, 8946, 17476, 20292, 63736, 64170] 56 (.node [15, 3840, 4369, 8946, 17476, 20292, 63624, 63656] 55 (.node [15, 3840, 4369, 8738, 8946, 17476, 36008, 61440] 54 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 63736, 64170] 57 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 65450] 60 (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 64764] 59 .leaf .leaf) (.node [15, 3840, 4433, 8738, 17476, 17652, 63624, 64170] 61 .leaf .leaf))) (.node [240, 2575, 3840, 4369, 8738, 17476, 63624, 65450] 67 (.node [240, 527, 3840, 4369, 8738, 17476, 63736, 64143] 65 (.node [79, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 64 (.node [15, 4369, 8946, 12066, 17652, 20292, 63624] 63 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 12066, 17476, 63624, 63736] 66 .leaf .leaf)) (.node [240, 2575, 3840, 4369, 8738, 17476, 64170, 64716] 69 (.node [240, 2575, 3840, 4369, 8738, 17476, 63736, 64170] 68 .leaf .leaf) (.node [240, 2575, 4369, 8738, 12066, 17476, 63624, 64170] 70 .leaf .leaf))))))
set_option maxRecDepth 2400 in
def hints6 : Array (List Nat) := #[[72, 94], [98], [18, 7, 9, 5], [78, 3, 5, 70, 3, 72, 5], [78], [5], [102, 14, 14], [103, 15, 15], [96, 70], [98], [3], [14, 104, 14], [78, 98], [79, 84, 99], [78, 85, 98], [73, 95, 66], [73, 67, 70], [97, 71, 66], [72, 71, 67], [72, 94, 66], [96, 70, 66], [78, 98, 66], [96, 70, 66], [72, 94, 66], [79, 99], [72, 71, 66], [73, 70, 66], [97, 71, 66], [73, 95, 66], [78, 98], [78, 98], [15, 66], [96, 70], [72, 94], [67, 67, 72, 72, 73, 70, 71, 70, 66, 66], [72, 71], [71, 72], [16, 17, 15], [8, 45, 15, 11], [], [37, 2], [8, 15], [], [105, 104, 12, 17], [63, 62, 5], [73, 70], [5], [9, 37, 5, 9, 7, 37, 5, 7], [37, 12], [37, 12], [63, 62], [78], [30, 9, 7, 3], [105, 15, 15], [70, 73], [103, 102, 12, 31], [62, 63, 3], [3], [9, 37, 3, 9, 7, 37, 3, 7], [37, 12], [37, 12], [10, 16, 15, 15], [62, 63], [14, 14, 15, 15, 5, 5, 5, 78, 79, 78, 62, 63], [6, 16, 14, 11], [17, 26, 14], [13, 34, 14, 14], [], [37, 0], [6, 14], []]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck6 : root6.inspect (nodeTest targets flags 5 root5
    (fun i => hints6[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 5 ws))=true := by decide +kernel
theorem rootSafe6 : knownSafe targets 6 root6 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 5 _ _ rootSafe5 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck6
def root7 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 64170] 94 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 65484] 47 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64716] 23 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 34952, 62464] 11 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 36008, 61440] 5 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34984, 62464] 2 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62496] 1 (.node [15, 32, 240, 1024, 4369, 8738, 20292, 63624] 0 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 64648] 4 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61472] 3 .leaf .leaf) .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64648] 8 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64648] 7 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 62464, 64648] 6 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 20292, 63624, 64716] 10 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64716, 65416] 9 .leaf .leaf) .leaf))) (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 35976, 61440] 17 (.node [15, 32, 240, 4369, 8738, 17476, 20292, 63624, 65416] 14 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 65416] 13 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 64716] 12 .leaf .leaf) .leaf) (.node [15, 32, 1024, 4369, 8946, 20292, 34952, 61440] 16 (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 63624] 15 .leaf .leaf) .leaf)) (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 63624] 20 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 65416] 19 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 64716] 18 .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64250] 22 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 63656] 21 .leaf .leaf) .leaf)))) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63736, 64170] 35 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 63656] 29 (.node [15, 240, 512, 3840, 4369, 12066, 17476, 63624, 63736] 26 (.node [15, 64, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 25 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 65416] 24 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 62464] 28 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 62496] 27 .leaf .leaf) .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 61472, 63656] 32 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 36008, 61440] 31 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 35976, 61472] 30 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63656] 34 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63656] 33 .leaf .leaf) .leaf))) (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 34952, 61472] 41 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 64170] 38 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 63736] 37 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 34984, 61440] 36 .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 63624] 40 (.node [15, 240, 1024, 3840, 4369, 8946, 17476, 63624, 64170] 39 .leaf .leaf) .leaf)) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63736] 44 (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 64170] 43 (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 63736] 42 .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64648] 46 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64170] 45 .leaf .leaf) .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 36008, 61440] 71 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64716, 65416] 59 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 65450] 53 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 62496] 50 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 63624] 49 (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 63624] 48 .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 63624] 52 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 36008, 61440] 51 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 62464, 64648] 56 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 64648] 55 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63736, 64170] 54 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64648] 58 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64648] 57 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65484] 65 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 36008, 61440] 62 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 62496] 61 (.node [15, 240, 3840, 4369, 8738, 8946, 20292, 63624, 64716] 60 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64136] 64 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63688] 63 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 64764] 68 (.node [15, 240, 3840, 4369, 8738, 12066, 20292, 63624, 64716] 67 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64716, 65416] 66 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 62496] 70 (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63736, 64170] 69 .leaf .leaf) .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62496] 83 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 61472, 63656] 77 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65484] 74 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64136] 73 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 63688] 72 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 63656] 76 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64716, 65416] 75 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63736, 64170] 80 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63656] 79 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63656] 78 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 62496] 82 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 62496] 81 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61472] 89 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 63736] 86 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62464] 85 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 36008, 61440] 84 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 36008, 61440] 88 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 64170] 87 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61440] 92 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 65416] 91 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64716] 90 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 63736] 93 .leaf .leaf)))))) (.node [15, 240, 4369, 8738, 8946, 17476, 20292, 63624, 65416] 142 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65484] 118 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64250] 106 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65450, 65484] 100 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 64764] 97 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 65416] 96 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64716] 95 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64764, 65484] 99 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 65450] 98 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64170] 103 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736, 64170] 102 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736] 101 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64136] 105 (.node [15, 240, 3840, 4369, 8738, 17476, 63688, 64170] 104 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 64764, 65416] 112 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716] 109 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 65450] 108 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64764] 107 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 65416] 111 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716, 65416] 110 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64170] 115 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65484] 114 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65450] 113 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65416] 117 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64716] 116 .leaf .leaf) .leaf)))) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 65416, 65450] 130 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64250] 124 (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716, 64764] 121 (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64648] 120 (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 63736, 64764] 119 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 63736] 123 (.node [15, 240, 3840, 4369, 8738, 20292, 64716, 65416] 122 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8946, 17476, 20292, 63624, 64170] 127 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 65416] 126 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64716] 125 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170, 65450] 129 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 63656] 128 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 63736] 136 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63736] 133 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63688] 132 (.node [15, 240, 3840, 4369, 8946, 17476, 63736, 64170] 131 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 64170] 135 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63961] 134 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64409] 139 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64170] 138 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64136] 137 .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 63736] 141 (.node [15, 240, 3840, 8738, 16448, 17476, 20817, 63624, 63736] 140 .leaf .leaf) .leaf))))) (.node [15, 3840, 4369, 8738, 8946, 17476, 20292, 63624, 63736] 166 (.node [15, 240, 4369, 8738, 17652, 20292, 63624, 65416] 154 (.node [15, 240, 4369, 8738, 12066, 20292, 63624, 64716] 148 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65416] 145 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 64716] 144 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 63736] 143 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 63624] 147 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65484] 146 .leaf .leaf) .leaf)) (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64648] 151 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64170, 65450] 150 (.node [15, 240, 4369, 8738, 17476, 17652, 20292, 63624, 65416] 149 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 64716, 65416] 153 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416, 65450] 152 .leaf .leaf) .leaf))) (.node [15, 240, 4369, 8946, 12066, 17476, 20292, 63624] 160 (.node [15, 240, 4369, 8738, 20292, 63624, 64648] 157 (.node [15, 240, 4369, 8738, 20292, 62464, 64648] 156 (.node [15, 240, 4369, 8738, 20292, 35976, 64648] 155 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 64716, 65416] 159 (.node [15, 240, 4369, 8738, 20292, 64648] 158 .leaf .leaf) .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64250] 163 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64170] 162 (.node [15, 1024, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 161 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 65416] 165 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64716] 164 .leaf .leaf) .leaf)))) (.node [15, 4369, 8946, 12066, 17652, 20292, 34952, 61440] 178 (.node [15, 3840, 4369, 8946, 12066, 17476, 17652, 63624] 172 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 64716, 64764] 169 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736, 64764] 168 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63656] 167 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17652, 20292, 63624] 171 (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 64170] 170 .leaf .leaf) .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63624, 63656] 175 (.node [15, 3840, 4369, 8946, 17476, 61472, 63656] 174 (.node [15, 3840, 4369, 8946, 17476, 34984, 63656] 173 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 63736, 64170] 177 (.node [15, 3840, 4369, 8946, 17476, 63656] 176 .leaf .leaf) .leaf))) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64136] 184 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63736] 181 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63695] 180 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63688] 179 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 63736] 183 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 64170] 182 .leaf .leaf) .leaf)) (.node [240, 2560, 2575, 3840, 4369, 8738, 17476, 63624, 64170] 187 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64170] 186 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64143] 185 .leaf .leaf) .leaf) (.node [240, 2575, 3840, 4369, 8738, 17476, 63624, 64170] 188 .leaf .leaf)))))))
set_option maxRecDepth 2400 in
def hints7 : Array (List Nat) := #[[14, 14, 98, 3, 5, 15, 5, 70, 3, 3, 3, 94, 5, 15], [73, 95], [73, 95], [72, 94], [72, 94, 61], [72, 94], [73, 95, 60], [], [1, 1, 1, 5, 4, 5, 72, 72, 73, 94, 5, 5, 4, 4], [9, 7, 7, 9, 5], [9, 18, 102, 7, 14, 14], [96, 95, 72], [102, 14, 37], [9, 103, 9, 38, 15, 14], [7, 32, 103, 9, 15, 15], [14, 14, 78, 3, 5, 96, 3, 15, 3, 72, 5, 5, 5, 15], [78, 3, 5, 70, 3, 14, 71, 3, 15, 72, 5, 14, 73, 5, 15, 14, 15], [97, 94, 73], [7, 102, 7, 38, 15, 15], [103, 15, 37], [14, 15, 14, 3, 3, 3, 106, 3, 15, 5, 5, 15, 15, 5, 13, 15, 31], [0, 3, 0, 15, 0, 37, 2, 37, 3, 38, 15, 37, 3, 2, 15, 2, 3, 3, 3, 3, 3, 38, 15, 37], [14, 5, 3, 37, 14, 14, 15, 5, 15, 15], [14, 14, 37, 102, 38, 12, 37, 14, 31, 15, 15, 15, 15, 3, 15], [14, 14, 15, 14, 37, 103, 38, 12, 37, 15, 15, 3, 14, 15, 31], [7, 10, 16, 15, 15], [9, 13, 45, 15, 14], [97, 71], [96, 70], [96, 59, 70], [97, 71], [96, 70], [97, 71, 58], [], [0, 0, 0, 3, 96, 3, 3, 2, 3, 70, 71, 70, 2, 2], [9, 7, 9, 7, 3], [96, 95, 71], [9, 105, 9, 39, 15, 14], [104, 14, 37], [9, 14, 30, 104, 7, 14], [14, 15, 14, 5, 15, 3, 3, 5, 5, 108, 5, 15, 15, 5, 13, 15, 17], [97, 94, 70], [105, 15, 37], [7, 104, 7, 39, 15, 15], [14, 14, 15, 14, 37, 105, 39, 12, 37, 15, 15, 15, 17, 5, 14], [14, 14, 14, 17, 37, 104, 39, 12, 37, 15, 15, 15, 15, 5, 15], [1, 5, 1, 15, 1, 37, 5, 39, 15, 37, 4, 37, 5, 4, 15, 4, 5, 39, 15, 37, 5, 5, 5, 5], [14, 3, 14, 14, 5, 37, 15, 3, 15, 15], [79, 5, 99], [78, 5, 98], [78, 98], [78, 98], [1, 1, 1, 15, 13, 78, 3, 3, 15, 13, 4, 15, 10, 15, 10, 98, 5, 5, 4, 4], [], [9, 37, 3], [72, 60, 108, 24, 82, 12, 17], [73, 83, 109, 61, 12, 37, 53], [105, 9, 104, 7, 12, 17, 15, 11], [1, 1, 9, 1, 4, 72, 72, 73, 5, 60, 5, 5, 9, 108, 5, 5, 7, 4, 4, 61, 5, 7, 12, 17], [63, 62, 5], [63, 14, 76, 14], [79, 84, 99], [79, 84, 99], [5, 101, 15, 11], [5, 14, 15, 12, 12], [5, 15, 15, 15], [5, 55, 10, 12, 5], [5, 55, 14, 10, 62, 12, 14], [], [37, 7, 3], [78, 85, 98], [78, 85, 98], [5, 14, 15, 12, 12], [5, 100, 15, 11], [5, 14, 14, 14], [5, 39, 13, 12, 5], [106, 41, 70, 58, 80, 12, 31], [107, 71, 81, 57, 59, 12, 37], [103, 9, 102, 7, 12, 31, 15, 11], [0, 0, 9, 0, 106, 3, 3, 3, 3, 9, 2, 3, 70, 71, 70, 58, 2, 7, 2, 3, 7, 59, 12, 31], [62, 63, 3], [97, 71, 66], [73, 95, 66], [67, 67, 67, 73, 73, 67, 71, 71, 67, 66, 66, 67], [96, 67, 70], [61, 61, 73, 96, 73, 61, 70, 95, 70, 58, 58, 58], [54, 12], [54, 12], [72, 94, 67], [59, 59, 72, 72, 97, 71, 71, 94, 59, 60, 60, 60], [55, 12], [55, 12], [67, 67, 72, 72, 70, 70, 66, 66, 66, 66, 66, 66], [38, 12], [38, 12], [39, 12], [39, 12], [15, 15], [15, 14], [15, 14], [15, 15], [9, 9, 12, 9, 9, 114, 3, 3, 9, 12, 9, 7, 7, 7, 15, 3, 3, 3, 37], [3], [9, 9, 9, 115, 3, 3, 15, 3, 3, 3, 37, 7, 7, 12, 7, 7, 7, 12, 7], [9, 3, 15, 101, 7, 7, 7, 7, 15, 15, 12, 15], [9, 9, 9, 9, 3, 15, 7, 15, 100, 15, 15, 12], [37, 3], [37, 12], [37, 12], [9, 9, 9, 5, 37, 117, 5, 5, 15, 5, 5, 7, 7, 12, 7, 7, 7, 12, 7], [5], [9, 9, 12, 9, 9, 9, 12, 9, 116, 5, 5, 7, 7, 7, 5, 37, 15, 5, 5], [37, 12], [37, 12], [37, 5], [112, 15, 15, 62, 15, 63], [15, 14, 15, 39, 14, 15, 14, 12, 14], [15, 15, 15, 63, 12], [5, 14, 5, 12, 14], [77, 14, 14], [9, 12, 9, 9, 9, 12, 105, 9, 7, 7, 5, 37, 12, 12, 12, 116, 5, 12, 14, 14, 5, 12, 7, 12, 7, 12, 104, 12, 5, 12], [37, 14, 12, 14], [14, 14, 13, 63, 15, 15, 5, 55, 5, 37, 15, 15, 10, 62, 14, 5, 5, 5], [15, 15, 15, 62, 12], [3, 3, 14, 12, 14], [15, 63, 15, 15, 62], [15, 77, 15, 15, 12, 12], [112, 14, 62, 14, 76], [9, 12, 9, 9, 9, 7, 7, 3, 37, 12, 12, 12, 114, 3, 12, 14, 14, 3, 12, 12, 103, 9, 7, 12, 7, 12, 3, 12, 12, 102], [37, 14, 12, 14], [77, 14, 14], [14, 14, 13, 15, 15, 3, 54, 3, 37, 62, 15, 15, 10, 14, 63, 3, 3, 3], [1, 15, 1, 35, 3, 5, 5, 15, 5, 15, 5, 15, 2, 3, 15, 3, 15, 15], [17, 37, 15, 5, 8, 3, 3, 87, 3, 87, 101, 15, 11, 15, 15, 3, 15, 3, 15, 65], [15, 37, 35, 2, 35, 3, 15, 15, 37, 37, 7, 15, 5, 15, 15], [11, 37, 3, 75, 3, 3, 3, 3, 5, 62, 37, 15, 5, 10, 65, 15, 15], [17, 37, 15, 5, 8, 3, 74, 3, 64, 15, 11, 15, 37, 3, 15, 3, 15, 100], [0, 15, 0, 3, 15, 3, 30, 5, 3, 5, 15, 15, 4, 15, 15, 5, 15, 5], [8, 11, 0, 3, 3, 3, 3, 86, 86, 3, 5, 62, 15, 15, 15, 10, 76, 15, 15], [15, 37, 15, 37, 30, 4, 30, 5, 15, 7, 37, 15, 15, 100, 15, 3], [], [17, 37, 15, 5, 8, 37, 35, 15, 8, 15, 17, 15, 15, 15], [77, 62, 15, 15], [113, 15, 15, 15, 62, 63], [15, 15, 15, 62, 12], [15, 15, 15, 15, 15, 12, 55, 15, 15], [5, 15, 5, 12, 15], [14, 14, 14, 14, 15, 3, 3, 5, 15, 15, 15, 5, 98, 99, 98, 15, 62, 15, 63], [14, 14, 63, 15, 15, 15, 15, 5, 76, 15, 62, 62, 12, 12, 37, 12, 14], [5, 39, 15, 13, 63, 12, 15], [76, 15, 15], [9, 9, 9, 12, 9, 5, 37, 12, 105, 7, 12, 7, 7, 7, 12, 104, 7, 12, 12, 12, 117, 5, 12, 15, 15, 5, 12, 12, 5, 12], [37, 15, 12, 15], [14, 14, 14, 14, 5, 39, 13, 63, 15, 15, 10, 62, 5, 37, 15, 5, 5, 5], [14, 14, 14, 14, 15, 5, 77, 15, 62, 15, 63, 63, 12, 12, 37, 12, 15], [1, 4, 4, 1, 1, 5, 5, 12, 1, 1, 1, 1, 55, 4, 4, 94, 108, 5, 5, 12, 37, 60, 55, 37, 55, 4, 5, 5, 4, 4, 4, 55, 5, 5, 82, 55, 37, 55, 5, 5, 5, 5, 5, 55], [1, 4, 4, 1, 1, 5, 5, 1, 1, 1, 39, 4, 4, 95, 109, 5, 5, 83, 39, 17, 39, 4, 5, 5, 12, 4, 4, 4, 4, 39, 5, 5, 12, 17, 61, 39, 17, 39, 5, 5, 5, 5, 5, 39], [9, 9, 9, 9, 9, 9, 37, 12, 12, 9, 12, 12, 37, 7, 7, 5, 9, 12, 12, 105, 12, 12, 37, 7, 7, 37, 12, 12, 7, 12, 12, 37, 5, 7, 12, 12, 104, 12, 12, 37, 12, 12, 37, 12, 5, 37], [1, 9, 4, 9, 1, 9, 5, 12, 61, 7, 4, 94, 108, 5, 9, 12, 60, 4, 7, 5, 12, 60, 5, 7, 12, 61, 5], [14, 15, 15, 14, 14, 14, 37, 14, 14, 9, 14, 9, 15, 15, 5, 13, 37, 63, 14, 14, 15, 15, 37, 15, 7, 15, 15, 7, 5, 10, 15, 15, 37, 62, 14, 37, 15, 37, 5, 117, 116, 37], [14, 14, 14, 15, 3, 3, 5, 113, 15, 15, 15, 5, 5, 5, 5, 15, 62], [7, 30, 105, 9, 15, 15], [15, 15, 15, 63, 12], [3, 3, 12, 15, 15], [15, 76, 15, 15, 12, 12], [15, 62, 15, 15, 63], [113, 77, 15, 15, 63], [9, 9, 9, 12, 9, 3, 37, 12, 103, 7, 12, 7, 7, 7, 12, 12, 12, 115, 3, 12, 15, 15, 3, 12, 12, 3, 12, 12, 102, 7], [37, 15, 12, 15], [76, 15, 15], [14, 14, 14, 14, 3, 38, 13, 62, 15, 15, 10, 3, 37, 15, 63, 3, 3, 3], [14, 14, 14, 15, 5, 3, 5, 15, 15, 3, 112, 15, 5, 5, 5, 15, 63], [14, 14, 14, 14, 15, 5, 5, 5, 15, 15, 15, 15, 5, 15, 78, 79, 78, 62, 63], [0, 2, 2, 3, 3, 0, 0, 12, 0, 0, 0, 0, 54, 2, 2, 3, 3, 96, 106, 12, 37, 58, 54, 37, 54, 3, 3, 2, 2, 2, 2, 54, 3, 3, 3, 3, 3, 3, 3, 54, 80, 54, 37, 54], [0, 2, 2, 3, 3, 0, 0, 0, 0, 0, 38, 2, 2, 3, 3, 97, 107, 81, 38, 31, 38, 3, 3, 2, 12, 2, 2, 2, 2, 38, 3, 3, 3, 3, 3, 3, 3, 38, 12, 31, 59, 38, 31, 38], [9, 9, 9, 9, 37, 9, 9, 12, 12, 9, 12, 12, 37, 7, 7, 3, 9, 12, 12, 103, 12, 12, 37, 7, 37, 7, 12, 12, 7, 12, 12, 37, 3, 7, 12, 12, 37, 12, 3, 37, 12, 12, 102, 12, 12, 37], [0, 9, 2, 9, 3, 9, 0, 12, 59, 7, 2, 3, 9, 96, 106, 12, 58, 7, 3, 2, 12, 58, 3, 7, 3, 12, 59], [14, 15, 15, 14, 37, 14, 14, 14, 9, 14, 14, 9, 15, 15, 3, 13, 14, 14, 37, 62, 15, 37, 15, 15, 15, 7, 15, 7, 3, 10, 15, 37, 14, 37, 37, 63, 15, 15, 3, 114, 115, 37], [14, 14, 14, 15, 15, 15, 5, 5, 5, 78, 79, 78, 14, 15, 14, 15, 14, 15], [14, 1, 35, 3, 5, 14, 14, 5, 14, 5, 2, 14, 2, 3, 14, 3, 5, 14], [9, 31, 36, 36, 1, 14, 14, 101, 14, 3, 14, 37, 14, 18, 5, 14], [14, 14, 14, 13, 8, 3, 87, 3, 87, 77, 14, 14, 11, 2, 3, 3, 3, 5, 63], [14, 18, 3, 75, 3, 3, 14, 3, 14, 101, 37, 37, 14, 5, 6, 65, 14, 11], [17, 13, 3, 14, 5, 74, 3, 64, 14, 14, 11, 37, 3, 3, 3, 5, 63], [3, 14, 3, 14, 0, 30, 5, 3, 14, 14, 4, 14, 4, 5, 14, 5, 14, 5], [17, 14, 5, 9, 32, 32, 0, 14, 14, 14, 37, 3, 14, 14, 34], [3, 3, 14, 3, 3, 14, 14, 86, 86, 3, 14, 64, 37, 37, 14, 5, 6, 100, 14, 11], [], [37, 14, 17, 32, 14, 14, 14, 37, 37, 14, 5, 6, 14, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck7 : root7.inspect (nodeTest targets flags 6 root6
    (fun i => hints7[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 6 ws))=true := by decide +kernel
theorem rootSafe7 : knownSafe targets 7 root7 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 6 _ _ rootSafe6 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck7
def root8 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64716] 51 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64648] 25 (.node [15, 32, 3840, 4369, 8946, 17476, 63624] 12 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63736] 6 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62464] 3 (.node [15, 32, 240, 1024, 4369, 8738, 20292, 34952, 61440] 1 (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 63624] 0 .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 63624] 2 .leaf .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63656] 5 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61440] 4 .leaf .leaf) .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 65416] 9 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64716] 8 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64170] 7 .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 34952, 61440] 11 (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 34952, 61440] 10 .leaf .leaf) .leaf))) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64170] 19 (.node [15, 160, 240, 3840, 4369, 8738, 17476, 63624, 64170] 16 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63736] 14 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63688] 13 .leaf .leaf) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 64170] 15 .leaf .leaf)) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64136] 18 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 63736] 17 .leaf .leaf) .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 61440] 22 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61472] 21 (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 63624] 20 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64170] 24 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63736] 23 .leaf .leaf) .leaf)))) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 61440] 38 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 61440] 32 (.node [15, 240, 1024, 4369, 8738, 20292, 63624] 29 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 65416] 27 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64716] 26 .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 34952, 61440] 28 .leaf .leaf)) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 34952, 61440] 31 (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 34952, 61440] 30 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 63624, 63736] 35 (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 63624, 64716] 34 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 64170] 33 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 62464] 37 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 63624] 36 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63736] 45 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64716] 42 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64170] 40 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 39 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64250] 41 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 63624] 44 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 65416] 43 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 63736] 48 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65416] 47 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64716] 46 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 50 (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 63624, 65416] 49 .leaf .leaf) .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65484] 77 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63656] 64 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65416] 58 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63736] 55 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61472] 53 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65416] 52 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 61440] 54 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64716] 57 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64170] 56 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648] 61 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656] 60 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65484] 59 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648] 63 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656] 62 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250] 71 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64136] 68 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64250] 66 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63688] 65 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64764] 67 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 65450] 70 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 64250] 69 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 65484] 74 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 64764] 73 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64648] 72 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65484] 76 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65450] 75 .leaf .leaf) .leaf)))) (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416] 90 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624] 84 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416] 81 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170] 79 (.node [15, 240, 3840, 4369, 8738, 17476, 63656] 78 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64648] 80 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716] 83 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624] 82 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4881, 8738, 17476, 63624] 87 (.node [15, 240, 3840, 4433, 8738, 17476, 63624] 86 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170] 85 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 34952, 61440] 89 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624] 88 .leaf .leaf) .leaf))) (.node [15, 3840, 4369, 8738, 8946, 17652, 20292, 34952, 61440] 96 (.node [15, 240, 4369, 8946, 12066, 17476, 20292, 34952, 61440] 93 (.node [15, 240, 4369, 8738, 20292, 35976, 61440] 92 (.node [15, 240, 4369, 8738, 20292, 34952, 62464] 91 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 95 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624] 94 .leaf .leaf) .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34984, 61440] 99 (.node [15, 3840, 4369, 8946, 17476, 34952, 61472] 98 (.node [15, 3840, 4369, 8946, 12066, 17476, 17652, 34952, 61440] 97 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624] 101 (.node [79, 240, 3840, 4369, 8738, 17476, 63624] 100 .leaf .leaf) .leaf))))))
set_option maxRecDepth 2400 in
def hints8 : Array (List Nat) := #[[14, 14, 14, 14, 3, 5, 5, 15, 5, 3, 3, 3, 3, 15, 3, 5, 5, 5, 15, 15], [14, 14, 98, 3, 5, 15, 5, 70, 3, 14, 71, 3, 15, 3, 3, 94, 5, 14, 95, 5, 15, 15, 14, 15], [14, 14, 14, 15, 14, 92, 3, 5, 15, 93, 3, 5, 37, 3, 5, 3, 3, 3, 3, 15, 13, 15, 3, 5, 5, 15, 15, 15, 15, 10, 15, 31], [1, 1, 1, 61, 5, 15, 5, 61, 73, 73, 61, 95, 5, 5, 61, 15, 15, 15, 61], [14, 14, 14, 5, 4, 5, 60, 72, 72, 94, 5, 5, 14, 4, 4, 60, 60, 60, 60], [0, 0, 3, 0, 15, 0, 37, 2, 37, 3, 3, 3, 3, 14, 15, 3, 103, 15, 37, 2, 3, 2, 15, 2, 3, 3, 15, 15, 3, 102, 15, 37], [14, 14, 14, 15, 14, 9, 15, 7, 3, 12, 13, 114, 3, 3, 77, 15, 14, 15, 15, 15, 3, 15, 3, 15, 37], [14, 14, 14, 14, 9, 15, 7, 3, 12, 115, 3, 3, 3, 14, 3, 14, 37, 15, 15, 15, 15, 10, 76, 15, 15], [14, 14, 14, 14, 9, 15, 7, 37, 7, 102, 102, 12, 7, 37, 7, 14, 37, 14, 31, 15, 15, 15, 15, 15, 10, 76, 15, 15], [14, 14, 14, 14, 15, 14, 9, 37, 9, 15, 7, 103, 103, 12, 9, 37, 9, 13, 77, 15, 14, 15, 15, 15, 15, 37, 15, 31], [14, 14, 78, 3, 5, 96, 3, 14, 97, 3, 15, 15, 3, 72, 5, 14, 73, 5, 15, 5, 5, 15, 14, 15], [14, 15, 14, 3, 3, 3, 106, 3, 14, 107, 3, 15, 15, 5, 5, 14, 15, 15, 15, 5, 13, 14, 15, 15, 14, 15, 15, 14, 15], [3, 14, 15, 15, 14, 3, 14, 14, 14, 14, 3, 3, 3, 3, 15, 15, 3, 13, 14, 15, 3, 15, 15, 15, 3, 10, 12, 15], [1, 5, 1, 15, 1, 5, 5, 2, 3, 35, 3, 5, 14, 15, 5, 15, 5, 2, 15, 2, 3, 15, 3, 15, 15], [14, 3, 14, 14, 15, 14, 9, 3, 15, 7, 12, 13, 15, 3, 87, 3, 87, 77, 15, 14, 15, 15, 3, 15, 3, 15, 63], [14, 3, 14, 14, 9, 3, 15, 7, 3, 7, 3, 12, 7, 3, 7, 3, 75, 3, 3, 14, 3, 14, 62, 15, 15, 15, 15, 10, 65, 15, 15], [14, 14, 14, 14, 9, 7, 15, 14, 14, 14, 15, 15, 3, 12, 115, 3, 3, 3, 3, 14, 37, 7, 7, 14, 7, 10, 76, 14, 10], [14, 14, 3, 14, 15, 14, 9, 9, 3, 13, 3, 3, 15, 7, 3, 12, 9, 3, 9, 74, 3, 64, 15, 14, 15, 15, 3, 15, 3, 15, 63], [0, 5, 0, 15, 0, 3, 3, 15, 3, 5, 4, 5, 30, 5, 3, 14, 15, 4, 15, 4, 15, 15, 5, 15, 5], [14, 3, 14, 14, 14, 9, 3, 3, 14, 3, 3, 15, 7, 12, 86, 86, 3, 14, 62, 15, 15, 15, 15, 10, 76, 15, 15], [14, 14, 14, 15, 14, 88, 3, 5, 15, 3, 3, 5, 15, 89, 5, 3, 37, 5, 3, 5, 5, 15, 13, 5, 5, 15, 15, 15, 15, 10, 15, 17], [0, 0, 0, 59, 3, 97, 3, 3, 59, 15, 3, 59, 71, 71, 59, 15, 15, 15, 59], [14, 14, 14, 3, 96, 3, 3, 14, 2, 3, 58, 70, 70, 2, 2, 58, 58, 58, 58], [14, 14, 14, 14, 15, 14, 9, 9, 37, 13, 15, 7, 105, 105, 12, 9, 37, 9, 77, 15, 14, 15, 15, 15, 15, 17, 15, 37], [14, 14, 14, 14, 9, 14, 17, 15, 7, 37, 7, 104, 104, 12, 7, 37, 7, 14, 37, 15, 15, 15, 15, 15, 10, 76, 15, 15], [1, 1, 5, 1, 15, 1, 37, 5, 105, 15, 37, 4, 37, 5, 5, 5, 5, 14, 15, 4, 5, 4, 15, 4, 5, 104, 15, 37, 5, 5, 15, 15], [14, 14, 14, 14, 9, 14, 37, 15, 7, 5, 12, 117, 5, 5, 5, 14, 5, 15, 15, 15, 15, 10, 76, 15, 15], [14, 14, 14, 15, 14, 9, 13, 77, 15, 14, 15, 7, 5, 12, 116, 5, 5, 15, 15, 15, 15, 37, 5, 15, 5], [14, 15, 14, 5, 15, 3, 3, 14, 15, 5, 5, 108, 5, 14, 109, 5, 15, 15, 15, 14, 15, 5, 13, 15, 14, 15, 15, 14, 15], [14, 5, 15, 15, 14, 14, 14, 5, 14, 14, 5, 15, 15, 5, 13, 14, 5, 5, 5, 15, 15, 5, 15, 15, 5, 10, 15, 12], [79, 5, 99], [78, 5, 98], [1, 1, 1, 67, 15, 13, 78, 3, 3, 67, 15, 13, 4, 15, 10, 15, 10, 67, 66, 98, 5, 5, 67, 4, 4, 66, 66, 66, 67, 66], [14, 14, 14, 9, 37, 14, 17, 7, 15, 14, 15, 15, 12, 110, 7, 7, 14, 7, 10, 76, 14, 10], [14, 14, 14, 14, 9, 14, 37, 7, 15, 15, 14, 14, 14, 15, 5, 12, 117, 5, 5, 5, 5, 7, 7, 14, 7, 10, 76, 14, 10], [9, 9, 9, 15, 9, 13, 15, 15, 15, 15, 114, 3, 3, 14, 77, 15, 13, 15, 15, 15, 15, 7, 15, 3, 12, 3, 3, 15, 37], [14, 15, 14, 14, 15, 14, 15, 3, 3, 3, 5, 15, 13, 15, 5, 3, 15, 13, 5, 5, 15, 15, 15, 15, 15, 10, 15, 10, 5, 5, 5, 13, 13, 13, 15, 17, 15, 31], [1, 1, 15, 1, 19, 15, 73, 73, 5, 61, 83, 5, 15, 13, 109, 5, 5, 24, 15, 15, 15, 61, 61, 15, 7, 15, 17, 15, 37, 15, 61], [14, 14, 14, 14, 4, 72, 72, 5, 60, 60, 5, 14, 9, 108, 5, 5, 14, 14, 4, 4, 52, 82, 60, 14, 10, 14, 17, 14, 44, 53, 60], [14, 14, 15, 14, 14, 15, 14, 13, 15, 15, 114, 3, 3, 3, 111, 14, 15, 13, 77, 15, 14, 15, 15, 15, 15, 3, 12, 15, 15, 3, 3, 15, 10, 15, 12, 15, 15, 15, 12, 3, 12, 15, 63], [14, 14, 15, 14, 14, 14, 15, 115, 3, 3, 3, 12, 14, 14, 3, 3, 3, 110, 15, 13, 14, 62, 15, 15, 15, 15, 15, 15, 10, 15, 15, 10, 15, 12, 14, 14, 14, 12, 3, 12, 76, 15, 15], [37, 9, 17, 14, 5, 37, 3, 3, 37, 3, 9, 14, 14, 7, 37, 15, 5, 37, 3, 7, 12, 15, 15], [14, 15, 14, 14, 14, 15, 12, 14, 63, 63, 15, 13, 14, 31, 15, 15, 15, 15, 15, 15, 10, 76, 76, 12, 15, 15, 15, 10, 15, 12, 12, 3, 12, 15, 15, 15], [14, 14, 15, 14, 14, 15, 14, 13, 15, 77, 77, 12, 15, 14, 15, 13, 15, 15, 15, 15, 12, 15, 62, 62, 15, 10, 15, 12, 12, 3, 12, 14, 14, 14, 15, 31], [14, 14, 14, 15, 14, 14, 15, 14, 15, 3, 3, 15, 13, 5, 5, 5, 15, 5, 5, 5, 5, 5, 15, 13, 15, 15, 15, 15, 15, 15, 15, 10, 15, 10, 13, 13, 13, 15, 62, 15, 63], [14, 14, 14, 15, 14, 14, 15, 14, 13, 113, 113, 15, 13, 13, 13, 15, 74, 3, 77, 15, 14, 15, 15, 15, 15, 15, 110, 15, 110, 15, 10, 15, 62, 62, 12, 12, 37, 12, 14, 14, 14, 15, 63], [14, 14, 15, 14, 14, 14, 15, 13, 14, 63, 15, 74, 5, 100, 14, 15, 15, 15, 15, 15, 15, 15, 10, 76, 15, 15, 15, 10, 10, 10, 15, 62, 62, 12, 12, 37, 12, 15, 15, 15], [14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 77, 15, 14, 15, 64, 5, 64, 15, 15, 15, 15, 15, 15, 15, 64, 37, 15, 10, 15, 12, 15, 15, 15, 12, 37, 12, 15], [9, 9, 9, 15, 9, 13, 37, 15, 15, 111, 14, 77, 15, 13, 15, 15, 15, 7, 15, 17, 15, 12], [9, 9, 9, 15, 9, 13, 14, 77, 15, 13, 15, 15, 15, 15, 116, 5, 5, 15, 15, 15, 15, 7, 15, 37, 15, 5, 12, 5, 5], [14, 14, 15, 14, 14, 14, 15, 112, 112, 75, 3, 111, 14, 111, 15, 13, 14, 62, 15, 15, 15, 15, 15, 15, 15, 10, 15, 10, 10, 10, 76, 15, 15, 15, 63, 63, 12, 12, 37, 12, 15, 15, 15], [14, 14, 15, 14, 14, 14, 15, 65, 65, 5, 14, 14, 65, 37, 15, 13, 14, 15, 15, 15, 15, 15, 15, 10, 15, 10, 76, 15, 15, 15, 12, 14, 14, 14, 12, 37, 12], [14, 14, 14, 15, 14, 14, 15, 14, 13, 15, 75, 101, 5, 77, 15, 14, 15, 13, 13, 13, 15, 15, 15, 15, 15, 15, 10, 15, 62, 15, 15, 63, 63, 12, 12, 37, 12, 14, 14, 14], [0, 0, 15, 0, 40, 107, 3, 3, 3, 15, 13, 41, 15, 3, 71, 71, 59, 81, 15, 15, 15, 15, 7, 15, 59, 59, 15, 31, 15, 37, 59], [14, 14, 14, 14, 106, 3, 3, 3, 14, 9, 14, 2, 3, 70, 70, 58, 58, 2, 14, 2, 56, 14, 10, 57, 80, 58, 14, 31, 14, 48, 58], [14, 14, 15, 14, 14, 15, 14, 13, 111, 15, 13, 15, 77, 77, 12, 15, 14, 15, 15, 15, 15, 15, 10, 15, 17, 12, 15, 63, 63, 15, 12, 12, 5, 12, 14, 14, 14], [14, 15, 14, 14, 14, 15, 13, 14, 17, 15, 110, 12, 14, 62, 62, 15, 15, 15, 15, 15, 15, 10, 15, 10, 76, 76, 12, 15, 15, 15, 12, 12, 5, 12, 15, 15, 15], [14, 14, 15, 14, 14, 14, 5, 15, 13, 14, 63, 15, 117, 5, 5, 5, 12, 14, 14, 5, 5, 15, 15, 15, 15, 15, 15, 10, 15, 10, 76, 15, 15, 15, 15, 12, 14, 14, 14, 12, 5, 12], [14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 77, 15, 14, 15, 15, 5, 116, 5, 5, 14, 15, 15, 15, 15, 15, 10, 15, 62, 5, 12, 15, 15, 5, 5, 15, 12, 15, 15, 15, 12, 5, 12], [37, 9, 31, 14, 3, 5, 9, 14, 14, 37, 5, 5, 37, 7, 37, 15, 3, 5, 7, 15, 15, 37, 12], [0, 3, 0, 2, 2, 3, 3, 0, 0, 12, 0, 0, 0, 0, 59, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 59, 3, 59, 3, 3, 2, 2, 3, 3, 12, 37, 58, 58, 37, 58, 2, 3, 2, 2, 2, 2, 58, 3, 3, 3, 3, 3, 3, 80, 80, 37, 59], [1, 1, 5, 4, 4, 1, 1, 5, 5, 12, 1, 1, 1, 1, 61, 5, 4, 4, 5, 5, 12, 37, 60, 60, 37, 60, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 61, 5, 61, 5, 5, 4, 4, 5, 4, 4, 4, 60, 5, 82, 82, 37, 61, 5, 5, 5, 5, 5], [0, 3, 0, 2, 2, 3, 3, 0, 0, 0, 0, 0, 59, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 81, 81, 31, 58, 2, 3, 2, 12, 2, 2, 2, 2, 58, 3, 3, 3, 58, 3, 58, 3, 3, 12, 31, 59, 59, 31, 59], [1, 1, 5, 4, 4, 1, 1, 5, 5, 1, 1, 1, 61, 5, 4, 4, 5, 5, 83, 83, 17, 60, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 12, 4, 4, 4, 4, 60, 5, 12, 17, 61, 61, 17, 61, 5, 5, 60, 5, 60, 5, 5], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 15, 12, 9, 37, 9, 7, 7, 3, 3, 3, 37, 12, 12, 12, 14, 3, 15, 12, 7, 7, 3, 37, 12, 12, 103, 12, 15, 12, 9, 37, 7, 7, 7, 12, 12, 7, 12, 15, 12, 7, 37, 7, 12, 12, 12, 15, 3, 15, 12, 12, 12, 102, 12, 15, 12, 7, 37], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 15, 12, 9, 36, 9, 7, 7, 3, 3, 5, 12, 12, 14, 3, 15, 12, 7, 7, 5, 5, 5, 12, 101, 12, 15, 12, 9, 37, 7, 7, 12, 7, 12, 15, 12, 7, 35, 7, 12, 12, 15, 12, 7, 37, 12, 12, 15, 5, 15, 12], [9, 9, 12, 9, 14, 9, 9, 37, 77, 12, 9, 14, 14, 7, 7, 15, 7, 3, 17, 15, 15], [9, 9, 12, 9, 14, 9, 9, 77, 12, 9, 14, 14, 7, 7, 7, 15, 7, 37, 15, 15], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 15, 12, 9, 32, 9, 7, 7, 3, 3, 5, 12, 12, 15, 12, 9, 37, 7, 7, 5, 5, 5, 12, 12, 14, 5, 15, 12, 7, 7, 12, 7, 12, 15, 12, 7, 30, 7, 12, 12, 15, 3, 15, 12, 12, 100, 12, 15, 12, 7, 37], [9, 9, 14, 9, 37, 3, 17, 14, 14, 7, 7, 12, 7, 15, 7, 7, 76, 12, 7, 15, 15], [9, 9, 9, 14, 9, 37, 14, 14, 7, 7, 12, 7, 15, 7, 7, 76, 12, 7, 15, 15], [9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 17, 9, 7, 7, 3, 3, 3, 111, 12, 12, 7, 7, 3, 110, 17, 17, 12, 12, 14, 17, 14, 9, 7, 7, 12, 12, 15, 7, 7, 17, 7, 12, 12, 12, 12, 15, 17, 15, 7], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 15, 12, 9, 37, 9, 7, 7, 5, 37, 12, 12, 105, 12, 15, 12, 9, 37, 7, 7, 5, 37, 5, 5, 12, 12, 12, 14, 5, 15, 12, 7, 7, 7, 12, 12, 7, 12, 15, 12, 7, 37, 7, 12, 12, 104, 12, 15, 12, 7, 37, 12, 12, 12, 15, 5, 15, 12], [9, 9, 9, 14, 9, 63, 37, 14, 14, 7, 7, 12, 7, 15, 7, 7, 76, 12, 7, 15, 15], [9, 9, 14, 9, 31, 14, 14, 37, 5, 7, 7, 12, 7, 15, 7, 7, 76, 12, 7, 15, 15], [9, 9, 12, 9, 14, 9, 9, 77, 12, 9, 14, 14, 7, 7, 7, 15, 7, 62, 37, 15, 15], [9, 9, 12, 9, 14, 9, 9, 77, 12, 9, 14, 14, 37, 7, 7, 15, 7, 31, 15, 15, 5], [9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 31, 9, 7, 7, 31, 31, 5, 12, 12, 14, 31, 14, 9, 7, 7, 5, 5, 5, 12, 12, 7, 7, 12, 12, 15, 7, 7, 31, 7, 12, 12, 15, 31, 15, 7, 12, 12], [0, 3, 0, 9, 2, 9, 3, 9, 0, 12, 59, 9, 7, 3, 3, 3, 3, 3, 3, 3, 3, 7, 2, 3, 3, 12, 58, 2, 3, 2, 12, 58, 7, 3, 12, 59], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 9, 14, 14, 9, 13, 13, 15, 15, 3, 3, 3, 111, 3, 15, 15, 3, 110, 14, 14, 62, 15, 15, 15, 15, 15, 7, 15, 7, 10, 10, 3, 63, 15, 15, 3], [1, 1, 5, 9, 4, 9, 1, 9, 5, 12, 61, 9, 7, 4, 5, 5, 12, 60, 7, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 12, 60, 7, 12, 61, 5], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 9, 14, 9, 13, 13, 15, 15, 5, 65, 63, 14, 14, 15, 15, 5, 5, 5, 5, 15, 15, 15, 15, 7, 15, 15, 7, 10, 10, 15, 15, 64, 62, 5, 5], [14, 14, 14, 15, 15, 14, 14, 14, 14, 63, 14, 14, 5, 14, 14, 13, 15, 15, 15, 3, 3, 15, 15, 5, 5, 13, 14, 111, 15, 15, 15, 5, 5, 15, 15, 5, 5, 13, 14, 15, 15, 91, 15, 15, 5, 15, 15, 3, 10, 5, 10, 15, 15, 15, 15, 15, 13, 12, 63, 63, 12], [14, 14, 15, 15, 14, 14, 14, 37, 14, 14, 14, 14, 9, 13, 15, 15, 5, 13, 14, 12, 37, 63, 15, 15, 15, 5, 14, 12, 12, 14, 14, 117, 5, 37, 15, 15, 15, 37, 15, 15, 15, 15, 7, 5, 10, 10, 15, 76, 12, 15, 15, 12, 37, 14, 14, 14, 14, 37], [14, 14, 14, 15, 15, 14, 14, 3, 14, 14, 90, 14, 14, 14, 14, 13, 15, 15, 15, 15, 15, 3, 3, 13, 5, 3, 14, 113, 15, 15, 15, 15, 15, 3, 5, 13, 5, 5, 14, 15, 15, 3, 15, 62, 15, 15, 15, 15, 15, 15, 15, 13, 5, 10, 12, 5, 10, 12, 62, 62, 15], [14, 14, 15, 15, 14, 37, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 15, 3, 112, 112, 14, 12, 12, 14, 14, 115, 3, 37, 15, 15, 3, 13, 14, 12, 37, 62, 15, 15, 37, 15, 15, 15, 15, 15, 7, 3, 10, 10, 12, 37, 14, 14, 14, 14, 37, 15, 76, 12, 15, 15], [3, 5, 15, 2, 11, 3, 11, 5, 11, 37, 8, 3, 15, 3, 3, 5, 75, 3, 5, 5, 10, 15, 5, 5, 5, 5, 5, 10, 101, 3, 5, 15, 15, 10, 15, 15, 65], [3, 5, 15, 4, 11, 3, 11, 5, 11, 37, 8, 15, 4, 3, 3, 5, 5, 10, 5, 15, 5, 74, 5, 3, 5, 5, 5, 10, 64, 5, 15, 5, 15, 10, 15, 15, 100], [14, 15, 15, 14, 14, 14, 14, 90, 14, 14, 14, 14, 14, 5, 14, 14, 15, 15, 3, 3, 3, 13, 5, 5, 5, 13, 14, 15, 15, 15, 15, 62, 15, 15, 15, 5, 15, 15, 10, 15, 15, 5, 5, 10, 15, 110, 15, 5, 15, 5, 10, 15, 15, 15, 15, 10, 12, 62, 62, 15, 12], [14, 14, 14, 14, 14, 15, 3, 3, 5, 14, 15, 15, 15, 15, 5, 15, 98, 99, 98, 15, 14, 15, 15, 14, 15, 14, 15], [14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 37, 14, 14, 14, 14, 9, 15, 15, 5, 5, 13, 13, 14, 77, 12, 14, 14, 15, 15, 15, 37, 15, 15, 15, 15, 7, 10, 5, 10, 15, 12, 37, 62, 15, 12, 12, 15, 15, 116, 5, 37, 12, 37, 15, 15, 15, 15, 37], [1, 15, 15, 13, 1, 13, 5, 13, 9, 1, 15, 15, 95, 109, 5, 13, 12, 61, 83, 15, 15, 5, 15, 15, 4, 5, 7, 61, 15, 61, 12, 5, 5, 5, 15, 61, 61], [14, 14, 14, 14, 14, 14, 5, 14, 1, 14, 10, 4, 94, 108, 5, 9, 14, 60, 60, 4, 10, 5, 4, 12, 7, 5, 10, 82, 12, 60, 5, 5, 12, 5, 14, 60, 60], [14, 14, 14, 14, 15, 3, 3, 5, 14, 15, 15, 15, 15, 15, 5, 5, 5, 15, 5, 15, 14, 15, 14, 15, 14, 14, 15], [14, 15, 15, 14, 14, 14, 14, 14, 3, 14, 14, 14, 14, 63, 14, 14, 15, 15, 5, 3, 5, 13, 5, 5, 5, 13, 14, 15, 15, 15, 3, 15, 15, 15, 15, 91, 15, 15, 10, 15, 15, 3, 3, 10, 15, 112, 15, 3, 15, 5, 10, 15, 15, 15, 15, 10, 12, 15, 12, 63, 63], [14, 15, 15, 14, 14, 14, 14, 14, 37, 14, 14, 14, 14, 14, 14, 9, 15, 15, 3, 113, 113, 3, 13, 13, 14, 77, 12, 14, 14, 15, 15, 37, 15, 15, 15, 15, 15, 7, 10, 15, 12, 12, 15, 15, 114, 3, 37, 3, 10, 12, 37, 15, 15, 15, 15, 37, 15, 12, 37, 63], [14, 14, 14, 14, 15, 5, 3, 5, 14, 15, 15, 15, 15, 3, 14, 15, 15, 5, 5, 5, 14, 15, 14, 15, 15, 14, 15], [14, 14, 14, 14, 14, 15, 5, 5, 5, 14, 15, 15, 15, 15, 15, 5, 15, 78, 79, 78, 14, 15, 15, 14, 15, 14, 15], [0, 15, 15, 13, 3, 13, 0, 13, 9, 0, 15, 15, 3, 13, 97, 107, 12, 59, 81, 15, 3, 15, 15, 15, 2, 3, 7, 12, 3, 3, 3, 59, 15, 59, 15, 59, 59], [14, 14, 14, 14, 3, 14, 14, 14, 0, 14, 10, 2, 3, 9, 96, 106, 14, 58, 58, 10, 3, 2, 2, 12, 7, 3, 10, 3, 3, 12, 3, 80, 12, 58, 14, 58, 58], [5, 14, 5, 14, 2, 14, 3, 5, 14, 14, 13, 11, 3, 3, 3, 5, 75, 3, 5, 5, 14, 11, 5, 5, 5, 5, 5, 14, 101, 3, 5, 13, 37, 6, 13, 13, 65], [3, 13, 11, 4, 3, 3, 5, 5, 14, 5, 14, 14, 4, 3, 14, 14, 5, 14, 11, 5, 5, 74, 5, 3, 5, 5, 5, 14, 64, 4, 5, 13, 37, 6, 13, 13, 100]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck8 : root8.inspect (nodeTest targets flags 7 root7
    (fun i => hints8[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 7 ws))=true := by decide +kernel
theorem rootSafe8 : knownSafe targets 8 root8 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 7 _ _ rootSafe7 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck8
def root9 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472] 15 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624] 7 (.node [15, 32, 3840, 4369, 8946, 17476, 34952, 61440] 3 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] 1 (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624] 2 .leaf .leaf)) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624] 5 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624] 4 .leaf .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 34952, 61440] 6 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 34952, 61440] 11 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 34952, 61440] 9 (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 61440] 8 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624] 10 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624] 13 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624] 12 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624] 14 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 34952, 61440] 23 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736] 19 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440] 17 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464] 16 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440] 18 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716] 21 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170] 20 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416] 22 .leaf .leaf))) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 34952, 61440] 27 (.node [15, 240, 3840, 4433, 8738, 17476, 34952, 61440] 25 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 34952, 61440] 24 .leaf .leaf) (.node [15, 240, 3840, 4881, 8738, 17476, 34952, 61440] 26 .leaf .leaf)) (.node [79, 240, 3840, 4369, 8738, 17476, 34952, 61440] 29 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 34952, 61440] 28 .leaf .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 34952, 61440] 30 .leaf .leaf)))))
set_option maxRecDepth 2400 in
def hints9 : Array (List Nat) := #[[14, 14, 14, 14, 14, 3, 5, 5, 15, 5, 3, 14, 3, 15, 3, 3, 3, 14, 15, 3, 5, 14, 5, 15, 5, 5, 14, 15, 15, 15, 15, 15, 14, 15], [14, 14, 14, 15, 14, 14, 92, 3, 5, 15, 93, 3, 5, 37, 3, 5, 3, 14, 3, 15, 3, 3, 3, 15, 13, 14, 15, 3, 5, 5, 14, 15, 15, 15, 15, 15, 15, 10, 15, 14, 15, 15, 14, 15, 15, 14, 15], [14, 3, 14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 92, 3, 15, 3, 93, 3, 3, 13, 15, 15, 3, 3, 3, 3, 3, 14, 15, 15, 3, 3, 14, 15, 15, 15, 15, 15, 10, 15, 15], [3, 14, 15, 15, 14, 3, 14, 14, 14, 14, 15, 3, 3, 3, 3, 14, 3, 3, 15, 3, 15, 15, 3, 13, 14, 14, 15, 15, 3, 15, 15, 15, 15, 3, 10, 14, 3, 15, 3, 14, 15, 15, 15, 14, 15, 15], [14, 5, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 5, 5, 5, 15, 5, 3, 5, 13, 15, 15, 3, 3, 75, 3, 5, 5, 14, 15, 15, 5, 5, 5, 5, 14, 101, 15, 15, 15, 15, 10, 15, 15, 65], [14, 14, 5, 5, 14, 15, 15, 14, 14, 14, 14, 14, 14, 3, 5, 13, 15, 15, 3, 3, 5, 5, 14, 5, 15, 5, 5, 5, 15, 15, 74, 5, 3, 5, 5, 5, 14, 64, 15, 15, 15, 15, 10, 15, 15, 100], [14, 14, 14, 15, 14, 14, 88, 3, 5, 15, 3, 3, 5, 14, 15, 15, 89, 5, 3, 37, 5, 3, 5, 14, 5, 15, 5, 15, 13, 5, 5, 14, 15, 15, 15, 15, 14, 15, 15, 10, 15, 14, 15, 15, 15, 14, 15], [14, 14, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 88, 5, 13, 15, 15, 5, 5, 14, 15, 5, 89, 5, 5, 15, 15, 5, 5, 5, 5, 5, 14, 15, 15, 15, 15, 15, 10, 15, 15], [14, 5, 15, 15, 14, 14, 14, 5, 14, 14, 15, 5, 15, 15, 5, 13, 14, 14, 15, 5, 5, 5, 14, 5, 5, 15, 5, 15, 15, 5, 15, 15, 15, 5, 10, 14, 15, 15, 14, 5, 15, 5, 15, 14, 15, 15], [14, 15, 14, 14, 15, 14, 14, 15, 3, 3, 3, 5, 15, 13, 14, 15, 15, 5, 3, 15, 13, 5, 5, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 10, 5, 5, 5, 13, 13, 13, 15, 14, 15, 15, 14, 15, 15, 14, 15, 15, 14, 15], [14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 3, 14, 14, 14, 14, 13, 15, 15, 15, 3, 3, 3, 3, 3, 14, 15, 15, 3, 3, 15, 3, 13, 13, 14, 15, 15, 15, 15, 3, 15, 15, 15, 10, 15, 15, 3, 10, 10, 15, 12, 15], [14, 14, 14, 15, 14, 14, 15, 14, 14, 15, 3, 3, 15, 13, 5, 5, 5, 14, 15, 5, 5, 5, 5, 5, 15, 13, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 15, 10, 13, 13, 13, 15, 14, 15, 15, 15, 15, 14, 15, 15, 14, 15], [14, 14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 90, 14, 14, 14, 14, 13, 15, 15, 3, 3, 15, 3, 13, 13, 5, 14, 15, 15, 15, 74, 5, 3, 5, 5, 5, 14, 15, 15, 15, 15, 15, 62, 15, 15, 15, 10, 15, 110, 15, 5, 10, 10, 15, 12, 62, 62, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 63, 14, 14, 13, 15, 15, 15, 3, 3, 75, 3, 5, 5, 14, 111, 15, 15, 5, 5, 5, 15, 5, 13, 13, 14, 15, 15, 15, 15, 15, 15, 91, 15, 15, 10, 15, 3, 10, 10, 15, 15, 15, 12, 63, 63], [14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 5, 14, 14, 13, 15, 15, 5, 5, 15, 5, 13, 13, 14, 15, 15, 15, 5, 5, 5, 5, 5, 14, 15, 15, 15, 15, 15, 5, 15, 15, 10, 15, 5, 10, 10, 15, 15, 15, 12], [0, 3, 0, 15, 15, 13, 3, 13, 0, 13, 59, 9, 0, 13, 15, 15, 3, 3, 3, 3, 3, 3, 12, 59, 3, 3, 15, 15, 15, 3, 3, 12, 59, 59, 81, 15, 15, 15, 15, 15, 2, 7, 3, 3, 15, 15, 59, 15, 59, 15, 59, 59], [1, 1, 5, 15, 15, 13, 1, 13, 5, 13, 61, 9, 1, 13, 15, 15, 5, 5, 12, 61, 61, 83, 15, 15, 5, 5, 5, 5, 5, 5, 12, 61, 5, 5, 15, 15, 15, 15, 15, 15, 4, 7, 61, 15, 61, 5, 5, 15, 15, 15, 61, 61], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 9, 10, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 3, 10, 2, 3, 3, 14, 58, 58, 2, 3, 2, 2, 12, 58, 7, 10, 3, 14, 12, 58, 3, 80, 12, 58, 58, 14, 58, 58], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 9, 10, 4, 5, 5, 14, 60, 60, 10, 5, 5, 5, 5, 5, 5, 5, 5, 14, 14, 5, 4, 4, 5, 4, 12, 60, 7, 10, 82, 12, 60, 60, 5, 14, 12, 60, 5, 14, 60, 60], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 14, 14, 9, 13, 13, 15, 15, 111, 14, 15, 15, 14, 77, 12, 15, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 7, 10, 15, 12, 15, 15, 12, 15, 63], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 14, 12, 14, 15, 15, 110, 14, 12, 14, 62, 15, 15, 15, 15, 15, 15, 15, 15, 15, 7, 10, 10, 15, 15, 76, 12, 15, 15, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 65, 14, 12, 14, 65, 63, 15, 15, 100, 14, 12, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 7, 10, 10, 15, 76, 12, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 14, 14, 9, 13, 13, 15, 15, 101, 14, 77, 12, 15, 14, 14, 14, 15, 15, 64, 14, 15, 15, 15, 15, 15, 15, 15, 7, 10, 15, 12, 15, 64, 62, 15, 12, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 63, 14, 14, 5, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 15, 15, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 5, 5, 15, 15, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 91, 15, 15, 5, 15, 15, 15, 15, 3, 10, 5, 10, 14, 15, 15, 15, 15, 15, 15, 15, 13, 14, 14, 63, 15, 15, 63, 14, 5, 15, 15, 5, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 3, 14, 14, 90, 14, 14, 14, 14, 14, 15, 13, 15, 15, 15, 15, 15, 3, 3, 13, 5, 3, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 3, 5, 13, 5, 5, 14, 14, 14, 15, 15, 15, 3, 15, 62, 15, 15, 15, 15, 15, 15, 15, 15, 15, 13, 5, 10, 14, 3, 15, 15, 3, 5, 10, 14, 14, 62, 15, 15, 62, 14, 15, 15, 15, 15, 14, 15, 15], [3, 5, 15, 2, 11, 3, 11, 5, 11, 65, 6, 15, 8, 3, 15, 3, 3, 5, 75, 3, 5, 5, 10, 65, 3, 15, 15, 5, 5, 5, 5, 5, 10, 65, 5, 15, 3, 5, 15, 2, 15, 15, 2, 10, 3, 15, 15, 15, 5, 15, 15, 15, 15, 65, 15, 15], [3, 5, 15, 4, 11, 3, 11, 5, 11, 69, 6, 15, 8, 15, 4, 3, 3, 5, 5, 10, 69, 3, 15, 5, 15, 5, 74, 5, 3, 5, 5, 5, 10, 64, 5, 15, 5, 15, 5, 4, 15, 15, 4, 10, 3, 15, 15, 15, 5, 15, 15, 15, 15, 69, 15, 15], [14, 15, 15, 14, 14, 14, 14, 90, 14, 14, 14, 14, 14, 5, 14, 14, 14, 15, 15, 15, 3, 3, 3, 13, 5, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 15, 62, 15, 15, 15, 5, 15, 15, 15, 15, 10, 15, 15, 5, 5, 10, 14, 15, 15, 15, 15, 5, 15, 5, 10, 15, 15, 15, 15, 10, 14, 14, 62, 15, 15, 62, 14, 14, 15, 15, 15, 14, 14, 5, 15, 5, 15, 14, 15, 15], [14, 15, 15, 14, 14, 14, 14, 14, 3, 14, 14, 14, 14, 63, 14, 14, 14, 15, 15, 15, 5, 3, 5, 13, 5, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 3, 15, 15, 15, 15, 91, 15, 15, 15, 15, 10, 15, 15, 3, 3, 10, 14, 14, 15, 15, 15, 15, 3, 15, 5, 10, 15, 15, 15, 15, 10, 14, 14, 3, 15, 3, 14, 15, 15, 15, 14, 14, 63, 15, 15, 63, 15, 14, 15, 15], [5, 14, 5, 14, 2, 14, 3, 5, 14, 14, 14, 1, 1, 13, 11, 3, 3, 3, 5, 75, 3, 5, 5, 14, 14, 14, 3, 11, 5, 5, 5, 5, 5, 14, 14, 14, 5, 3, 5, 14, 13, 68, 8, 6, 14, 13, 68, 3, 14, 13, 65, 5, 14, 14, 68, 14], [3, 13, 11, 4, 3, 3, 5, 5, 14, 14, 14, 3, 5, 14, 14, 4, 3, 14, 14, 5, 14, 14, 0, 0, 11, 5, 5, 74, 5, 3, 5, 5, 5, 14, 14, 14, 5, 4, 5, 14, 13, 64, 8, 6, 14, 13, 64, 3, 14, 13, 64, 5, 14, 14, 64, 14]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck9 : root9.inspect (nodeTest targets flags 8 root8
    (fun i => hints9[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 8 ws))=true := by decide +kernel
theorem rootSafe9 : knownSafe targets 9 root9 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 8 _ _ rootSafe8 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck9
def root10 : Cache := (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 61440] 4 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 34952, 61440] 2 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 34952, 61440] 1 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] 3 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] 7 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 61440] 6 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 61440] 5 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624] 8 .leaf .leaf)))
set_option maxRecDepth 2400 in
def hints10 : Array (List Nat) := #[[14, 3, 14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 92, 3, 15, 3, 93, 3, 3, 14, 3, 3, 15, 3, 13, 15, 15, 3, 3, 3, 3, 3, 14, 14, 14, 15, 15, 15, 3, 3, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 5, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 5, 5, 5, 15, 5, 3, 5, 14, 5, 15, 5, 13, 15, 15, 3, 3, 75, 3, 5, 5, 14, 14, 14, 15, 15, 15, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 5, 5, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 3, 5, 13, 15, 15, 3, 3, 5, 5, 14, 14, 14, 15, 5, 15, 5, 5, 5, 14, 5, 15, 5, 15, 15, 74, 5, 3, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 88, 5, 13, 15, 15, 5, 5, 14, 14, 14, 15, 15, 5, 89, 5, 5, 14, 5, 5, 15, 5, 15, 15, 5, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 3, 14, 14, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 3, 3, 3, 14, 14, 14, 15, 15, 15, 15, 3, 3, 15, 3, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 15, 10, 14, 14, 15, 15, 15, 15, 3, 10, 10, 15, 14, 14, 3, 15, 15, 15, 3, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 90, 14, 14, 14, 14, 14, 15, 13, 15, 15, 3, 3, 15, 3, 13, 13, 5, 14, 14, 14, 15, 15, 15, 15, 74, 5, 3, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 62, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 15, 5, 10, 10, 15, 14, 14, 62, 15, 15, 15, 62, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 63, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 75, 3, 5, 5, 14, 14, 14, 15, 15, 15, 5, 5, 5, 15, 5, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 91, 15, 15, 15, 15, 10, 15, 3, 10, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 14, 63, 15, 15, 15, 63, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 5, 14, 14, 14, 15, 13, 15, 15, 5, 5, 15, 5, 13, 13, 14, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 5, 15, 15, 15, 15, 10, 15, 5, 10, 10, 14, 15, 15, 15, 14, 14, 15, 15, 15, 15, 14, 14, 5, 15, 15, 15, 5, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 13, 15, 15, 14, 15, 15, 14, 15, 15, 15, 15, 10, 15, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck10 : root10.inspect (nodeTest targets flags 9 root9
    (fun i => hints10[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 9 ws))=true := by decide +kernel
theorem rootSafe10 : knownSafe targets 10 root10 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 9 _ _ rootSafe9 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck10
def root11 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf)
set_option maxRecDepth 2400 in
def hints11 : Array (List Nat) := #[[14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 13, 15, 15, 14, 14, 14, 15, 15, 15, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rootCheck11 : root11.inspect (nodeTest targets flags 10 root10
    (fun i => hints11[i]?.getD []) (fun tag ws => ExtraPrice.blended tag 10 ws))=true := by decide +kernel
theorem rootSafe11 : knownSafe targets 11 root11 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 10 _ _ rootSafe10 _ _ (fun t w => ExtraPrice.blended_ok t _ w) rootCheck11
theorem rootReject {C : Circuit} {j : Nat} (hm : Monotone2 C) (hs : C.size ≤ 11)
    (hf : PEqualNP.Represents.Represents A C) (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : inputs.Nodup).filter _
  have alive : live basicOps targets.toFinset 11 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have tag := candidate_live targets flags valid_flags (nonconstantList _ (by decide +kernel)) 11 root11 rootSafe11 hnd alive
  have yes : inputs.sublists.any (candidate targets flags 11 root11)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,tag⟩
  have no : inputs.sublists.any (candidate targets flags 11 root11)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end PEqualNP.Outside.L_clb_162

theorem PEqualNP.Outside.L_clb_162 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (855 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((855 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  rintro ⟨C, hm, hs, _, j, _, hf, hc⟩
  exact PEqualNP.Outside.L_clb_162.rootReject hm hs hf hc
