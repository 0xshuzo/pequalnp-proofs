import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18928.Sandwich
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_ext (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [v])
    refine ⟨v :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w = wiresFrom gs (w ++ [v]) := rfl
    rw [hstep, ht]
    simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_ext gs w
  rw [ht, List.length_append, hl]

lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_ext gs w
  rw [ht, List.getD_append _ _ _ _ h]


def Inc (p : Fin 12) (l : Fin 13) := p.succ=l ∨ p.succ=l+1 ∨ p.succ=l+3 ∨ p.succ=l+9
instance (p : Fin 12) (l : Fin 13) : Decidable (Inc p l) := by unfold Inc; infer_instance
def pt (p : Fin 12) := Fin.castAdd 13 p
def ln (l : Fin 13) := Fin.natAdd 12 l
def target (x : Fin 25 → Bool) := ∃ p l, Inc p l ∧ x (pt p)=true ∧ x (ln l)=true
instance (x : Fin 25 → Bool) : Decidable (target x) := by unfold target; infer_instance
def rd (D : Circuit) (p : Nat) (x : Fin 25 → Bool) := (D.wires (List.ofFn x)).getD p false
def one (a i : Fin 25) := decide (i=a)
def pair (a b i : Fin 25) := decide (i=a ∨ i=b)
def Fact (D : Circuit) (p q : Nat) (a : Fin 25) : Prop :=
  (∀x, (rd D p x && rd D q x)=true ↔ target x) ∧
  (∀i, rd D p (one i)=true ↔ i=a) ∧
  (∃i, rd D q (one i)=true) ∧
  (∀i, rd D q (one i)=true → target (pair a i))
def posted := ∀ (D : Circuit) (p q : ℕ) (a : Fin 25), Monotone2 D → Fact D p q a → 57≤D.size
def scalar (k : Nat) := ∀ (D : Circuit), Monotone2 D →
    (∀x : Fin 25 → Bool, D.eval (List.ofFn x)=true ↔ target x) → k≤D.size
theorem single : ∀i, ¬target (one i) := by decide +kernel
theorem edge (x : Fin 25 → Bool) (h0 : x 0=true) (h12 : x 12=true) : target x :=
  ⟨0,0,by decide,h0,h12⟩
theorem len (D : Circuit) (x : Fin 25 → Bool) : (D.wires (List.ofFn x)).length=25+D.size := by
  change (wiresFrom D.gates _).length=_
  rw [length_wiresFrom,List.length_ofFn]; rfl
theorem inp (D : Circuit) (x : Fin 25 → Bool) (i : Fin 25) : rd D i.val x=x i := by
  change (wiresFrom D.gates _).getD _ _=_
  rw [getD_wiresFrom_lt _ _ _ (by simpa using i.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
def snoc (D : Circuit) (op : GateOp) (a b : Nat) : Circuit :=
  ⟨D.gates++[⟨op,[a,b]⟩],25+D.size⟩
theorem mono_snoc (D : Circuit) (m : Monotone2 D) (op : GateOp) (a b : Nat)
    (h : op=.and ∨ op=.or) : Monotone2 (snoc D op a b) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact m _ hg
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨h, Nat.le_refl 2⟩
theorem wires_snoc (D : Circuit) (op : GateOp) (a b : Nat) (x : Fin 25 → Bool) :
    (snoc D op a b).wires (List.ofFn x) = D.wires (List.ofFn x) ++
      [op.eval [rd D a x, rd D b x]] := by
  change wiresFrom (D.gates++_) _=_
  rw [wiresFrom_append]; rfl
theorem old (D : Circuit) (op : GateOp) (a b i : Nat) (hi : i<25+D.size) (x : Fin 25 → Bool) :
    rd (snoc D op a b) i x=rd D i x := by
  unfold rd
  rw [wires_snoc,List.getD_append _ _ _ _ (by simpa only [len] using hi)]
theorem fresh (D : Circuit) (op : GateOp) (a b : Nat) (x : Fin 25 → Bool) :
    rd (snoc D op a b) (25+D.size) x=op.eval [rd D a x,rd D b x] := by
  unfold rd; rw [wires_snoc,←len D x]
  simp [List.getD_eq_getElem?_getD,rd]
theorem size_snoc (D : Circuit) (op : GateOp) (a b : Nat) :
    (snoc D op a b).size=D.size+1 := by simp [snoc,Circuit.size]

theorem sandwich : (scalar 58 → posted) ∧ (posted → scalar 55) := by
  constructor
  · intro low D p q a hm h
    let C := snoc D .and p q
    have hz := low C (mono_snoc D hm _ _ _ (Or.inl rfl)) (fun x => by
      change rd (snoc D .and p q) (25+D.size) x=true ↔ _
      rw [fresh]; simpa [GateOp.eval] using h.1 x)
    have hs : C.size=D.size+1 := size_snoc _ _ _ _
    omega
  · intro low D hm hc
    let U := snoc D .or D.output 0
    let V := snoc U .or D.output 12
    have hu := mono_snoc D hm .or D.output 0 (Or.inr rfl)
    have hv : Monotone2 V := mono_snoc U hu .or D.output 12 (Or.inr rfl)
    have su : U.size=D.size+1 := size_snoc _ _ _ _
    have sv : V.size=U.size+1 := size_snoc _ _ _ _
    have ho : D.output<25+D.size := by
      by_contra! no
      let x : Fin 25 → Bool := fun _ => true
      have yes := (hc x).mpr (edge x rfl rfl)
      have no' : (D.wires (List.ofFn x)).length ≤ D.output := by rwa [len]
      change (D.wires (List.ofFn x)).getD D.output false=true at yes
      rw [List.getD_eq_default _ _ no'] at yes
      contradiction
    have a (x : Fin 25 → Bool) : rd V (25+D.size) x=true ↔ target x ∨ x 0=true := by
      change rd (snoc U .or D.output 12) _ _ = true ↔ _
      rw [old _ _ _ _ _ (by omega)]
      change rd (snoc D .or D.output 0) _ _ = true ↔ _
      rw [fresh]
      have h0 : rd D 0 x=x 0 := inp D x (0:Fin 25)
      simp only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,h0,id_eq]
      exact or_congr (hc x) Iff.rfl
    have b (x : Fin 25 → Bool) : rd V (25+U.size) x=true ↔ target x ∨ x 12=true := by
      change rd (snoc U .or D.output 12) _ _=true ↔ _
      rw [fresh]
      have h12 : rd U 12 x=x 12 := inp U x (12:Fin 25)
      have hO : rd U D.output x=rd D D.output x := old D .or _ _ _ ho x
      simp only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,hO,h12,id_eq]
      exact or_congr (hc x) Iff.rfl
    have hf : Fact V (25+D.size) (25+U.size) 0 := by
      refine ⟨?_,?_,?_,?_⟩
      · intro x
        rw [Bool.and_eq_true,a,b]
        exact ⟨fun h => h.1.elim id (fun h0 => h.2.elim id (edge x h0)),fun h => ⟨Or.inl h,Or.inl h⟩⟩
      · intro i; rw [a]; simp [single,one,eq_comm]
      · exact ⟨12,(b _).mpr (Or.inr (by decide))⟩
      · intro i h
        obtain h|h := (b _).mp h
        · exact (single i h).elim
        · have eq : (12:Fin 25)=i := of_decide_eq_true h
          subst i
          exact edge _ (by decide) (by decide)
    have hh := low V _ _ _ hv hf
    omega
end PEqualNP.Outside.L_meta_18928.Sandwich
