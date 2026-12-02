import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_167.ProducerSupport
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
theorem sat_res {C D R : Clause V} (r : IsResolvent C D R) (a : V → Bool)
    (hc : ClauseSat a C) (hd : ClauseSat a D) : ClauseSat a R := by
  obtain ⟨v,_,_,rfl⟩ := r
  cases hv : a v with
  | false =>
    obtain ⟨l,hl,ev⟩ := hc
    have ne : l ≠ (v,true) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩
  | true =>
    obtain ⟨l,hl,ev⟩ := hd
    have ne : l ≠ (v,false) := by
      intro e
      subst l
      simp [hv] at ev
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), ev⟩


inductive Paid (B : List (Clause V)) : List (Clause V) → Prop where
  | base : Paid B B
  | step {p : List (Clause V)} {c d r : Clause V} (der : Paid B p)
      (cp : c ∈ p) (dp : d ∈ p) (rule : IsResolvent c d r) : Paid B (r::p)

theorem support {B π : List (Clause V)} (der : Paid B π)
    (G : Finset (Clause V)) (mem : ∀ c ∈ G, c ∈ π) :
    ∃ S : Finset (Clause V), (∀ c ∈ S, c ∈ B) ∧
      (∀ a, (∀ c ∈ S, ClauseSat a c) → ∀ c ∈ G, ClauseSat a c) ∧
      S.card + B.length ≤ π.length + G.card := by
  classical
  induction der generalizing G with
  | base => exact ⟨G,mem,fun _ h => h,by omega⟩
  | @step p c d r _ cp dp rule ih =>
    by_cases hr : r ∈ G
    · let H := insert c (insert d (G.erase r))
      have rest : ∀ g ∈ H, g ∈ p := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact cp
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact dp
        exact (List.mem_cons.mp (mem g (Finset.mem_of_mem_erase hg))).resolve_left
          (Finset.mem_erase.mp hg).1
      obtain ⟨S,hs,pre,sz⟩ := ih H rest
      refine ⟨S,hs,?_,?_⟩
      · intro a h g hg
        by_cases eq : g = r
        · subst g
          apply sat_res rule a
          · exact pre a h c (Finset.mem_insert_self _ _)
          · exact pre a h d (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact pre a h g (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨eq,hg⟩)))
      · have hi := Finset.card_insert_le c (insert d (G.erase r))
        have hj := Finset.card_insert_le d (G.erase r)
        have he := Finset.card_erase_add_one hr
        dsimp [H] at sz
        simp only [List.length_cons]
        omega
    · have rest : ∀ g ∈ G, g ∈ p := fun g hg =>
        (List.mem_cons.mp (mem g hg)).resolve_left (fun e => hr (e ▸ hg))
      obtain ⟨S,hs,pre,sz⟩ := ih G rest
      exact ⟨S,hs,pre,by simp only [List.length_cons]; omega⟩


theorem disjoint_lower {I : Type} [Fintype I] {B π : List (Clause V)}
    (G : Finset (Clause V)) (der : Paid B π) (mem : ∀ c ∈ G, c ∈ π)
    (board : I → V → Bool) (bad : ∀ i, ∃ g ∈ G, ¬ClauseSat (board i) g)
    (single : ∀ c ∈ B, ∀ i j, ¬ClauseSat (board i) c → ¬ClauseSat (board j) c → i=j) :
    Fintype.card I + B.length ≤ π.length + G.card := by
  classical
  obtain ⟨S,sub,im,sz⟩ := support der G mem
  have pick : ∀ i : I, ∃ c : ↥S, ¬ClauseSat (board i) c.val := by
    intro i
    by_contra! h
    obtain ⟨g,hg,wrong⟩ := bad i
    exact wrong (im _ (fun c hc => h ⟨c,hc⟩) g hg)
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    apply single (f i).val (sub _ (f i).property) i j (hf i)
    rw [eq]
    exact hf j
  have card : Fintype.card I ≤ S.card := by simpa using Fintype.card_le_of_injective f inj
  omega

abbrev Cell := Fin 5 × Fin 4
abbrev C := Clause Cell
def basis : List C := [
{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},
{((1,0),true),((1,1),true),((1,2),true),((1,3),true)},
{((2,0),true),((2,1),true),((2,2),true),((2,3),true)},
{((3,0),true),((3,1),true),((3,2),true),((3,3),true)},
{((4,0),true),((4,1),true),((4,2),true),((4,3),true)},
{((3,3),false),((4,3),false)},
{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},
{((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,1),true),((4,2),true)},
{((2,2),false),((3,2),false)},
{((2,2),false),((4,2),false)},
{((3,2),false),((4,2),false)},
{((3,2),false),((4,0),true),((4,1),true),((4,3),true)},
{((3,0),true),((3,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)},
{((2,3),false),((3,3),false)},
{((2,3),false),((4,3),false)},
{((1,1),false),((2,1),false)},
{((1,1),false),((3,1),false)},
{((1,1),false),((4,1),false)},
{((2,1),false),((3,1),false)},
{((2,1),false),((4,1),false)},
{((3,1),false),((4,1),false)},
{((3,1),false),((4,0),true),((4,2),true),((4,3),true)},
{((3,0),true),((3,2),true),((3,3),true),((4,0),true),((4,2),true),((4,3),true)},
{((1,2),false),((2,2),false)},
{((1,2),false),((3,2),false)},
{((1,2),false),((4,2),false)},
{((1,3),false),((2,3),false)},
{((1,3),false),((3,3),false)},
{((1,3),false),((4,3),false)},
{((0,0),false),((1,0),false)},
{((0,0),false),((2,0),false)},
{((0,0),false),((3,0),false)},
{((0,0),false),((4,0),false)},
{((1,0),false),((2,0),false)},
{((1,0),false),((3,0),false)},
{((1,0),false),((4,0),false)},
{((2,0),false),((3,0),false)},
{((2,0),false),((4,0),false)},
{((3,0),false),((4,0),false)},
{((3,0),false),((4,1),true),((4,2),true),((4,3),true)},
{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},
{((0,1),false),((1,1),false)},
{((0,1),false),((2,1),false)},
{((0,1),false),((3,1),false)},
{((0,1),false),((4,1),false)},
{((0,2),false),((1,2),false)},
{((0,2),false),((2,2),false)},
{((0,2),false),((3,2),false)},
{((0,2),false),((4,2),false)},
{((0,3),false),((1,3),false)},
{((0,3),false),((2,3),false)},
{((0,3),false),((3,3),false)},
{((0,3),false),((4,3),false)}
]
namespace One
def targets : Finset C := {{((0,0),true),((0,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}}
def bits : Array Nat := #[540968,540964,295200,295208,295204,524580,278824]
def board (i : Fin 7) (v : Cell) := (bits[i.val]!).testBit (4*v.1.val+v.2.val)
def yes (i : Fin 7) (c : C) := decide (∃ l ∈ c, board i l.1 = l.2)
theorem yes_false (i : Fin 7) (c : C) : yes i c = false ↔ ¬ClauseSat (board i) c := by
  simp [yes,ClauseSat]
theorem any_bad : ∀i : Fin 7, ∃ g ∈ targets, yes i g = false := by decide +kernel
theorem table : basis.all (fun c => decide (∀i j : Fin 7, yes i c = false → yes j c = false → i=j)) = true := by decide +kernel
theorem producer_bound {π : List C} (der : Paid basis π) (mem : ∀ c ∈ targets, c ∈ π) :
    59 ≤ π.length := by
  have out := disjoint_lower targets der mem board (fun i => (any_bad i).imp (fun g hg => ⟨hg.1,(yes_false i g).mp hg.2⟩))
    (fun c hc i j hi hj => (of_decide_eq_true (List.all_eq_true.mp table c hc)) i j ((yes_false i c).mpr hi) ((yes_false j c).mpr hj))
  have b : basis.length = 53 := by decide
  have g : targets.card = 1 := by decide +kernel
  rw [b,g,Fintype.card_fin] at out
  omega
end One
namespace Mixed
def targets : Finset C := {{((0,0),true),((0,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)},{((0,0),true),((0,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)},{((0,0),true),((0,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)},{((0,1),true),((0,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)},{((0,1),true),((0,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)},{((1,2),true),((1,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}}
def bits : Array Nat := #[74792,529448,272400,99368,295204,532802,540964,147842,98881,137220,529441,137236,136232,75796,66180,33345,279064,139592]
def board (i : Fin 18) (v : Cell) := (bits[i.val]!).testBit (4*v.1.val+v.2.val)
def yes (i : Fin 18) (c : C) := decide (∃ l ∈ c, board i l.1 = l.2)
theorem yes_false (i : Fin 18) (c : C) : yes i c = false ↔ ¬ClauseSat (board i) c := by
  simp [yes,ClauseSat]
theorem any_bad : ∀i : Fin 18, ∃ g ∈ targets, yes i g = false := by decide +kernel
theorem table : basis.all (fun c => decide (∀i j : Fin 18, yes i c = false → yes j c = false → i=j)) = true := by decide +kernel
theorem producer_bound {π : List C} (der : Paid basis π) (mem : ∀ c ∈ targets, c ∈ π) :
    65 ≤ π.length := by
  have out := disjoint_lower targets der mem board (fun i => (any_bad i).imp (fun g hg => ⟨hg.1,(yes_false i g).mp hg.2⟩))
    (fun c hc i j hi hj => (of_decide_eq_true (List.all_eq_true.mp table c hc)) i j ((yes_false i c).mpr hi) ((yes_false j c).mpr hj))
  have b : basis.length = 53 := by decide
  have g : targets.card = 6 := by decide +kernel
  rw [b,g,Fintype.card_fin] at out
  omega
end Mixed
end PEqualNP.Outside.L_pcx_167.ProducerSupport
