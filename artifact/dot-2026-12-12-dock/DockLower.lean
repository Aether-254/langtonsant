import DockThirteen

/-!
# Minimum ink in a protected immediate cyclic launch

Count only black sites in the forward half-plane. Sites behind the
launch line need not even have finite support. The price conclusion
here assumes an immediate canonical phase; no arbitrary transient.
-/
namespace LangtonsAnt.Pigment.Dock
open Fuse Dial Ledger
set_option maxHeartbeats 700000
variable {f : FiniteState} {s : State} {i : Fin 104} {ps : List Point}

theorem four_way (h : Signal s i) :
    Protected s ↔ i=0 ∨ i=75 ∨ i=77 ∨ i=78 :=
  (signal h).trans (finite.trans (catalogue i))

theorem phase_price (a : Protected f.toState) (h : Signal f.toState i) :
    13≤f.black.length ∧ (f.black.length≤13 → i=78) := by
  have u := h.lower
  rcases (four_way h).mp a with rfl|rfl|rfl|rfl
  · rw [others.1] at u;omega
  · rw [others.2.1] at u;omega
  · rw [others.2.2] at u;omega
  rw [candidate.2.2.2] at u
  exact ⟨u,fun _ => rfl⟩

theorem forced (a : Protected f.toState) (h : Signal f.toState i)
    (p : f.black.length≤13) :
    ∃ r v, translate v (rotateState r f.toState)=(bare 78).toState := by
  have e := (phase_price a h).2 p
  subst i
  exact h.tight (by rw [candidate.2.2.2];exact p)

def Covers (s : State) (ps : List Point) :=
  ∀ p, along s.dir s.pos≤along s.dir p → s.board p=true → p∈ps

theorem trim (a : Protected s) (u : Covers s ps) :
    ∃ g : FiniteState, g.black.length≤ps.length ∧ g.pos=s.pos ∧ g.dir=s.dir ∧
      EqualReads g.toState s := by
  let g : FiniteState := ⟨ps.filter s.board,s.pos,s.dir⟩
  refine ⟨g,List.length_filter_le ..,rfl,rfl,?_⟩
  have p (k) : Same g.toState s k := by
    apply (cylinder (s:=g.toState) (t:=s) rfl rfl).mpr
    intro j _
    apply Bool.eq_iff_iff.mpr
    change decide ((run s j).pos∈ps.filter s.board)=true ↔ _
    rw [decide_eq_true_eq,List.mem_filter]
    exact and_iff_right_of_imp (u _ (a j))
  exact fun i => p (i+1) i (by omega)

theorem half_price (a : Protected s) (u : Covers s ps) (h : Signal s i) :
    13≤ps.length ∧ (ps.length≤13 → i=78) := by
  obtain ⟨g,d,_,_,e⟩ := trim a u
  have p : Signal g.toState i := fun k => (e k).trans (h k)
  have b := phase_price ((preserve e).mpr a) p
  exact ⟨Nat.le_trans b.1 d,fun l => b.2 (Nat.le_trans d l)⟩

#print axioms four_way
#print axioms phase_price
#print axioms forced
#print axioms trim
#print axioms half_price
end LangtonsAnt.Pigment.Dock
