import MeterHundred

/-!
# Pairs of starts indistinguishable by their initial read trace

The two starts have equal initial black counts, positions and
directions. The whole recorded prefix agrees, including the
positions and directions after each of its steps. The initial lists
of black sites, in contrast, are not revealed to the observer.
-/
namespace LangtonsAnt.Pigment.Meter
open Dial Fuse Seal
set_option maxHeartbeats 0
variable {i : Fin 104} {n c : Nat} {p : Point} {ps : List Point} {f g : FiniteState}

structure Twins (n c : Nat) (f g : FiniteState) : Prop where
  left : f.black.Nodup
  right : g.black.Nodup
  sizeL : f.black.length=c
  sizeR : g.black.length=c
  pos : f.pos=g.pos
  dir : f.dir=g.dir
  same : Same f.toState g.toState n
  good : Immediate f.toState
  bad : ¬Immediate g.toState

theorem Twins.shorten (h : Twins n c f g) {m : Nat} (l : m≤n) : Twins m c f g :=
  { h with same := fun k a => h.same k (by omega) }

theorem Twins.motion (h : Twins n c f g) (k : Nat) (l : k≤n) :
    (run f.toState k).pos=(run g.toState k).pos ∧
    (run f.toState k).dir=(run g.toState k).dir := by
  have a := route (s:=f.toState) (t:=g.toState) (n:=k) h.pos h.dir
    (fun j e => h.same j (by omega))
  exact ⟨a.1,a.2.1⟩

def spare : Point := (-1,0)

theorem unused (i : Fin 104) : ¬Zone i.val spare := by
  rintro (⟨j,_,e⟩|l)
  · have a := (limits j).1
    rw [e] at a
    exact (by decide : ¬(0≤spare.1)) a
  exact (by decide : ¬(2≤spare.1)) l.1

theorem spare_not (i : Fin 104) : spare∉mask i := fun m => unused i (mem_mask.mp m).1

theorem spare_good (i : Fin 104) : Signal (shape i (spare::mask i)).toState i := by
  apply (match_list (i:=i) (ps:=spare::mask i)).mpr
  refine ⟨fun _ m => List.mem_cons_of_mem _ m,?_⟩
  intro p m a
  rcases List.mem_cons.mp m with rfl|e
  · exact (unused i a).elim
  exact e

theorem avoid (a : Window (shape i ps).toState i n)
    (off : ∀ j<n, (run (face i) j).pos≠p) :
    Window (shape i (p::ps)).toState i n := by
  have e := (phase_prefix (i:=i) (b:=black ps) (n:=n)).mp a
  apply (phase_prefix (i:=i) (b:=black (p::ps)) (n:=n)).mpr
  intro j l
  rw [←e j l]
  simp [black,off j l]

theorem large_twins (i : Fin 104) (n : Nat) :
    ∃ f g, Twins n ((mask i).length+1) f g := by
  let future := (List.range (n+104)).map fun k => (run (face i) k).pos
  obtain ⟨p,z,m⟩ := farther i (mask i++future)
  have off : p∉mask i := fun e => m (List.mem_append_left _ e)
  have window : Window (shape i (p::mask i)).toState i (n+104) := by
    apply avoid (fun k _ => bare_signal i k)
    intro k l e
    exact m (List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr l,e⟩))
  refine ⟨shape i (spare::mask i),shape i (p::mask i),
    List.nodup_cons.mpr ⟨spare_not i,rewind_nodup _⟩,
    List.nodup_cons.mpr ⟨off,rewind_nodup _⟩,rfl,rfl,rfl,rfl,?_,⟨i,spare_good i⟩,?_⟩
  · exact fun k l => (spare_good i k).trans (window k (by omega)).symm
  rintro ⟨j,h⟩
  obtain ⟨k,_,d⟩ := from_one_more z off
  exact d (pinned h.periodic window (by omega) k)

theorem twelve_twins (n : Nat) : ∃ f g, Twins n 12 f g := by
  have a := large_twins 12 n
  rw [(cardinal 12).2.2.1.mpr (Or.inl rfl)] at a
  exact a

#print axioms Twins.motion
#print axioms spare_good
#print axioms avoid
#print axioms large_twins
#print axioms twelve_twins
end LangtonsAnt.Pigment.Meter
