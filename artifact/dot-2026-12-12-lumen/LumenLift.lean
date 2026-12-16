import LumenInput

/-!
# Transfer the one-cell perturbation to an entire orbit

All times are measured relative to the pre-read record instant t.
Agreement is strict before t; the read at t itself changes.
-/
namespace LangtonsAnt.Pigment.Lumen
open Palette Ledger Bight
open Buoy (place)
set_option maxHeartbeats 790000
variable {f : FiniteState} {t N R : Nat} {o : Point} {r : Direction}

def Ready (f : FiniteState) (t : Nat) (r : Direction) (o : Point) :=
  Receipt (view r o f.toState t).board

theorem land (h : Probe) (a : High f t r o) (c : Ready f t r o) :
    (run (add f o).toState (t+247)).pos=place r o (5,2) ∧
    rotateDir (inverseRotation r) (run (add f o).toState (t+247)).dir=.north := by
  obtain ⟨x,d,_⟩ := Fuse.route a.framed.origin a.framed.east ((a.iff h).mpr c 247)
  have p := x.trans (placed h.2.2.1)
  have v : (run (Local f t r o) 247).dir=.north := by
    have dir {g : FiniteState} {i : Nat} (w : (g.run i).dir=.north) :
        (run g.toState i).dir=.north := by rw [←FiniteState.toState_run];exact w
    exact d.trans (dir h.2.2.2.1)
  unfold Local at p v
  have norm_dir (s : State) (n : Nat) : (view r o s n).dir=rotateDir (inverseRotation r) (run s n).dir := rfl
  rw [view_run,norm_dir] at v
  rw [depart r o (add f o).toState t 247,p]
  exact ⟨rfl,v⟩

theorem phase (h : Probe) (a : High f t r o) (c : Ready f t r o) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom (add f o).toState (t+247) 104 v ∧
      StandardHighwayFrom (add f o).toState (t+349) v := by
  apply Keel.clocked
  intro k
  have e := ((a.iff h).mpr c).signal h k
  unfold Local at e
  rw [view_run,view,normalize_readColor] at e
  exact e

theorem install (h : Probe) (a : High f t r o) (c : Ready f t r o)
    (n : N≤t) (w : 2*(R:Int)<Bight.level r o) :
    Dock.Extension f (add f o) N R 1 := by
  obtain ⟨v,d,_,z⟩ := phase h a c
  refine ⟨⟨[o],rfl,rfl,by simp,?_⟩,by simp [add],?_,
    ⟨rfl,rfl,shorten a.invisible.reads n⟩,⟨_,v,d,z⟩⟩
  · intro p m
    obtain rfl := List.mem_singleton.mp m
    have q := Bight.bounded r p
    exact ⟨a.old,by omega,t,n,(a.invisible.pose (Nat.le_refl _)).1.trans a.record.endAt⟩
  intro q
  refine List.nodup_append.mpr ⟨q,by simp,?_⟩
  intro p m y u e
  exact a.old ((e.trans (List.mem_singleton.mp u)) ▸ m)

def Often (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Inlet.Record s t r o ∧
    Receipt (view r o s t).board

theorem Often.direct (a : Often f.toState) (h : Probe) : Quay.Direct f 1 := by
  intro N R
  obtain ⟨t,r,o,b,z,c⟩ := a (2*Graft.radiusFor f N R+2)
  unfold Graft.radiusFor at b
  have q := Graft.dist f.toState t
  rw [z.endAt] at q
  change norm o≤norm f.pos+t at q
  have v := Bight.bounded r o
  exact ⟨add f o,install h ⟨z,by omega⟩ c (by omega) (by omega)⟩

#print axioms land
#print axioms phase
#print axioms install
#print axioms Often.direct
end LangtonsAnt.Pigment.Lumen
