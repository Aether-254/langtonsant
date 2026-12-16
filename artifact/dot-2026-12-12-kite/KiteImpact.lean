import KiteTransfer
import KeelBoot

/-!
# All three added marks are active, far away and new
-/
namespace LangtonsAnt.Pigment.Kite
open Palette Dock Ledger
set_option maxHeartbeats 750000
variable {L t X N R : Nat} {r : Direction} {Y : Int} {f g : FiniteState} {p : Point}

theorem marked : ∀ q∈starter.black, ∃ j∈[0,3,39], (run starter.toState j).pos=q := by
  intro q h
  have w := checked.2.2.2.2
  change q∈([(0,0),(1,0),(1,2)] : List Point) at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨3,by decide,Keel.located w.1⟩
  exact ⟨39,by decide,Keel.located w.2.1⟩

theorem Entry.hits (a : Entry f.toState L t r X Y) (b : 2*radius f≤L)
    (e : p∈patch starter X r Y) :
    ∃ j∈[0,3,39], (run (attach f starter X r Y).toState (t+j)).pos=p := by
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨j,u,v⟩ := marked _ h
  exact ⟨j,u,by rw [(a.pose b j).1,v]⟩

theorem Entry.behind (a : Entry f.toState L t r X Y) (b : 2*radius f≤L) :
    rotatePoint r (run (attach f starter X r Y).toState (t+50)).pos=addPoint (hub X Y) (-1,3) := by
  rw [(a.pose b 50).1,forward,Keel.located checked.2.2.2.2.2.2]

theorem Entry.activated (a : Entry f.toState L t r X Y) (b : 2*radius f≤L)
    (q : N≤t) (l : 2*R≤L) : Extension f (attach f starter X r Y) N R 3 := by
  have z := a.kept
  obtain ⟨v,d,_,e⟩ := Keel.clocked (a.phase b)
  refine ⟨⟨patch starter X r Y,rfl,patch_size ..,unique ..,?_⟩,
    attach_size ..,a.added b,⟨rfl,rfl,shorten z.reads q⟩,⟨_,v,d,e⟩⟩
  intro p h
  obtain ⟨j,_,w⟩ := a.hits b h
  have f1 := a.outside h
  have f2 := (compare p).2
  exact ⟨vacant b f1,by omega,t+j,by omega,w⟩

#print axioms marked
#print axioms Entry.hits
#print axioms Entry.behind
#print axioms Entry.activated
end LangtonsAnt.Pigment.Kite
