import CompassPhase
import PocketPairs

/-!
# What an ambiguous start costs

Removing the possible initial mark from the phase mask leaves the
ink forced by the later observations. Fill either the original cell
or a harmless spare. Both starts then have the same cardinality.
The construction here works at any nonreturning phase, whether
its original color is black or white.
-/
namespace LangtonsAnt.Pigment.Compass
open Dial Fuse Seal Meter SpanRay Pocket Fourteen
set_option maxHeartbeats 0
variable {i : Fin 104} {R : Nat} {p q : Point} {b : Board}

theorem tail_zone :
    Zone (i.val+1) p ↔ ∃ k, 0<k ∧ (run (face i) k).pos=p := by
  constructor
  · rintro (⟨j,e,x⟩|a)
    · refine ⟨j.val-i.val,by omega,?_⟩
      rw [face,←run_add,show i.val+(j.val-i.val)=j.val by omega]
      exact (face_pose j).1.trans x
    have start : SeedLive (run root 104).pos.1 (weight (run root 104).pos-2) p := by
      rw [root_next];exact a
    obtain ⟨k,_,x⟩ := Fuse.contact root_track.next.1 start
    refine ⟨104-i.val+k,by omega,?_⟩
    rw [face,←run_add,show i.val+(104-i.val+k)=104+k by omega,run_add]
    exact x
  rintro ⟨k,l,rfl⟩
  rw [face,←run_add]
  by_cases j : i.val+k<104
  · exact Or.inl ⟨⟨i.val+k,j⟩,by simp only;omega,(placed root_track root_start _).1.symm⟩
  right
  have t := root_track.next.1
  have z := seed_stays t.heading t.matches (i.val+k-104)
  rw [←run_add,show 104+(i.val+k-104)=i.val+k by omega,root_next] at z
  exact z

def Last (i : Fin 104) := ¬Zone (i.val+1) (point i)

def rest (i : Fin 104) := (mask i).erase (point i)

def price (i : Fin 104) := (rest i).length+1

theorem rest_mem : p∈rest i ↔ p≠point i ∧ p∈mask i :=
  (show (mask i).Nodup from rewind_nodup _).mem_erase_iff

theorem rest_nodup (i : Fin 104) : (rest i).Nodup :=
  List.Nodup.erase _ (rewind_nodup _)

theorem fill_unique (h : q=point i ∨ ¬Zone i.val q) : (q::rest i).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,rest_nodup _⟩
  intro m
  obtain ⟨a,b⟩ := rest_mem.mp m
  exact h.elim a (fun g => g (mem_mask.mp b).1)

theorem fill_near (fit : Pocket.Fits i R) (l : Near (point i) R q) (d : Direction) :
    Bounded (⟨q::rest i,point i,d⟩ : FiniteState).toState R := by
  intro p m
  have x : p∈q::rest i := of_decide_eq_true m
  rcases List.mem_cons.mp x with rfl|e
  · exact l
  exact fit _ (rest_mem.mp e).2

theorem fill_color (h : q=point i ∨ ¬Zone i.val q) (a : Zone i.val p) (e : p≠point i) :
    black (q::rest i) p=Base i p := by
  have ne : p≠q := by
    intro r
    rw [←r] at h
    exact h.elim e (fun g => g a)
  simp [black,Base,ne,rest_mem,e]

theorem fill_good (h : q=point i ∨ ¬Zone i.val q) (a : q=point i ↔ point i∈mask i) :
    Signal (shape i (q::rest i)).toState i := by
  change Reads i (black (q::rest i))
  apply reads_iff.mpr
  intro p z
  by_cases e : p=point i
  · rw [e]
    simp [black,rest_mem,eq_comm (a:=point i) (b:=q),a]
  rw [fill_color h z e]
  exact (reads_iff.mp (base_reads i)) p z

#print axioms tail_zone
#print axioms rest_mem
#print axioms fill_unique
#print axioms fill_near
#print axioms fill_color
#print axioms fill_good
end LangtonsAnt.Pigment.Compass
