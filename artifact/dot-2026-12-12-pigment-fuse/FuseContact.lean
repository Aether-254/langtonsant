import FuseRewind

/-!
# Contact times in the moving half-strip

The conventional live set is not an over-approximation. Every one
of its cells is queried, with an explicit deadline that grows by
one block per two columns. This supplies exact coverage at every
phase, including the infinite white exclusions.
-/
namespace LangtonsAnt.Pigment.Fuse
open Fourteen Seal Dial
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {p : Point}

private theorem first_some {k : Nat} {c : Bool} (e : first p k=some c) :
    ∃ l<k, (puppet l).1=p := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [first] at e
    cases h : first p k with
    | some d =>
      rw [h] at e
      obtain ⟨l,a,b⟩ := ih (h.trans e)
      exact ⟨l,by omega,b⟩
    | none =>
      rw [h] at e
      by_cases q : (puppet k).1=p
      · exact ⟨k,by omega,q⟩
      simp [q] at e

theorem contact_offset (h : Track s) (a b : Nat) (hb : b≤10) (ha : seedStart b≤a) :
    ∃ k<104*((a-seedStart b)/2+1), (run s k).pos=addPoint s.pos (Seal.offset a b) := by
  induction a using Nat.strongRecOn generalizing s with
  | ind a ih =>
    cases e : first (Seal.offset a b) 104 with
    | some c =>
      obtain ⟨k,j,x⟩ := first_some e
      exact ⟨k,by omega,by rw [(h.follows k).1,x]⟩
    | none =>
      have ok : rowOK a b=true := by
        by_cases u : a<8
        · exact row_table ⟨a,u⟩ ⟨b,by omega⟩ ha
        exact first_far (by omega) hb
      delta rowOK at ok
      rw [e] at ok
      have lo : seedStart b+2≤a := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      obtain ⟨k,j,x⟩ := ih (a-2) (by omega) h.next.1 (by omega)
      refine ⟨104+k,by omega,?_⟩
      rw [run_add,x,h.next.2]
      apply Prod.ext <;> simp only [addPoint,Seal.offset] <;> omega

def blocks (X B : Int) (p : Point) : Nat :=
  ((p.1-X).toNat - seedStart (weight p-B).toNat)/2+1

theorem contact (h : Track s) (a : SeedLive s.pos.1 (weight s.pos-2) p) :
    ∃ k<104*blocks s.pos.1 (weight s.pos-2) p, (run s k).pos=p := by
  obtain ⟨x,l,u,st⟩ := a
  obtain ⟨k,j,q⟩ := contact_offset h _ _ (by omega) st
  refine ⟨k,j,?_⟩
  rw [q]
  apply Prod.ext <;> simp only [weight,addPoint,Seal.offset] at * <;> omega

theorem live_iff (h : Track s) :
    SeedLive s.pos.1 (weight s.pos-2) p ↔ ∃ k, (run s k).pos=p := by
  constructor
  · intro a
    obtain ⟨k,_,x⟩ := contact h a
    exact ⟨k,x⟩
  rintro ⟨k,rfl⟩
  exact seed_stays h.heading h.matches k

def deadline (i : Fin 104) (p : Point) := 104-i.val+104*blocks 2 (-2) p

theorem zone_contact (a : Zone i.val p) :
    ∃ k<deadline i p, (run (face i) k).pos=p := by
  rcases a with ⟨j,e,x⟩|l
  · refine ⟨j.val-i.val,by unfold deadline;omega,?_⟩
    rw [face,←run_add,show i.val+(j.val-i.val)=j.val by omega]
    exact (face_pose j).1.trans x
  have start : SeedLive (run root 104).pos.1 (weight (run root 104).pos-2) p := by
    rw [root_next];exact l
  obtain ⟨k,t,x⟩ := contact root_track.next.1 start
  rw [root_next] at t
  change k<104*blocks 2 (-2) p at t
  refine ⟨104-i.val+k,by unfold deadline;omega,?_⟩
  rw [face,←run_add,show i.val+(104-i.val+k)=104+k by omega,run_add]
  exact x

theorem zone_visited (i : Fin 104) (k : Nat) : Zone i.val (run (face i) k).pos := by
  rw [face,←run_add]
  by_cases j : i.val+k<104
  · exact Or.inl ⟨⟨i.val+k,j⟩,by simp only;omega,(placed root_track root_start _).1.symm⟩
  right
  have t := root_track.next.1
  have z := seed_stays t.heading t.matches (i.val+k-104)
  rw [←run_add,show 104+(i.val+k-104)=i.val+k by omega,root_next] at z
  exact z

theorem zone_iff : Zone i.val p ↔ ∃ k, (run (face i) k).pos=p := by
  constructor
  · intro a
    obtain ⟨k,_,x⟩ := zone_contact a
    exact ⟨k,x⟩
  rintro ⟨k,rfl⟩
  exact zone_visited i k

#print axioms contact_offset
#print axioms contact
#print axioms live_iff
#print axioms zone_contact
#print axioms zone_iff
end LangtonsAnt.Pigment.Fuse
