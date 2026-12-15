import SealPhase
import PigmentBoard

/-!
# Recurrent headless seals

From finite initial support every standard orbit eventually exhibits
one seal every 104 updates. The first seal need not occur within a
known time. The two startup inequalities and white lines in Fresh
are genuine premises; the full live stencil and three displayed
stripes are tested, not an arbitrary fourteen-point subset.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette Fourteen
set_option maxHeartbeats 0
variable {s : State} {n : Nat} {X Y : Int}

theorem Track.blocks (h : Track s) (k : Nat) :
    Track (run s (104*k)) ∧ (run s (104*k)).pos=
      (s.pos.1+2*(k:Int),s.pos.2-2*(k:Int)) := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    refine ⟨ih.1.next.1,?_⟩
    rw [ih.1.next.2,ih.2]
    apply Prod.ext <;> simp only [addPoint] <;> omega

theorem Fresh.of_fits {D : Nat} (small : Fits s D) (x : (D/2:Int)<X-1)
    (y : Y< -(D/2:Int)) : Fresh s X Y := by
  obtain ⟨a,b⟩ := small
  unfold norm at a
  refine ⟨by omega,by omega,?_⟩
  intro p hp
  cases h : s.board p with
  | false => rfl
  | true =>
    have c := b p h
    unfold norm at c
    unfold Lines at hp
    omega

theorem list_all (hf : FiniteSupport s.board) : ∃ ps, Lists s.board ps := by
  obtain ⟨xs,h⟩ := hf
  refine ⟨xs.filter s.board,?_⟩
  intro p
  rw [List.mem_filter]
  exact ⟨fun e => ⟨h p e,e⟩,fun e => e.2⟩

theorem entry (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ T, ∀ k : Nat, Hits s (T+104*k) := by
  obtain ⟨f,rfl⟩ := finite_form hf
  obtain ⟨r,t,h⟩ := align hs
  rw [←FiniteState.toState_rotate] at h
  let u := f.rotate r
  let w := run u.toState t
  let K := radius u + norm w.pos + 4
  refine ⟨t+104*K,?_⟩
  intro k
  rw [Nat.add_assoc,←Nat.mul_add]
  let X := w.pos.1+2*((K+k : Nat) : Int)
  let Y := w.pos.2-2*((K+k : Nat) : Int)
  have old : Fresh u.toState X Y := Fresh.of_fits
    (fits_iff.mpr (Nat.le_refl (2*radius u)))
    (by unfold X K norm;omega) (by unfold Y K norm;omega)
  obtain ⟨ps,shown⟩ := list_all (finiteSupport_run u.toState u.finiteSupport (t+104*(K+k)))
  have l : Reports (run u.toState (t+104*(K+k))).board X Y ps :=
    ⟨fun p _ => shown p,fun _ _ _ _ => shown _⟩
  refine ⟨r,X,Y,ps,?_⟩
  rw [←FiniteState.toState_rotate]
  refine ⟨old,l,(badge_iff old l).mpr ?_⟩
  rw [run_add]
  obtain ⟨a,p⟩ := h.blocks (K+k)
  have mask := a.matches
  rw [p] at mask
  exact ⟨p,a.heading,mask⟩

theorem standard_iff (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n, Hits s n := by
  constructor
  · intro h
    obtain ⟨T,k⟩ := entry hf h
    exact ⟨_,k 0⟩
  exact fun ⟨_,h⟩ => h.standard

theorem slots (hf : FiniteSupport s.board) :
    ∃ T : Nat, ∀ n≥T, Hits s n ↔ EventuallyStandard s ∧ n%104=T%104 := by
  by_cases h : EventuallyStandard s
  · obtain ⟨T,H⟩ := entry hf h
    refine ⟨T,?_⟩
    intro n le
    constructor
    · intro hit
      have p := hit.phase (H 0)
      exact ⟨h,by simpa using p⟩
    rintro ⟨_,e⟩
    rw [show n=T+104*((n-T)/104) by omega]
    exact H _
  refine ⟨0,fun n _ => ?_⟩
  exact ⟨fun e => (h e.standard).elim,fun e => (h e.1).elim⟩

#print axioms Track.blocks
#print axioms Fresh.of_fits
#print axioms entry
#print axioms standard_iff
#print axioms slots
end LangtonsAnt.Pigment.Seal
