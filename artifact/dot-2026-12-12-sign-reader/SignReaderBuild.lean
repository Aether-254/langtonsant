import SignReaderSignal

/-!
# An even-film decoder with no oracle for an ant orbit

Build shorter rows first. If the last visit closes a consecutive
return, there is no increment. Otherwise the increment is copied
from the shorter shifted window, never using subtraction.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

def bump (low mid : Nat → Nat) (i : Nat) :=
  if mid (i+1)=low (i+1) then mid i else mid i+1

def nextRow (F : Film) (m : Nat) (low mid : Nat → Nat) (i : Nat) :=
  if (m+2)%4=1 then
    if launch F m low mid i then mid i else bump low mid i
  else bump low mid i

def build (F : Film) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | m+2 => nextRow F m (build F m) (build F (m+1))

theorem bump_correct (hn : ¬Next s i (i+(m+1))) :
    bump (row s m) (row s (m+1)) i = size s i (m+2) := by
  have he := mixed s i m
  rw [tick_off hn] at he
  have := step_options s (i+1) m
  unfold bump row
  split <;> omega

theorem same (h : Next s i (i+(m+1))) : size s i (m+1)=size s i (m+2) := by
  have hf : ¬First s i (i+(m+1)) := fun he => he i (Nat.le_refl _) h.order h.same
  rw [step s i (m+1),tick_off hf]
  omega

theorem nextRow_correct (s : State) (m : Nat) :
    nextRow (reel s) m (row s m) (row s (m+1)) = row s (m+2) := by
  funext i
  unfold nextRow
  split
  · rename_i hr
    split
    · rename_i he
      exact same ((launched s hr i).mp he)
    rename_i hn
    exact bump_correct (fun hx => hn ((launched s hr i).mpr hx))
  rename_i hr
  exact bump_correct (fun he => by have := Wall.clock (Next.same he);omega)

theorem built (s : State) (n : Nat) : build (reel s) n = row s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => exact funext (fun i => (singleton s i).symm)
    | m+2 =>
      rw [build,ih m (by omega),ih (m+1) (by omega),nextRow_correct]

theorem answer (s : State) (a n : Nat) : build (reel s) n a = size s a n := by
  rw [built]
  rfl

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
