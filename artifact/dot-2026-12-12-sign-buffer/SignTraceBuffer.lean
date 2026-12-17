import SignBufferBudget

/-!
# Array decoder for even-window observations

The public functions fromTape and readLocal take finite arrays and
lengths; neither one calls an ant simulator or needs a state. localTape
prepares their observations from an abstract film.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

def fromTape (xs : Tape) (L m : Nat) := output (unpack xs) L m

theorem table_size (xs : Tape) (L m : Nat) :
    (fromTape xs L m).size=L+1-m := output_size _ _ _

theorem table_eq (F : Film) (hc : need n≤L) (hm : m≤n) (hi : i+m≤L) :
    get (fromTape (pack F L ((n-1)/4)) L m) i=build F m i :=
  (output_ok hc hm _ i hi).trans (locality hc (covered F L n) hm i hi)

theorem table_sites (s : State) (hc : need n≤L) (hm : m≤n) (hi : i+m≤L) :
    get (fromTape (pack (reel s) L ((n-1)/4)) L m) i=size s i m :=
  (table_eq _ hc hm hi).trans (answer s i m)

def localTape (F : Film) (a n : Nat) :=
  pack (shiftedFilm F a) (horizon n) ((n-1)/4)

def readLocal (xs : Tape) (n : Nat) := get (fromTape xs (horizon n) n) 0

theorem local_count (F : Film) (a : Nat) (h : (n-1)/4=k) :
    fields (localTape F a n)=if k=1 then 10 else 6*k*k := by
  unfold localTape
  rw [h]
  exact tape_count _ h

theorem reader_eq (F : Film) (a n : Nat) :
    readLocal (localTape F a n) n=localSize F a n := by
  have hc : need n≤horizon n := Nat.le_max_right _ _
  have hi : 0+n≤horizon n := by unfold horizon;omega
  exact (table_eq (shiftedFilm F a) hc (Nat.le_refl _) hi).trans
    (locality hc (known _ _ _) (Nat.le_refl _) 0 hi).symm

theorem local_sites (s : State) (a n : Nat) :
    readLocal (localTape (reel s) a n) n=size s a n :=
  (reader_eq _ _ _).trans (localSize_eq s a n)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
