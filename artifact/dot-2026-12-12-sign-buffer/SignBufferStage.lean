import SignBufferRender

/-!
# Two successive tables as the recursion state

The interval has L queries. A row of length m has L+1−m cells,
one for each contained starting offset. The row for m=0 includes
the empty window immediately after the last query.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}
  {F G : Film} {α : Type}

abbrev Tables := Array Nat × Array Nat

def stage (F : Film) (L : Nat) : Nat → Tables
  | 0 => (tab (L+1) (fun _ => 0),tab L (fun _ => 1))
  | m+1 =>
    let old := stage F L m
    (old.2,render L F m old.1 old.2)

def output (F : Film) (L : Nat) : Nat → Array Nat
  | 0 => tab (L+1) (fun _ => 0)
  | m+1 => (stage F L m).2

theorem stage_size (F : Film) (L m : Nat) :
    (stage F L m).1.size=L+1-m ∧ (stage F L m).2.size=L+1-(m+1) := by
  induction m with
  | zero => simp [stage,size_tab]
  | succ m ih =>
    rw [stage]
    exact ⟨ih.2,render_size _ _ _ _ _⟩

theorem output_size (F : Film) (L m : Nat) :
    (output F L m).size=L+1-m := by
  cases m with
  | zero => exact size_tab _ _
  | succ m => exact (stage_size F L m).2

theorem same_input (F : Film) (L n : Nat) : Know F F L n :=
  fun _ _ _ _ _ => rfl

theorem stage_ok (hc : need n≤L) (hm : m+1≤n) (F : Film) :
    Agree (get (stage F L m).1) (build F m) L m ∧
    Agree (get (stage F L m).2) (build F (m+1)) L (m+1) := by
  induction m with
  | zero =>
    constructor
    · exact fun i hi => get_tab (by omega : i<L+1)
    exact fun i hi => get_tab (by omega : i<L)
  | succ m ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    rw [stage]
    refine ⟨hb,?_⟩
    intro i hi
    exact (render_ok hc hm hi _ _).trans
      (next_eq hc (same_input F L n) hm ha hb i hi)

theorem output_ok (hc : need n≤L) (hm : m≤n) (F : Film) :
    Agree (get (output F L m)) (build F m) L m := by
  cases m with
  | zero => exact fun i hi => get_tab (by omega : i<L+1)
  | succ m => exact (stage_ok hc hm F).2

theorem output_answer (s : State) (hc : need n≤L) (hm : m≤n) (hi : i+m≤L) :
    get (output (reel s) L m) i=size s i m :=
  (output_ok hc hm _ i hi).trans (answer s i m)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer
