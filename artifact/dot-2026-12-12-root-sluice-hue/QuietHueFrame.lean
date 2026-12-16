import QuietHueChange

/-!
# A depth-dependent plateau on a homogeneous patch

At snapshot n the points in xs have all changed relative to
time zero. Their minimum absolute distance along coordinate b
is D>0. They need not lie on the same stripe or the same side
of the head. The phase of the closest point supplies a shared
4D-snapshot interval with every listed point still changed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea
open BoardTrace (coord)
open Tubes (area)

def distance (s : State) (b : Bool) (n : Nat) (p : Point) :=
  (coord b (run s n).pos-coord b p).natAbs

structure Patch (s : State) (b : Bool) (n D : Nat) (xs : List Point) : Prop where
  nodup : xs.Nodup
  same : Uniform xs
  changed : ∀ p∈xs, s.board p≠(run s n).board p
  far : ∀ p∈xs, D≤distance s b n p
  closest : ∃ p∈xs, distance s b n p=D

structure Frame (s : State) (xs : List Point) (n D t : Nat) : Prop where
  low : n≤t+2*D+1
  high : t+2*D≤n+1
  phase : ∀ i, (run s i).pos∈xs → i%4=t%4

variable {s : State} {b : Bool} {xs : List Point} {n D t i : Nat}

theorem frame (h : Patch s b n D xs) : ∃ t, Frame s xs n D t := by
  obtain ⟨p,hp,hd⟩ := h.closest
  obtain ⟨i,_,hi,rfl⟩ := contact (Nat.zero_le n) (h.changed p hp)
  have hh := Tubes.mode (s:=s) (b:=b) hi (X:=coord b (run s i).pos) rfl
  change 2*distance s b n (run s i).pos≤n-i+1 ∧
      (n+1-2*distance s b n (run s i).pos-i)%4≤2 at hh
  rw [hd] at hh
  let t := n+1-2*D-(n+1-2*D-i)%4
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_⟩
  intro j hj
  have := phase (s:=s) (i:=j) (j:=i) (h.same _ hj _ hp)
  unfold t
  omega

theorem untouched (h : Patch s b n D xs) (hf : Frame s xs n D t)
    (ha : t<i) (hz : i<t+4*D) : (run s i).pos∉xs := by
  intro hp
  have hh := h.far _ hp
  have := hf.phase i hp
  have := hf.low
  have := hf.high
  unfold distance at hh
  rcases Nat.le_total i n with hle|hle
  · have hl := Loans.leg (run s i) b (n-i)
    rw [←run_add,Nat.add_sub_of_le hle] at hl
    omega
  have hl := Loans.leg (run s n) b (i-n)
  rw [←run_add,Nat.add_sub_of_le hle] at hl
  omega

theorem level (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ha : t<n) (hz : n≤t+D)
    (he : ∀ i, t<i → i<t+D → (run s i).pos∉xs) :
    Plateau (count s xs) t D xs.length := by
  intro m hm hu
  apply hd.length_le_of_subset
  intro p hp
  apply member.mpr
  refine ⟨hp,?_⟩
  intro hc
  have hne : (run s m).board p≠(run s n).board p := by rw [←hc];exact hb _ hp
  rcases Nat.le_total m n with h|h
  · obtain ⟨i,hi,hj,rfl⟩ := contact h hne
    exact he i (by omega) (by omega) hp
  obtain ⟨i,hi,hj,rfl⟩ := contact h (Ne.symm hne)
  exact he i (by omega) (by omega) hp

theorem plateau (h : Patch s b n D xs) (hd : 0<D) (hf : Frame s xs n D t) :
    Plateau (count s xs) t (4*D) xs.length := by
  have := hf.low
  have := hf.high
  exact level h.nodup h.changed (by omega) (by omega) (fun _ => untouched h hf)

end LangtonsAnt.BlackCountBound.Sluice.HueArea
