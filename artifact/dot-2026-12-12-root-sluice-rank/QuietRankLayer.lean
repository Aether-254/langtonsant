import QuietRankFrame

/-!
# One temporal charge per occupancy rank

A rank j is active at a snapshot when at least j sites are
changed. A cohort of r≥j sites with minimum radius D ensures
rank j is active for at least 4D+8(r−j) snapshots in the
fixed interval [0,2n+3). The cohort can vary with j.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open HueArea (Slow Plateau count)
open Tubes (area)

def active (f : Nat → Nat) (j m : Nat) := if j≤f m then 1 else 0

def volume (s : State) (n : Nat) (xs : List Point) :=
  area (count s xs) 0 (2*n+3)

variable {s : State} {xs ys : List Point} {n j r t D : Nat} {f g : Nat → Nat}

theorem monotone (h : ∀ i, f i≤g i) (i j : Nat) : active f j i≤active g j i := by
  have := h i
  unfold active
  split <;> split <;> omega

theorem lens (hs : Slow f) (hd : 0<D) (ht : t+2*D≤n+1)
    (hp : Plateau f t (4*D) r) (hj : 0<j) (hr : j≤r) :
    4*(D+2*(r-j)) ≤ area (active f j) 0 (2*n+3) := by
  obtain ⟨hw,hk,_⟩ := HueArea.layers hs (by omega) hp (j:=r-j) (by omega)
  have hh := Tubes.lower (f:=active f j) (a:=t-4*(r-j)+1)
    (z:=t+4*D+4*(r-j)+1) (k:=1) (fun m ha hz => by
      have := hk m (by omega) (by omega)
      simp [active,show j≤f m by omega])
  have hz := Tubes.subwindow (active f j) (a:=0) (z:=2*n+3)
    (t:=t-4*(r-j)+1) (y:=t+4*D+4*(r-j)+1) (by omega) (by omega) (by omega)
  omega

theorem level (h : Band s n D ys) (hy : ys⊆xs) (hj : 0<j) (hr : j≤ys.length) :
    4*(D+2*(ys.length-j))≤area (active (count s xs) j) 0 (2*n+3) := by
  obtain ⟨t,ht,hp⟩ := center h
  have he := lens (HueArea.slow s h.nodup h.same) (positive h) ht hp hj hr
  exact Nat.le_trans he (Tubes.compare (fun i =>
    monotone (XorArea.restrict s h.nodup hy) i j) _ _)

theorem clip (f : Nat → Nat) (j : Nat) :
    (fun t => min (j+1) (f t))=fun t => min j (f t)+active f (j+1) t := by
  funext t
  unfold active
  split <;> omega

end LangtonsAnt.BlackCountBound.Sluice.RankArea
