import FlipLedger
import DiagonalStripVisits

/-!
# Visits at one site modulo four, read from endpoint data

The coefficient at the site is +1 for a horizontal arrival axis,
−1 for a vertical one. It is 2 on the two strict positive rays
and zero everywhere else. The head correction uses the incoming
edge (including the virtual edge at the initial state).
-/
namespace LangtonsAnt.ReadClock
open DiagonalStrip BoardTrace

def signAt (s : State) (p : Point) : Int := if upperColor s p then -1 else 1

theorem sign_run (s : State) (k : Nat) :
    signAt s (run s k).pos = if (run s k).dir.horizontal then 1 else -1 := by
  have h := axisParity_run s k
  unfold signAt upperColor
  unfold axisParity at h ⊢
  cases hd : (run s k).dir.horizontal <;> simp [hd] at h ⊢ <;> omega

abbrev Rays (p q : Point) : Prop :=
  (q.2 = p.2 ∧ p.1 < q.1) ∨ (q.1 = p.1 ∧ p.2 < q.2)

def inlet (p q : Point) (d : Direction) : Int :=
  match d with
  | .east  => if q.2 = p.2 ∧ p.1 < q.1 then 1 else 0
  | .west  => if q.2 = p.2 ∧ p.1 ≤ q.1 then 1 else 0
  | .north => if q.1 = p.1 ∧ p.2 < q.2 then 1 else 0
  | .south => if q.1 = p.1 ∧ p.2 ≤ q.2 then 1 else 0

def head (p : Point) (s : State) : Int := 2*inlet p s.pos s.dir

def needle (s : State) (p q : Point) : Int :=
  if q=p then signAt s q else if Rays p q then 2 else 0

set_option maxHeartbeats 1600000 in
theorem tick_local (p q : Point) (d : Direction) (b : Bool) :
    ((if q=p then 1 else 0) + 2*inlet p (move q (turn b d)) (turn b d) -
      2*inlet p q d - turnSign b *
      (if q=p then (if d.horizontal then 1 else -1) else if Rays p q then 2 else 0)) % 4 = 0 := by
  by_cases he : q=p
  · subst q
    cases d <;> cases b <;>
      simp [inlet,turn,turnSign,move,Direction.horizontal,Direction.left,Direction.right] <;> split <;> omega
  · have hd : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h => he (Prod.ext h.1 h.2)
    cases d <;> cases b <;>
      simp [he,inlet,turn,turnSign,move,Direction.left,Direction.right,Rays] <;>
      (repeat' first | split | omega)

theorem local_time (s : State) (p : Point) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Records (needle s p) s.board (run s n).board xs) :
    (((visitTimes s p n).length : Int) + head p (run s n) - head p s -
      bill (needle s p) s.board (run s n).board xs) % 4 = 0 := by
  apply ledger s 4 (needle s p) (head p) (fun k => (visitTimes s p k).length) (by rfl) _ n hd hc
  intro k
  have he : (visitTimes s p (k+1)).length = (visitTimes s p k).length +
      (if (run s k).pos = p then 1 else 0) := by
    by_cases hp : (run s k).pos = p <;> simp [visitTimes,List.range_succ,hp]
  rw [he,Int.natCast_add,show ∀ a b : Int, a+b-a=b by intros;omega]
  have hi : (((if (run s k).pos = p then 1 else 0 : Nat)) : Int) =
      (if (run s k).pos = p then 1 else 0 : Int) := by split <;> rfl
  rw [hi,run_succ]
  unfold needle
  rw [sign_run]
  exact tick_local p _ (run s k).dir ((run s k).board (run s k).pos)

theorem recovered (s : State) (p : Point) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Records (needle s p) s.board (run s n).board xs) :
    ((visitTimes s p n).length : Int) % 4 =
      (bill (needle s p) s.board (run s n).board xs + head p s - head p (run s n)) % 4 := by
  have := local_time s p n hd hc
  omega

theorem quiet_rays (s : State) (p : Point) (n : Nat)
    (hc : ∀ q, Rays p q → s.board q = (run s n).board q) :
    ((visitTimes s p n).length : Int) % 4 =
      (change s.board (run s n).board p * signAt s p + head p s - head p (run s n)) % 4 := by
  have hm : Records (needle s p) s.board (run s n).board [p] := by
    intro q hn hq
    by_cases he : q=p
    · simp [he]
    have hr : ¬ Rays p q := fun h => hq (hc q h)
    simp [needle,he,hr] at hn
  simpa [bill,needle] using recovered s p n (by simp) hm

theorem silent (s : State) (p : Point) (n : Nat)
    (hc : ∀ q, Rays p q → s.board q = (run s n).board q)
    (hp : s.board p = (run s n).board p)
    (he : head p s = head p (run s n)) :
    (visitTimes s p n).length % 4 = 0 := by
  have hh := quiet_rays s p n hc
  rw [show change s.board (run s n).board p = 0 by unfold change;rw [hp];omega, he] at hh
  simp at hh
  omega

theorem one_ray (s : State) (p a : Point) (n : Nat)
    (ha : Rays p a) (hb : s.board a ≠ (run s n).board a)
    (hc : ∀ q, Rays p q → q ≠ a → s.board q = (run s n).board q)
    (hp : s.board p = (run s n).board p)
    (he : head p s = head p (run s n)) :
    (visitTimes s p n).length % 4 = 2 := by
  have hm : Records (needle s p) s.board (run s n).board [a] := by
    intro q hn hq
    have hu : q ≠ p := fun h => hq (h.symm ▸ hp)
    by_cases h : q=a
    · simp [h]
    have hr : ¬ Rays p q := fun hr => hq (hc q hr h)
    simp [needle,hu,hr] at hn
  have hx : a ≠ p := by intro h;subst a;exact hb hp
  have hh := recovered s p n (by simp) hm
  cases hs : s.board a <;> cases ht : (run s n).board a <;>
    simp [bill,change,needle,hx,ha,he,hs,ht] at hb hh <;> omega

end LangtonsAnt.ReadClock
