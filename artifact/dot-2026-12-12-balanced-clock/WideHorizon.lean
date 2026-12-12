import RankedProject

/-!
# Parametric port shifts for a padded horizon

The rank and packed-matrix checker does not depend on a clock period.
The only dependence is the shift at a wrap of the horizontal lane.
Here we allow any horizon H divisible by four and no greater than 148.
-/

namespace LangtonsAnt.RankPorts
open Packed

structure WideHorizon where
  ticks : Nat
  fits : ticks ≤ 148
  multiple : ticks % 4 = 0

namespace WideHorizon

def half (H : WideHorizon) : Int := (H.ticks : Int)/2

def dx (d : Direction) : Int :=
  match d with
  | .east => 1
  | .west => -1
  | _ => 0

def shift (H : WideHorizon) (s p _r : Bool) : Int :=
  if p then (if s then 1+H.half else 1-H.half) else 1

def lag (H : WideHorizon) (s p a b : Bool) : Int :=
  if a then H.shift s p (b ^^ p) else -H.shift (!s) (!p) b

def send (H : WideHorizon) (s p : Bool) (f : Ports Int) : Ports Int :=
  fun a b => (f (!a) (previousLane p a b)).map (· + H.lag s p a b)

def push (H : WideHorizon) (s p : Bool) (r : Proposal) (m : Table) : Frontier :=
  fun a b => port false (!a) (stamp r m (previousLane p a b) (H.lag s p a b))

theorem lag_small (H : WideHorizon) (s p a b : Bool) :
    -128 ≤ H.lag s p a b ∧ H.lag s p a b ≤ 128 := by
  have := H.fits
  cases s <;> cases p <;> cases a <;> cases b <;> simp [lag, shift, half] <;> omega

theorem push_ok (H : WideHorizon) {ts : List Int} {r : Proposal} {v : Row Int} {m : Table}
    (h : Placed ts r v) (hm : Model (times v) m) (s p : Bool) :
    Models (H.push s p r m) (H.send s p (ports false v)) := by
  refine ⟨times v, ?_⟩
  intro a b
  obtain ⟨h₀, h₁⟩ := H.lag_small s p a b
  let c := previousLane p a b
  constructor
  · unfold push send ports
    rw [← port_retime, h.read_stamp m c h₀, port_retime]
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨e, i⟩, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨_, hb, _⟩ := List.mem_zipIdx hi
    have hi' : i < (times v).length := by
      change i < beginLane r c + (r c).length at hb
      rw [(h.lanesEq c).size] at hb
      generalize c = z at hb
      cases z <;> simp [beginLane, times, join, (h.lanesEq false).size] at hb ⊢ <;> omega
    refine ⟨hi', ?_, ?_, ?_⟩
    · change Holds (pick (times v) i 0) (times v) (pick m i 0)
      rw [pick_eq hi']
      exact hm.row i hi'
    · change Small (pick (times v) i 0)
      rw [pick_eq hi']
      exact hm.small _ (List.getElem_mem hi')
    · change (128 + H.lag s p a b).toNat ≤ 256
      omega

end WideHorizon
end LangtonsAnt.RankPorts
