import FarPort
import RankedStrip

/-!
# The two walls and their delayed frontiers

Scan inward from either end of the quotient interval. A boundary
visit cannot point out of the interval. Its rank-zero turn therefore
fixes the parity of the boundary layer; both ends have this parity.
-/
namespace LangtonsAnt.RankPorts.Far
open Delay (vector Buffer near dist)

structure Window (w : Word) where
  top : Int
  bot : Int
  bounds : ∀ i, i < w.P → bot ≤ w.label i ∧ w.label i ≤ top
  upper : ∃ i, i < w.P ∧ w.label i = top
  lower : ∃ i, i < w.P ∧ w.label i = bot

private theorem extrema (f : Nat → Int) {n : Nat} (hn : 0 < n) :
    ∃ a b, a < n ∧ b < n ∧ ∀ i, i < n → f a ≤ f i ∧ f i ≤ f b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨0,0, by decide, by decide, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i; omega
    obtain ⟨a,b,ha,hb,hx⟩ := ih (by omega)
    let u := if f n < f a then n else a
    let v := if f b < f n then n else b
    refine ⟨u,v, by unfold u; split <;> omega, by unfold v; split <;> omega, ?_⟩
    intro i hi
    by_cases he : i = n
    · subst i
      unfold u v; split <;> split <;> omega
    have := hx i (by omega)
    unfold u v; split <;> split <;> omega

theorem Word.has_window (w : Word) : Nonempty (Window w) := by
  obtain ⟨a,b,ha,hb,hx⟩ := extrema w.label w.pos
  exact ⟨⟨w.label b,w.label a,hx,⟨b,hb,rfl⟩,⟨a,ha,rfl⟩⟩⟩

namespace Window
variable {w : Word} (v : Window w)

def span := (v.top - v.bot).toNat

def layerAt (s : Bool) (d : Nat) := if s then v.top - (d : Int) else v.bot + (d : Int)

def strip (s : Bool) (d : Nat) := w.row s (v.layerAt s d)

def front (s : Bool) (d : Nat) := w.queue s (v.layerAt s d)

def horiz (q : Bool) (d : Nat) := (q == odd d)

theorem span_cast : (v.span : Int) = v.top - v.bot := by
  obtain ⟨i,hi,he⟩ := v.upper
  have := v.bounds i hi
  unfold span; omega

theorem opposite_at (s : Bool) {d k : Nat} (he : d+k = v.span) :
    v.layerAt (!s) k = v.layerAt s d := by
  have := v.span_cast
  cases s <;> simp [layerAt] <;> omega

theorem layer_step (s : Bool) (d : Nat) :
    v.layerAt s (d+1) = v.layerAt s d - sign s := by
  cases s <;> simp [layerAt,sign] <;> omega

theorem row_nil (s : Bool) (t : Int) (he : t < v.bot ∨ v.top < t) :
    w.row s t = [] := by
  have hz : w.ids t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,ht⟩ := w.ids_iff.mp hi
    have := v.bounds i hi
    omega
  simp [Word.row,hz]

theorem wall_nonempty (s : Bool) : v.strip s 0 ≠ [] := by
  have hx : ∃ i, i < w.P ∧ w.label i = v.layerAt s 0 := by
    cases s
    · simpa [layerAt] using v.lower
    · simpa [layerAt] using v.upper
  obtain ⟨i,hi,he⟩ := hx
  have hm : w.event s i ∈ v.strip s 0 := List.mem_map_of_mem (w.ids_iff.mpr ⟨hi,he⟩)
  intro hz
  rw [hz] at hm
  contradiction

theorem front_zero (s : Bool) : v.front s 0 = Delay.empty := by
  unfold front Word.queue
  rw [w.socket_empty s true, w.socket_empty s false, w.socket_empty s false,
    w.socket_empty s false]
  · rfl
  all_goals apply v.row_nil
  all_goals cases s <;> simp [near,dist,layerAt,sign] <;> omega

theorem wall_parity (s : Bool) : parity (v.layerAt s 0) = !w.q := by
  have hi := w.queue_in s (v.layerAt s 0)
  have ho := w.queue_out s (v.layerAt s 0)
  rw [show w.queue s (v.layerAt s 0) = Delay.empty from v.front_zero s] at hi ho
  have hz (a : Bool) : (Delay.empty : Buffer Int).incoming a = [] ∧ (Delay.empty : Buffer Int).outgoing a = [] := by
    cases a <;> exact ⟨rfl,rfl⟩
  rw [(hz _).1] at hi
  rw [(hz _).2] at ho
  have ha := (w.legal s (v.layerAt s 0)).1
  have hn := v.wall_nonempty s
  unfold strip at hn
  cases hr : w.row s (v.layerAt s 0) with
  | nil => exact False.elim (hn hr)
  | cons e es =>
    rw [hr,Alternating] at ha
    rw [hr] at hi ho
    have h₁ : e.enters = false := by
      cases h : e.enters
      · rfl
      · simp [port,h] at hi
    have h₂ : e.exits = false := by
      cases h : e.exits
      · rfl
      · simp [port,h] at ho
    have he := ha.1
    rw [h₁,h₂] at he
    generalize parity (v.layerAt s 0) = p at he ⊢
    generalize w.q = q at he ⊢
    cases p <;> cases q <;> first | rfl | contradiction

theorem span_even : v.span % 2 = 0 := by
  have ha := v.wall_parity true
  have hb := v.wall_parity false
  have hc := v.span_cast
  cases hq : w.q <;> simp [hq,layerAt,parity] at ha hb <;> omega

theorem horizontal (s : Bool) (d : Nat) :
    parity (v.layerAt s d) = horiz w.q d := by
  have ha := v.wall_parity s
  by_cases hd : d%2 = 1
  · cases hq : w.q <;> cases s <;>
      simp [hq,layerAt,parity,horiz,odd,hd] at ha ⊢ <;> omega
  · cases hq : w.q <;> cases s <;>
      simp [hq,layerAt,parity,horiz,odd,hd] at ha ⊢ <;> omega

theorem legal (s : Bool) (d : Nat) :
    Alternating (odd d) (v.strip s d) ∧ Gapped (v.strip s d) ∧
      ∀ e ∈ v.strip s d, Small e.time := by
  have h := w.legal s (v.layerAt s d)
  have he : (parity (v.layerAt s d) == w.q) = odd d := by
    rw [v.horizontal]
    unfold horiz
    cases w.q <;> cases odd d <;> rfl
  rw [he] at h
  exact h

theorem front_in (s : Bool) (d : Nat) :
    (v.front s d).incoming (horiz w.q d) = port true true (v.strip s d) := by
  rw [← v.horizontal s]
  exact w.queue_in s _

theorem front_out (s : Bool) (d : Nat) :
    (v.front s d).outgoing (horiz w.q d) = port true false (v.strip s d) := by
  rw [← v.horizontal s]
  exact w.queue_out s _

theorem front_step (s : Bool) (d : Nat) :
    v.front s (d+1) = Delay.transfer w.P s (horiz w.q d) (v.strip s d) (v.front s d) := by
  rw [← v.horizontal s,front,layer_step,w.queue_step]
  rfl

theorem front_one (s : Bool) (d : Nat) : (v.front s d).one = (v.front s (d+1)).long := by
  simp only [front,Word.queue,layer_step]

theorem front_two (s : Bool) (d : Nat) : (v.front s d).two = (v.front s (d+2)).long := by
  simp only [front,Word.queue,layer_step]
  rw [show v.layerAt s d - sign s - sign s = v.layerAt s d - 2*sign s by omega]

theorem long_small (s : Bool) (d : Nat) : ∀ u ∈ (v.front s d).long, Small u := by
  intro u hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  exact (v.legal s d).2.2 _ (List.mem_filter.mp he).1

end Window
end LangtonsAnt.RankPorts.Far
