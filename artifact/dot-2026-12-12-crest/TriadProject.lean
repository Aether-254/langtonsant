import TriadTable

/-! # Symbolic frontiers for cyclic triples -/
namespace LangtonsAnt.RankPorts.Triad
open Packed

def beginLane (r : Proposal) : Rail → Nat
  | .red => 0
  | .blue => (r .red).length
  | .gold => (r .red).length + (r .blue).length

def stamp (r : Proposal) (m : Table) (b : Rail) (d : Int) : List (Event Slot) :=
  ((r b).zipIdx (beginLane r b)).map fun z =>
    ⟨⟨z.2, pick m z.2 0, (128 + d).toNat⟩, z.1.enters, z.1.exits⟩

def project (s p : Bool) (r : Proposal) (m : Table) : Frontier :=
  fun a b => port false (!a) (stamp r m (previous s p a b) (lag s p a b))

def Models (f : Frontier) (v : Ports Int) : Prop :=
  ∃ ts : List Int, ∀ a b, Aligns ts (f a b) (v a b)

def empty : Frontier := fun _ _ => []

theorem empty_models : Models empty (fun _ _ => []) := by
  exact ⟨[], fun _ _ => ⟨rfl, by simp [empty]⟩⟩

namespace Placed

variable {ts : List Int} {r : Proposal} {v : Row Int} {m : Table}

private theorem local_id (h : Placed ts r v) (b : Rail) {i : Nat} (hi : i < (v b).length) :
    beginLane r b + i < (times v).length ∧
    pick (times v) (beginLane r b + i) 0 = (v b)[i].time := by
  have he : beginLane r b + i < (times v).length := by
    cases b <;> simp [beginLane, times, join, (h.lanesEq .red).size, (h.lanesEq .blue).size] <;>
      omega
  refine ⟨he, ?_⟩
  rw [pick_eq he]
  unfold times join at he ⊢
  rw [List.getElem_map]
  cases b
  · rw [List.getElem_append_left (by simp [beginLane]; omega :
        beginLane r .red + i < (v .red ++ v .blue).length)]
    simp [beginLane,List.getElem_append_left hi]
  · simp only [beginLane, (h.lanesEq .red).size]
    rw [List.getElem_append_left (by simp [hi] :
        (v .red).length + i < (v .red ++ v .blue).length)]
    rw [List.getElem_append_right (by omega : (v .red).length ≤ (v .red).length+i)]
    simp
  · simp only [beginLane, (h.lanesEq .red).size, (h.lanesEq .blue).size,
      ← List.length_append]
    rw [List.getElem_append_right (by omega :
      (v .red ++ v .blue).length ≤ (v .red ++ v .blue).length + i)]
    simp

theorem read_stamp (h : Placed ts r v) (m : Table) (b : Rail) {d : Int} (hd : -128 ≤ d) :
    (stamp r m b d).map (Event.retime (Slot.eval (times v))) =
      (v b).map (Event.retime (· + d)) := by
  apply List.ext_getElem
  · simp [stamp, (h.lanesEq b).size]
  intro i hi hj
  simp only [stamp, List.getElem_map, List.getElem_zipIdx, Event.retime, Slot.eval]
  have hi' : i < (r b).length := by simpa [stamp] using hi
  have hj' : i < (v b).length := by simpa using hj
  obtain ⟨he, hf, _⟩ := (h.lanesEq b).tags i hi' hj'
  rw [(h.local_id b hj').2, he, hf]
  congr 1
  omega

theorem project_ok (h : Placed ts r v) (hm : Model (times v) m) (s p : Bool) :
    Models (project s p r m) (send s p (ports false v)) := by
  refine ⟨times v, ?_⟩
  intro a b
  obtain ⟨h₀, h₁⟩ := lag_bound s p a b
  let c := previous s p a b
  constructor
  · unfold project send ports
    rw [← port_retime, h.read_stamp m c h₀, port_retime]
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨e, i⟩, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨ha, hb, _⟩ := List.mem_zipIdx hi
    have hi' : i < (times v).length := by
      change i < beginLane r c + (r c).length at hb
      rw [(h.lanesEq c).size] at hb
      generalize c = z at hb
      cases z <;> simp [beginLane, times, join, (h.lanesEq .red).size, (h.lanesEq .blue).size] at hb ⊢ <;> omega
    refine ⟨hi', ?_, ?_, ?_⟩
    · change Holds (pick (times v) i 0) (times v) (pick m i 0)
      rw [pick_eq hi']
      exact hm.row i hi'
    · change Small (pick (times v) i 0)
      rw [pick_eq hi']
      exact hm.small _ (List.getElem_mem hi')
    · change (128 + lag s p a b).toNat ≤ 256
      omega

end Placed

def choose (f : Frontier) (p : Bool) (cap : Nat) (b : Rail) :=
  lanes p (f true b) (f false b) cap

def three (a b c : Lane) : Proposal
  | .red => a
  | .blue => b
  | .gold => c

theorem proposals {p : Bool} {f : Frontier} {v : Row Int} {cap : Nat}
    (hf : Models f (ports true v))
    (hp : Legal p v) (hs : ∀ b, ∀ e ∈ v b, Small e.time)
    (hc : ∀ a, flow (ports false v) a ≤ cap) :
    ∃ a ∈ choose f p cap .red, ∃ b ∈ choose f p cap .blue, ∃ c ∈ choose f p cap .gold,
      ∃ ts, Placed ts (three a b c) v := by
  obtain ⟨ts, ht⟩ := hf
  have he (b : Rail) : ∃ l ∈ choose f p cap b, Matches ts l (v b) := by
    apply lanes_cover (ht true b) (ht false b) (hp b).1 (hp b).2
    · have := hc true
      unfold flow ports at this
      cases b <;> omega
    · have := hc false
      unfold flow ports at this
      cases b <;> omega
  obtain ⟨a, ha, hma⟩ := he .red
  obtain ⟨b, hb, hmb⟩ := he .blue
  obtain ⟨c, hc, hmc⟩ := he .gold
  exact ⟨a, ha, b, hb, c, hc, ts, ⟨by rintro (_|_|_); exact hma; exact hmb; exact hmc,
    fun r => (hp r).2, hs⟩⟩

end LangtonsAnt.RankPorts.Triad
