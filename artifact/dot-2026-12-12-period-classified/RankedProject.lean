import RankedTable

/-! # Frontiers produced by a single symbolic transfer -/

namespace LangtonsAnt.RankPorts
open Packed

def Event.retime (f : α → β) (e : Event α) : Event β :=
  ⟨f e.time, e.enters, e.exits⟩

theorem port_retime (a b : Bool) (f : α → β) (es : List (Event α)) :
    port a b (es.map (Event.retime f)) = (port a b es).map f := by
  simp only [port, List.filter_map, List.map_map]
  rfl

def beginLane (r : Proposal) (b : Bool) : Nat := if b then (r false).length else 0

def stamp (r : Proposal) (m : Table) (b : Bool) (d : Int) : List (Event Slot) :=
  ((r b).zipIdx (beginLane r b)).map fun z =>
    ⟨⟨z.2, pick m z.2 0, (128 + d).toNat⟩, z.1.enters, z.1.exits⟩

def project (s p : Bool) (r : Proposal) (m : Table) : Frontier :=
  fun a b => port false (!a) (stamp r m (previousLane p a b) (offset s p a b))

def Models (f : Frontier) (v : Ports Int) : Prop :=
  ∃ ts : List Int, ∀ a b, Aligns ts (f a b) (v a b)

def empty : Frontier := fun _ _ => []

theorem empty_models : Models empty (fun _ _ => []) := by
  exact ⟨[], fun _ _ => ⟨rfl, by simp [empty]⟩⟩

theorem offset_small (s p a b : Bool) : -128 ≤ offset s p a b ∧ offset s p a b ≤ 128 := by
  cases s <;> cases p <;> cases a <;> cases b <;> decide

namespace Placed

variable {ts : List Int} {r : Proposal} {v : Row Int} {m : Table}

private theorem local_id (h : Placed ts r v) (b : Bool) {i : Nat} (hi : i < (v b).length) :
    beginLane r b + i < (times v).length ∧
    pick (times v) (beginLane r b + i) 0 = (v b)[i].time := by
  have he : beginLane r b + i < (times v).length := by
    cases b <;> simp [beginLane, times, join, (h.lanesEq false).size] <;> omega
  refine ⟨he, ?_⟩
  rw [pick_eq he]
  unfold times join at he ⊢
  rw [List.getElem_map]
  cases b
  · simp [beginLane, List.getElem_append_left hi]
  · simp only [beginLane, ↓reduceIte, (h.lanesEq false).size]
    rw [List.getElem_append_right (by omega : (v false).length ≤ (v false).length+i)]
    simp

theorem read_stamp (h : Placed ts r v) (m : Table) (b : Bool) {d : Int} (hd : -128 ≤ d) :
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
    Models (project s p r m) (transfer s p (ports false v)) := by
  refine ⟨times v, ?_⟩
  intro a b
  obtain ⟨h₀, h₁⟩ := offset_small s p a b
  let c := previousLane p a b
  constructor
  · unfold project transfer ports
    rw [← port_retime, h.read_stamp m c h₀, port_retime]
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨e, i⟩, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨ha, hb, _⟩ := List.mem_zipIdx hi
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
    · change (128 + offset s p a b).toNat ≤ 256
      omega

end Placed

def choose (f : Frontier) (p : Bool) (cap : Nat) (b : Bool) :=
  lanes p (f true b) (f false b) cap

def two (a b : Lane) : Proposal := fun r => if r then b else a

theorem proposals {p : Bool} {f : Frontier} {v : Row Int} {cap : Nat}
    (hf : Models f (ports true v))
    (hp : Legal p v) (hs : ∀ b, ∀ e ∈ v b, Small e.time)
    (hc : ∀ a, flow (ports false v) a ≤ cap) :
    ∃ a ∈ choose f p cap false, ∃ b ∈ choose f p cap true,
      ∃ ts, Placed ts (two a b) v := by
  obtain ⟨ts, ht⟩ := hf
  have he (b : Bool) : ∃ l ∈ choose f p cap b, Matches ts l (v b) := by
    apply lanes_cover (ht true b) (ht false b) (hp b).1 (hp b).2
    · have := hc true
      unfold flow ports at this
      cases b <;> omega
    · have := hc false
      unfold flow ports at this
      cases b <;> omega
  obtain ⟨a, ha, hma⟩ := he false
  obtain ⟨b, hb, hmb⟩ := he true
  exact ⟨a, ha, b, hb, ts, ⟨by rintro (_|_); exact hma; exact hmb, fun r => (hp r).2, hs⟩⟩

theorem Placed.size_flow {ts : List Int} {r : Proposal} {v : Row Int} {f : Frontier}
    (h : Placed ts r v) (hf : Models f (ports true v)) :
    (r false).length + (r true).length = flow f true + flow (ports false v) true := by
  obtain ⟨ts', ht⟩ := hf
  have he (b : Bool) : (f true b).length = (ports true v true b).length := by
    simpa using congrArg List.length (ht true b).exacts
  rw [(h.lanesEq false).size, (h.lanesEq true).size, ← flow_sum v true]
  unfold flow
  rw [he, he]

theorem Word104.strip_small (w : Word104) (s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.strip s d b, Small e.time := by
  intro b e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact w.clock_small (TwoCellDiagonal.mem_classPhases2.mp (w.mem_ranked hi)).1

theorem Word104.far_flow (w : Word104) (s : Bool) (d : Nat) (a : Bool) :
    flow (ports false (w.strip s d)) a = w.cross s d := by
  have h := w.front_flow s d (!a)
  rw [w.front_step, flow_transfer, Bool.not_not] at h
  exact h

end LangtonsAnt.RankPorts
