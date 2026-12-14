import Crest138Transport
import TriadProject

/-! Packed projection for the widened local lag, with the same matrix and port encoding. -/
namespace LangtonsAnt.RankPorts.Triad
open Packed

def project138 (s p : Bool) (r : Proposal) (m : Table) : Frontier :=
  fun a b => port false (!a) (stamp r m (previous s p a b) (lag138 s p a b))

namespace Placed

variable {ts : List Int} {r : Proposal} {v : Row Int} {m : Table}

theorem project138_ok (h : Placed ts r v) (hm : Model (times v) m) (s p : Bool) :
    Models (project138 s p r m) (send138 s p (ports false v)) := by
  refine ⟨times v, ?_⟩
  intro a b
  obtain ⟨h₀, h₁⟩ := lag138_bound s p a b
  let c := previous s p a b
  constructor
  · unfold project138 send138 ports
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
    · change (128 + lag138 s p a b).toNat ≤ 256
      omega

end Placed

end LangtonsAnt.RankPorts.Triad
