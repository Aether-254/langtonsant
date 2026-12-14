import GulfRail
import VaultGeometry

/-!
# A six-crossing requirement for an unaligned three-lane face

The far odd layer is two layers away. It cannot have eight visits;
seven is deliberately retained by this argument.
-/
namespace LangtonsAnt.RankPorts.Gulf
open TwoCellDiagonal OddTransit Wall
open Ray (Roster)
open Light (neighbor)
open Triad (rail rail_eq)
open Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem outward (w : Vault.Word) (ht : t%2=1)
    (hx : face w s t=coupled ∨ face w s t=separate s) :
    6 ≤ count w.P w.read (neighbor t s) (!s) ∧ visits w.P w.read (neighbor t s) ≠ 8 := by
  have he : neighbor t s = t+sign s+sign s := by cases s <;> simp [neighbor,sign] <;> omega
  have hp : parity t=false := by simp [parity,ht]
  have hq : parity (t+sign s)=true := by cases s <;> simp [parity,sign] <;> omega
  have hr : parity (neighbor t s)=false := by cases s <;> simp [parity,neighbor] <;> omega
  have h := match_faces w (!s) (t+sign s)
  have k := match_faces w (!s) (neighbor t s)
  rw [Bool.not_not,hq,transfer_face,hp] at h
  rw [Bool.not_not,hr,he,transfer_face w s (t+sign s),hq] at k
  have hh := hard hx h (face_valid w _ _) k (face_valid w _ _)
  rw [face_total,face_total,←transfer_count w s (t+sign s),←he] at hh
  have ht : count w.P w.read (neighbor t s) (!s) + count w.P w.read (neighbor t s) s =
      visits w.P w.read (neighbor t s) := by
    simpa only [count,Bool.not_not] using Spark.total w.P w.read (neighbor t s) (beta w.read) (!s)
  rwa [ht] at hh

theorem crowded (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (q : Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) :
    6 ≤ count P r (neighbor t s) (!s) ∧ visits P r (neighbor t s) ≠ 8 := by
  obtain ⟨w,rfl,rfl,_⟩ := Vault.choose h hd false 0 (by
    have := layerWidth_ge_two_of_layer_zero h (by rw [hd];rfl)
    omega)
  let p := wordPos w.read (into q s false)
  let v : Vault.Word := {w with anchor := rail .red p}
  have hr : rail v.anchor p = .red := by
    have hi := (rail_eq .red p _).mp rfl
    change (p.1-(0:Int))%3 = (rail .red p).val at hi
    apply (rail_eq _ _ _).mpr
    change (p.1-(rail .red p).val)%3 = 0
    omega
  exact outward v q.odd (incident v q he hm ha hr)

end LangtonsAnt.RankPorts.Gulf
