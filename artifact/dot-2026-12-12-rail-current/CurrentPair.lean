import CurrentMoment
import ShoreCount

/-!
# The current on layers with a single transit in each direction

The two labels need not occur in any prescribed order in the chosen
period. All bounces cancel, leaving just the difference of the
weights at the upward and downward transits.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

structure Pair (P : Nat) (r : Nat → Bool) (t : Int) (u d : Nat) : Prop where
  above : u ∈ layerPhases P r t
  below : d ∈ layerPhases P r t
  enters_up : alpha r u=false
  exits_up : beta r u=true
  enters_down : alpha r d=true
  exits_down : beta r d=false
  rest : ∀ a ∈ layerPhases P r t, a≠u → a≠d → alpha r a = beta r a

theorem pair_net (q : Pair P r t i j) (w : Nat → Int) :
    net P r t w = w i - w j := by
  have ne : j≠i := by
    intro e
    have := q.exits_down
    rw [e,q.exits_up] at this
    contradiction
  let xs := ((layerPhases P r t).erase i).erase j
  have hp : (layerPhases P r t).Perm (i::j::xs) := (List.perm_cons_erase q.above).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr q.below)).cons i)
  have hn := hp.nodup_iff.mp (show (layerPhases P r t).Nodup from List.nodup_range.filter _)
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have he : xs.filter (fun a => alpha r a == true) = xs.filter (fun a => beta r a == true) := by
    apply List.filter_congr
    intro a ha
    have hm := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    rw [q.rest _ hm (fun e => hn.1.2 (e ▸ ha)) (fun e => hn.2.1 (e ▸ ha))]
  simp at he
  unfold net port
  rw [weight_perm (hp.filter _),weight_perm (hp.filter (fun a => alpha r a == true))]
  simp [weight,q.enters_up,q.enters_down,q.exits_up,q.exits_down,he]
  omega

theorem roster_pair (q : Roster P r t) : Pair P r t q.up q.down := by
  refine ⟨q.up_mem,q.down_mem,q.up_alpha,q.up_beta,q.down_alpha,q.down_beta,?_⟩
  intro a ha hi hj
  have hc : r a=false := by
    cases he : r a with
    | false => rfl
    | true => exact ((q.dark _ ha he).elim hi hj).elim
  have hh := (inDir_horizontal_iff r a).mpr ((mem_layerPhases.mp ha).2.symm ▸ q.odd)
  cases he : inDir r a <;>
    simp [alpha,beta,he,outDir,hc,turn,Direction.right,Direction.horizontal] at hh ⊢

def difference (r : Nat → Bool) (i j : Nat) := x r i - x r j

theorem lane_law (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (L : Roster P r t) (H : Roster P r (t+2)) :
    (wordDrift P r).1 ∣ difference r H.up H.down - difference r L.up L.down +
      ((L.extra true).length:Int) + L.matched true -
      ((H.extra false).length:Int) - H.matched false := by
  have hp := x_seam h hz L.odd
  have hf : up P r (t+1) = RankPorts.Pressure.count P r (t+2) false :=
    by rw [show t+2=t+1+1 by omega];exact (cut_count h hz (t+1) true).symm
  have hl : up P r t = RankPorts.Pressure.count P r t true := rfl
  rw [pair_net (roster_pair L),pair_net (roster_pair H),hf,hl,L.charge,H.charge] at hp
  unfold difference
  obtain ⟨z,hz⟩ := hp
  exact ⟨z,by omega⟩

theorem score_law (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (L : Roster P r t) (H : Roster P r (t+2)) :
    score P r H.up - score P r H.down =
      score P r L.up - score P r L.down +
      ((1 + L.matched true + (L.extra true).length : Nat) : Int) *
        (2*(wordDrift P r).1 + (P:Int)) +
      ((1 + H.matched false + (H.extra false).length : Nat) : Int) *
        (2*(wordDrift P r).1 - (P:Int)) := by
  have hp := clock_seam h hz L.odd
  have hf : up P r (t+1) = RankPorts.Pressure.count P r (t+2) false :=
    by rw [show t+2=t+1+1 by omega];exact (cut_count h hz (t+1) true).symm
  have hl : up P r t = RankPorts.Pressure.count P r t true := rfl
  rw [pair_net (roster_pair L),pair_net (roster_pair H),hf,hl,L.charge,H.charge] at hp
  exact hp

end LangtonsAnt.OddTransit.Current
