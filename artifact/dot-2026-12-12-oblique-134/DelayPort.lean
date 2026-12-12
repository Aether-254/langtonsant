import DelayClock
import DelayFrontier

/-!
# Oriented incidence lists on the oblique cylinder

The active horizontal edge always touches the next layer. The
vertical edge instead skips two layers and carries a signed
whole-period delay. Both edge families use increasing-rank order.
-/
namespace LangtonsAnt.RankPorts.Delay

def up (q : Bool) : Direction → Bool
  | .east => true
  | .west => false
  | .north => q
  | .south => !q

def toward (q s h : Bool) : Direction :=
  if h then (if s then .west else .east)
  else if q == s then .south else .north

def dist (s h : Bool) : Int := if h then sign s else 3 * sign s

def lag (P : Nat) (s h : Bool) := if h then shortLag s true else longLag P s false

def near (s : Bool) (t : Int) (h : Bool) := t - dist s h

theorem near_parity (s : Bool) (t : Int) (h : Bool) :
    parity (near s t h) = !(parity t) := by
  by_cases he : t % 2 = 0
  · cases s <;> cases h <;> simp [parity,near,dist,sign,he] <;> omega
  · cases s <;> cases h <;> simp [parity,near,dist,sign,he] <;> omega

theorem near_cancel (s : Bool) (t : Int) (h : Bool) :
    near (!s) (near s t h) h = t := by
  cases s <;> cases h <;> simp [near,dist,sign] <;> omega

theorem link (q s h : Bool) (t : Int) :
    (near s t h, (0 : Int)) = addPoint (move (t,0) (toward q s h))
      (scalePoint (vector q) (alt q (move (t,0) (toward q s h)))) := by
  cases q <;> cases s <;> cases h <;>
    simp [near,dist,sign,toward,move,alt,vector,addPoint,scalePoint] <;> omega

theorem lag_eq (P : Nat) (q s h : Bool) (t : Int) :
    lag P s h = 1 + (P : Int)*alt q (move (t,0) (toward q s h)) + 4*dist s h := by
  cases q <;> cases s <;> cases h <;>
    simp [lag,shortLag,longLag,dist,sign,toward,move,alt] <;> omega

namespace Word
variable (w : Word)

def event (s : Bool) (i : Nat) : Event Int :=
  ⟨w.clock i, up w.q (inDir w.read i) != s, up w.q (outDir w.read i) == s⟩

def row (s : Bool) (t : Int) := (w.ids t).map (w.event s)

private theorem turn_law (q s : Bool) (d : Direction) (b : Bool) :
    (up q (turn b d) == s) =
      ((up q d != s) ^^ (((!d.horizontal) == q) ^^ b)) := by
  cases q <;> cases s <;> cases d <;> cases b <;> rfl

theorem legal (s : Bool) (t : Int) :
    Alternating (parity t == w.q) (w.row s t) ∧ Gapped (w.row s t) ∧
      ∀ e ∈ w.row s t, Small e.time := by
  refine ⟨?_,?_,?_⟩
  · rw [alternating_iff]
    intro k hk
    have hk' : k < (w.ids t).length := by simpa [row] using hk
    have hi : (w.ids t)[k] ∈ w.ids t := List.getElem_mem hk'
    obtain ⟨hi',he⟩ := w.ids_iff.mp hi
    have ha := w.axis (w.ids t)[k]
    rw [he] at ha
    have hc := Drift.consistentWord_stableRank_color w.ok hi'
    have hr : Drift.stableRank w.P w.read (w.ids t)[k] = k := by
      simp only [ids, ranked, List.getElem_map, List.getElem_range]
      exact (atRank_ok w.hd (nz _) (by simpa [row, ids, ranked] using hk)).2
    rw [hr] at hc
    simp only [row, List.getElem_map, event, outDir]
    have hl := turn_law w.q s (inDir w.read (w.ids t)[k]) (w.read (w.ids t)[k])
    rw [ha, Bool.not_not, hc] at hl
    rw [hc]
    exact hl
  · rw [Gapped, row, List.pairwise_map]
    exact (ranked_lt w.hd (nz _) (t,0)).imp_of_mem fun {a b} ha hb h => w.gap ha hb h
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact w.clock_small (w.ids_iff.mp hi).1

theorem opposite (s a : Bool) (t : Int) :
    port false a (w.row s t) = port true a (w.row (!s) t) := by
  simp only [port,row,List.filter_map,List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply,event]
  cases a <;> cases s <;> cases up w.q (inDir w.read i) <;>
    cases up w.q (outDir w.read i) <;> rfl

theorem pin_in (s : Bool) (t : Int) :
    port true true (w.row s t) =
    (arrive (vector w.q) w.P w.read (t,0) (toward w.q s (!(parity t)))).map w.clock := by
  simp only [port,row,List.filter_map,List.map_map,arrive]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  have hh := w.axis i
  rw [(w.ids_iff.mp hi).2] at hh
  rw [← hh]
  change ((up w.q (inDir w.read i) != s) == true) =
    decide (inDir w.read i = toward w.q s (inDir w.read i).horizontal)
  cases w.q <;> cases s <;> cases inDir w.read i <;> rfl

theorem pin_out (s : Bool) (t : Int) :
    port false false (w.row s t) =
    (depart (vector w.q) w.P w.read (t,0) (toward w.q s (parity t))).map w.clock := by
  simp only [port,row,List.filter_map,List.map_map,depart]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  have hh := w.axis_out i
  rw [(w.ids_iff.mp hi).2] at hh
  rw [← hh]
  change ((up w.q (outDir w.read i) == s) == false) =
    decide (outDir w.read i = toward w.q s (outDir w.read i).horizontal)
  cases w.q <;> cases s <;> cases outDir w.read i <;> rfl

theorem clock_link (s h : Bool) (t : Int) :
    (arrive (vector w.q) w.P w.read (near s t h,0) (toward w.q s h)).map w.clock =
      ((depart (vector w.q) w.P w.read (t,0) (toward w.q s h)).map w.clock).map
        (· + lag w.P s h) := by
  have ha : Drift.SameClass (vector w.q) (move (t,0) (toward w.q s h)) (near s t h,0) :=
    ⟨_,link w.q s h t⟩
  rw [← matched w.ok.1 w.hd (nz _) ha, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hh : i ∈ Drift.departures (vector w.q) w.P w.read (t,0) (toward w.q s h) :=
    ((ranked_perm w.hd (nz _) _).filter _).mem_iff.mp hi
  obtain ⟨hi,hc,ho⟩ := Drift.mem_departures.mp hh
  have hs := (Drift.successor_target_sameClass w.hd hh).symm.trans ha
  have ht := Drift.successor_stableTime_of_class w.hd (nz _) hi hc ho
  have he := Drift.lift_diff_of_eq_add_scale (nz _) (link w.q s h t)
  rw [Drift.lift_move (nz _)] at he
  have hl : Drift.lift (vector w.q) (near s t h,0) = Drift.lift (vector w.q) (t,0) +
      Drift.liftStep (vector w.q) (t,0) (toward w.q s h) +
      alt w.q (move (t,0) (toward w.q s h)) := by omega
  simp only [Function.comp_apply]
  rw [w.clock_eq ((same_row _ _ _).mp hs), w.clock_eq ((same_row _ _ _).mp hc),
    ht, hl, Int.mul_add, Int.mul_add, lag_eq w.P w.q s h t, near]
  omega

theorem forward (s h : Bool) (t : Int) (hp : parity t = h) :
    port true true (w.row s (near s t h)) =
      (port false false (w.row s t)).map (· + lag w.P s h) := by
  rw [pin_in,pin_out,near_parity,hp,Bool.not_not]
  exact w.clock_link s h t

theorem backward (s h : Bool) (t : Int) (hp : parity t = !h) :
    port true false (w.row s (near s t h)) =
      (port false true (w.row s t)).map (· + -lag w.P (!s) h) := by
  have hf := w.forward (!s) h (near s t h) (by rw [near_parity,hp,Bool.not_not])
  rw [near_cancel,opposite,Bool.not_not] at hf
  rw [opposite,hf,List.map_map]
  have eq (d : Int) : ((fun x => x + -d) ∘ (fun x => x + d)) = id := by
    funext x; simp only [Function.comp_apply,id_eq]; omega
  rw [eq,List.map_id]

def socket (s : Bool) (t : Int) (k : Bool) := port true (parity t != k) (w.row s t)

def queue (s : Bool) (t : Int) : Buffer Int :=
  ⟨w.socket s t true, w.socket s t false, w.socket s (t - sign s) false,
   w.socket s (t - 2 * sign s) false⟩

theorem queue_in (s : Bool) (t : Int) :
    (w.queue s t).incoming (parity t) = port true true (w.row s t) := by
  simp only [Buffer.incoming,queue,socket]
  cases parity t <;> rfl

theorem queue_out (s : Bool) (t : Int) :
    (w.queue s t).outgoing (parity t) = port true false (w.row s t) := by
  simp only [Buffer.outgoing,queue,socket]
  cases parity t <;> rfl

theorem socket_step (s k : Bool) (t : Int) :
    w.socket s (near s t k) k =
      (port false (parity t != k) (w.row s t)).map
        (· + if k then shortLag s (parity t) else longLag w.P s (parity t)) := by
  rw [socket,near_parity]
  cases hp : parity t <;> cases k
  · exact w.forward s false t hp
  · have hl : -lag w.P (!s) true = shortLag s false := by
      cases s <;> simp [lag,shortLag]
    have hf := w.backward s true t hp
    rw [hl] at hf
    exact hf
  · have hl : -lag w.P (!s) false = longLag w.P s true := by
      cases s <;> simp [lag,longLag] <;> omega
    have hf := w.backward s false t hp
    rw [hl] at hf
    exact hf
  · exact w.forward s true t hp

theorem socket_empty (s k : Bool) (t : Int) (he : w.row s (near (!s) t k) = []) :
    w.socket s t k = [] := by
  have hf := w.socket_step s k (near (!s) t k)
  have hn := near_cancel (!s) t k
  rw [Bool.not_not] at hn
  rw [hn,he] at hf
  exact hf

theorem queue_step (s : Bool) (t : Int) :
    w.queue s (t - sign s) = transfer w.P s (parity t) (w.row s t) (w.queue s t) := by
  have h₁ : t - sign s - sign s = t - 2*sign s := by omega
  have h₂ : t - sign s - 2*sign s = near s t false := by simp [near,dist]; omega
  simp only [queue,transfer,h₁,h₂]
  rw [show w.socket s (t-sign s) true = _ from w.socket_step s true t,
    w.socket_step s false t]
  cases parity t <;> rfl

end Word
end LangtonsAnt.RankPorts.Delay
