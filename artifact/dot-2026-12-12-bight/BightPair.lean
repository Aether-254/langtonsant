import BightChart

/-!
# Two initial additions

Both are strictly beyond the record line. The preservation bound
includes the entire eight-read return, not just the prefix up to t.
-/
namespace LangtonsAnt.Pigment.Bight
open Palette Ledger
open Buoy (place place_inj)
set_option maxHeartbeats 780000
variable {f : FiniteState} {r : Direction} {o p : Point} {t R : Nat}

def pair : List Point := [(1,0),(1,2)]
def patch (r : Direction) (o : Point) := pair.map (place r o)
def add (f : FiniteState) (r : Direction) (o : Point) := {f with black:=f.black++patch r o}

theorem here : place r o p∈patch r o ↔ p∈pair := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := List.mem_map.mp h
    exact place_inj e ▸ m
  exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem unique (r : Direction) (o : Point) : (patch r o).Nodup := by
  have h : pair.Nodup := by decide
  apply h.map
  exact fun _ _ d e => d (place_inj e)

theorem beyond (h : p∈patch r o) : level r o<level r p := by
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp h
  have a : 0<weight q := by
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> decide
  rw [shifted];omega

theorem outer (h : p∈patch r o) (a : 2*(R:Int)≤level r o) : R<norm p := by
  have l := beyond h
  have u := bounded r p
  omega

theorem distinct (b : 2*(radius f:Int)<level r o) (d : f.black.Nodup) :
    (add f r o).black.Nodup := by
  refine List.nodup_append.mpr ⟨d,unique ..,?_⟩
  exact fun _ y _ q e => absent b (Int.le_of_lt (beyond q)) (e.symm ▸ y)

theorem Edge.same (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    Match f (add f r o) (t+8) := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(add f r o).toState) (t:=f.toState) rfl rfl).mpr
  intro i l
  apply decide_eq_decide.mpr
  rw [add,List.mem_append]
  exact or_iff_left_of_imp fun h => (Int.not_lt_of_ge (e.ceiling b i l) (beyond h)).elim

theorem Edge.missed (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o)
    (h : p∈patch r o) :
    ∀ i<t+8, (run (add f r o).toState i).pos≠p := by
  intro i l z
  rw [((e.same b).pose (Nat.le_of_lt l)).1] at z
  have v := e.ceiling b i l
  rw [z] at v
  exact Int.not_lt_of_ge v (beyond h)

theorem Edge.returned (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    (view r o (add f r o).toState (t+8)).pos=(0,0) ∧
    (view r o (add f r o).toState (t+8)).dir=.east := by
  obtain ⟨x,d⟩ := (e.same b).pose (Nat.le_refl _)
  have a := e.loop b
  have h := And.intro a.at_origin a.east
  rw [view_run] at h
  simp only [view,normalize,rotateState,translate,x,d] at h ⊢
  exact h

theorem Edge.half (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o)
    (w : 0≤weight p) :
    (view r o (add f r o).toState (t+8)).board p=Kite.starter.toState.board p := by
  rw [view_bit]
  change _=decide (p∈(0,0)::pair)
  by_cases m : p∈pair
  · have q : place r o p∈patch r o := here.mpr m
    rw [board_unchanged_of_avoids _ _ _ (e.missed b q)]
    apply decide_eq_decide.mpr
    exact iff_of_true (List.mem_append_right _ q) (List.mem_cons_of_mem _ m)
  have z := (Fuse.route (s:=(add f r o).toState) (t:=f.toState) rfl rfl
    (e.same b).reads).2.2 (place r o p)
  have ok : (add f r o).toState.board (place r o p)=f.toState.board (place r o p) := by
    apply decide_eq_decide.mpr
    rw [add,List.mem_append,here]
    exact or_iff_left_of_imp fun a => (m a).elim
  rw [z.mpr ok,←view_bit,←view_run]
  by_cases h : p=(0,0)
  · rw [h,(e.loop b).black]
    exact (decide_eq_true (List.mem_cons_self ..)).symm
  rw [(e.loop b).frozen w h,e.fresh b w]
  simp [h,m]

#print axioms here
#print axioms unique
#print axioms beyond
#print axioms outer
#print axioms distinct
#print axioms Edge.same
#print axioms Edge.missed
#print axioms Edge.returned
#print axioms Edge.half
end LangtonsAnt.Pigment.Bight
