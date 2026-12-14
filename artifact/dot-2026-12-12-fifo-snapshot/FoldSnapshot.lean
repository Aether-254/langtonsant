import FoldCatalogue

/-!
# A snapshot at any east arrival

No promise is made that this arrival is permanent. The data refer
only to the initial half-plane and the trajectory through t. Once
the finite reset list has been prepared successfully, both its
board and its ledgers agree with the physical history, up to the
current arrival and without any assumption about later times.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

structure Snapshot (s : State) (X Y : Int) (l : List Int) (t : Nat) : Prop where
  before : s.pos.1<X
  white : ∀ p : Point, X≤p.1 → s.board p=false
  positive : 0<t
  enter : Crossing X s (t-1)
  list : (eastEntries X s t).map (row s)=heights (Y,l)

variable {s u : State} {X Y Z : Int} {F t : Nat} {l : List Int}

theorem Complete.snapshot (h : Complete s X Y l t) : Snapshot s X Y l t :=
  ⟨h.before,h.white,h.positive,h.last.1,h.heights_at (Nat.le_refl _)⟩

theorem Snapshot.arrived (h : Snapshot s X Y l t) :
    (run s t).pos.1=X ∧ (run s t).dir=.east := by
  obtain ⟨he,hd⟩ := crossing_pose h.enter
  rw [Nat.sub_add_cancel h.positive] at he hd
  exact ⟨congrArg Prod.fst he,hd⟩

private theorem shift (s : State) (X Z : Int) (t : Nat) :
    visits (translate (1-X,0) s) (Z+1) t=visits s (Z+X) t := by
  have hh : ∀ j, j<t →
      (run (translate (1-X,0) s) j).pos=addPoint (run s j).pos (1-X,0) ∧
      (run (translate (1-X,0) s) j).dir=(run s j).dir := by
    intro j _
    rw [translate_run]
    refine ⟨?_,rfl⟩
    apply Prod.ext <;> simp only [translate,addPoint] <;> omega
  have he := visits_shift _ _ _ (Z+X) hh
  simp only [Int.add_zero,List.map_id'] at he
  rwa [show Z+X+(1-X)=Z+1 by omega] at he

private theorem unshift (h : Mirrors 0 (1,Y) u (translate (1-X,0) s)) :
    Mirrors 0 (X,Y) u s := by
  refine ⟨?_,h.2.1,?_⟩
  · have hh := h.1
    rw [Prod.ext_iff] at hh
    apply Prod.ext <;> simp only [translate,addPoint] at hh ⊢ <;> omega
  · intro p hp
    have he : subPoint (addPoint p (1,Y)) (1-X,0)=addPoint p (X,Y) := by
      apply Prod.ext <;> simp only [subPoint,addPoint] <;> omega
    have hb := h.2.2 p hp
    simp only [translate,he] at hb
    exact hb

theorem Snapshot.restore (h : Snapshot s X Y l t) (hr : Settled F l) (hZ : 0≤Z) :
    Mirrors 0 (X,Y) (seed F l) (run s t) ∧
    visits s (Z+X) t=(prior F l Z).map (·+Y) := by
  let w : Point := (1-X,0)
  let a := translate w s
  have hs : a.pos.1<1 := by
    change 1-X+s.pos.1<1
    have := h.before
    omega
  have ht : Entry (run a t) := by
    obtain ⟨hx,hd⟩ := h.arrived
    dsimp only [a,w]
    rw [translate_run]
    simp only [Entry,translate,addPoint,hx,hd]
    exact ⟨by omega,trivial⟩
  have hh := shift s X 0 (t+1)
  rw [Int.zero_add,Int.zero_add,visits,stamp,ite_eq_left ⟨ht.2,ht.1⟩,
    visits_entries,stamp_off h.before,List.nil_append,h.list] at hh
  have hf := Film.record (s:=a) (n:=t) (.stop _) hZ
  rw [List.append_nil,List.append_nil] at hf
  obtain ⟨u,r,hu,hb,hg,he⟩ := hf.head hs ht
  have hy : u.pos.2=0+Y := by
    have hc := he.symm.trans hh
    rw [heights,List.map_cons] at hc
    exact (List.cons.inj hc).1
  have hm : Mirrors 0 (1,Y) (launch (fun _ => false) 0) u := by
    refine ⟨Prod.ext (by simpa only [launch,addPoint,Int.zero_add] using hu.1) hy,hu.2,?_⟩
    intro p hp
    rw [hb _ (by simp only [addPoint];omega)]
    apply h.white
    simp only [subPoint,addPoint,w]
    omega
  obtain ⟨ht',hv⟩ := hg.restore hu ht hm hh hr
  change Mirrors 0 (1,Y) (seed F l) (run (translate (1-X,0) s) t) at ht'
  rw [translate_run] at ht'
  exact ⟨unshift ht',(shift s X Z t).symm.trans hv⟩

#print axioms Complete.snapshot
#print axioms Snapshot.arrived
#print axioms Snapshot.restore

end LangtonsAnt.FreshPieces.Fold
