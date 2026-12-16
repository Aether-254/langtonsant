import BasinStraitWalk

/-!
# Four sufficient finite obligations for classifying cap ten

The general adjacent-absence table covers both a fully empty
western row and the remote pair. The narrower, remote-specific
table and its static contacts remain available independently.
No closed table instance is asserted in this file.
-/
namespace LangtonsAnt.Basin.Strait
open Grid
open Cone (base)
open Reed Gulf Inlet
open Cape.Channel (level)

variable {s : State} {q : Bool} {X y x a : Int} {mode : Shape} {N : Nat}

theorem Closed.reject (h : Closed q mode) (e : Frame s q X y mode)
    (he : X+12≤(run s N).pos.1) : False := by
  obtain ⟨watch,root,h₀,hv⟩ := h
  apply blockade e (by omega : X≤(run s N).pos.1) (Keep s X (base 9 q y) root)
    (Keep.stable _ _ _ _) (Keep.init e h₀)
  rintro i b hi hx _ ⟨m,v,hm,hb,hu⟩
  obtain ⟨j,k,hw⟩ := launch hv hm
  have hp : Seen s (X+(-1)) (base 9 q y+level s (base 9 q y) i) := by
    refine ⟨i-1,?_⟩
    rw [hx.came]
    apply Prod.ext <;> dsimp [level] <;> omega
  exact walk.sound e he hw ⟨hx,Nat.le_refl _,by intro;omega⟩
    (Oct.arriving _ hi hx.here hx.dir) hb
    (hu.warm (p:=(-1,level s (base 9 q y) i)) watch hp)

theorem PairChecked.rebound (c : PairChecked q) : Rebound 10 12 q := by
  intro s X y N h e b he
  by_cases hp : At s q (X-1) (y+3)
  · exact c.2.reject ⟨h,e,b,hp⟩ he
  exact c.1.reject ⟨h,e,b,hp⟩ he

theorem vacant_empty (c : Closed q .vacant) (h : Cap s 10) (b : Sharp s 10 q x a X y)
    (n : Contact s q X y []) (he : X+12≤(run s N).pos.1) : False := by
  have hp : ¬At s q (X-1) (y+3) := fun hh => List.not_mem_nil ((n _ (by omega)).mp hh)
  exact c.reject ⟨h,b.edge,b.bounce,hp⟩ he

theorem vacant_remote (c : Closed q .vacant) (h : Cap s 10) (b : Sharp s 10 q x a X y)
    (r : Remote s 10 q x a X y) (he : X+12≤(run s N).pos.1) : False := by
  have hp : ¬At s q (X-1) (y+3) := fun hh => by have := r.west _ hh;omega
  exact c.reject ⟨h,b.edge,b.bounce,hp⟩ he

theorem remote_only (c : Closed q .remote) (h : Cap s 10) (b : Sharp s 10 q x a X y)
    (r : Remote s 10 q x a X y) (he : X+12≤(run s N).pos.1) : False :=
  c.reject ⟨h,b.edge,b.bounce,x,a,b,r⟩ he

theorem single_only (c : Closed q .single) (h : Cap s 10) (b : Sharp s 10 q x a X y)
    (n : Contact s q X y [X-1]) (he : X+12≤(run s N).pos.1) : False :=
  c.reject ⟨h,b.edge,b.bounce,(n _ (by omega)).mpr (by simp)⟩ he

theorem PairChecked.dam (c : PairChecked q) : Dam 10 12 q :=
  fun h b _ _ _ he => c.rebound h b.edge b.bounce he

theorem PairChecked.block (c : PairChecked q) : Block 10 12 q :=
  fun h b _ _ _ he => c.rebound h b.edge b.bounce he

theorem classify (below : PairChecked false) (above : PairChecked true) : Classifies 10 :=
  Reed.classify (by decide) (by decide) below.rebound above.rebound

theorem ten (below : PairChecked false) (above : PairChecked true)
    (hf : FiniteSupport s.board) :
    (∃ T, ∀ i j, T≤i → T≤j → ¬Cape.Apart 11 (run s i).pos (run s j).pos) ↔
      EventuallyStandard s :=
  (Reed.tail_iff (w:=10)).symm.trans (classify below above hf)

end LangtonsAnt.Basin.Strait
