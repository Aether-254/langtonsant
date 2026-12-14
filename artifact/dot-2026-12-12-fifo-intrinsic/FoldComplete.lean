import FoldReady

/-!
# A complete signature on an arbitrary trajectory

The origin of a signature is the first arrival height. Its timestamp
is the *last* arrival time, one more than the last crossing index.
Only the initial half-plane and the eventual side of this cut are
specified. In particular the trajectory need not be periodic.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

structure Complete (s : State) (X Y : Int) (l : List Int) (t : Nat) : Prop where
  before : s.pos.1<X
  white : ∀ p : Point, X≤p.1 → s.board p=false
  positive : 0<t
  last : LastEastCrossing s X (t-1)
  emits : Emits s X (Y,l)

variable {s : State} {X Y Z W : Int} {l r : List Int} {t u n a : Nat}

theorem Complete.after (h : Complete s X Y l t) (hn : t≤n) : X≤(run s n).pos.1 :=
  h.last.2 n (by have := h.positive;omega)

theorem Complete.arrived (h : Complete s X Y l t) :
    (run s t).pos.1=X ∧ (run s t).dir=.east := by
  obtain ⟨hp,hd⟩ := crossing_pose h.last.1
  rw [Nat.sub_add_cancel h.positive] at hp hd
  have hx : (run s t).pos.1=X := congrArg Prod.fst hp
  exact ⟨hx,hd⟩

theorem Complete.order (h : Complete s X Y l t) (g : Complete s Z W r u)
    (hx : X<Z) : t<u := by
  by_cases he : u≤t
  · have := g.after he
    have := h.arrived.1
    omega
  omega

theorem Complete.unique (h : Complete s X Y l t) (g : Complete s X W r u) :
    Y=W ∧ l=r ∧ t=u := by
  have hu := h.emits.unique g.emits
  rw [Prod.mk.injEq] at hu
  have ht := h.positive
  have ht' := g.positive
  refine ⟨hu.1,hu.2,?_⟩
  by_cases he : t<u
  · exact (g.last.1.1 (h.after (by omega))).elim
  by_cases he : u<t
  · exact (h.last.1.1 (g.after (by omega))).elim
  omega

theorem Complete.heights_at (h : Complete s X Y l t) (hn : t≤n) :
    (eastEntries X s n).map (row s)=heights (Y,l) := by
  obtain ⟨N,hN⟩ := h.emits
  have hx := hN (N+n) (by omega)
  have he : eastEntries X s (N+n)=eastEntries X s n :=
    entries_flat (by omega) (fun j hj _ hc => hc.1 (h.after (by omega)))
  rwa [he] at hx

theorem Complete.unpack (h : Complete s X Y l t) :
    ∃ a is, eastEntries X s t=a::is ∧ row s a=Y ∧ is.map (fun j => row s j-Y)=l := by
  have hh := h.heights_at (Nat.le_refl _)
  simp only [heights,List.map_cons,Int.zero_add] at hh
  cases he : eastEntries X s t with
  | nil => rw [he,List.map_nil] at hh;contradiction
  | cons a is =>
    rw [he,List.map_cons] at hh
    obtain ⟨ha,hi⟩ := List.cons.inj hh
    refine ⟨a,is,rfl,ha,?_⟩
    have hu := congrArg (List.map (fun y => y-Y)) hi
    simp only [List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id'] at hu
    exact hu

theorem complete_exists (hs : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (he : ∃ n, ∀ j, n≤j → X≤(run s j).pos.1) :
    ∃ Y l t, Complete s X Y l t := by
  obtain ⟨n,hn⟩ := he
  obtain ⟨t,_,ht,hmin⟩ := least_witness (fun k => ∀ j, k≤j → X≤(run s j).pos.1) n hn
  have hp : 0<t := by
    by_cases hz : t=0
    · exact (Int.not_le_of_gt hs (ht 0 (by omega))).elim
    omega
  have hl : LastEastCrossing s X (t-1) := by
    refine ⟨⟨?_,ht _ (by omega)⟩,fun j hj => ht j (by omega)⟩
    intro h₀
    apply hmin (t-1) (by omega)
    intro j hj
    by_cases he : j=t-1
    · rw [he];exact h₀
    exact ht _ (by omega)
  have hm : t-1∈eastEntries X s t := mem_eastEntries.mpr ⟨by omega,hl.1⟩
  cases hh : eastEntries X s t with
  | nil => rw [hh] at hm;contradiction
  | cons a is =>
    refine ⟨row s a,is.map (fun j => row s j-row s a),t,hs,hw,hp,hl,t,?_⟩
    intro m hm'
    rw [entries_flat hm' (fun j hj _ hc => hc.1 (ht j hj)),hh]
    simp only [heights,List.map_cons,Int.zero_add,List.map_map,Function.comp_def,
      Int.sub_add_cancel]

theorem Complete.between (h : Complete s X Y l t) (g : Complete s Z W r u)
    {A : Int} (hlo : X≤A) (hhi : A≤Z) : ∃ B m i, Complete s A B m i := by
  exact complete_exists (by have := h.before;omega) (fun p hp => h.white p (by omega))
    ⟨u,fun _ hj => Int.le_trans hhi (g.after hj)⟩

#print axioms Complete.unique
#print axioms Complete.unpack
#print axioms complete_exists
#print axioms Complete.between

end LangtonsAnt.FreshPieces.Fold
