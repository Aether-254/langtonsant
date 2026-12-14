import FoldOutput

/-!
# One-column transducer

A mark stores a physical first height and the list of remaining
heights relative to the first. The new list and the change of origin
are computed from P and the old list; the old physical height only
translates the result. The default on empty output is never used
on the physical domain proved below.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

abbrev Mark := Int × List Int

def rise (P : Nat) (ys : List Int) : Int := (output P ys).headD 0

def advance (P : Nat) (ys : List Int) : List Int :=
  (output P ys).tail.map (fun y => y-rise P ys)

def column (P : Nat) (c : Mark) : Mark := (c.1+rise P c.2,advance P c.2)

def heights (c : Mark) := (0::c.2).map (·+c.1)

def Emits (s : State) (X : Int) (c : Mark) : Prop :=
  ∃ N, ∀ n, N≤n → (eastEntries X s n).map (row s)=heights c

variable {s : State} {X Y : Int} {T P n e : Nat} {v : Point} {c c' : Mark}

theorem heights_injective (h : heights c=heights c') : c=c' := by
  simp only [heights,List.map_cons,Int.zero_add] at h
  obtain ⟨hx,hy⟩ := List.cons.inj h
  rw [←hx] at hy
  exact Prod.ext hx ((List.map_inj_right (f:=fun y : Int => y+c.1) (fun _ _ hu => by omega)).mp hy)

theorem Emits.unique (h : Emits s X c) (h' : Emits s X c') : c=c' := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := h'
  apply heights_injective
  exact (hN (N+M) (by omega)).symm.trans (hM (N+M) (by omega))

theorem column_heights (ho : output P c.2≠[]) :
    heights (column P c)=(output P c.2).map (·+c.1) := by
  simp only [heights,column,rise,advance]
  cases h : output P c.2 with
  | nil => exact (ho h).elim
  | cons y ys =>
    simp only [List.tail_cons,List.headD_cons,List.map_cons,List.map_map,
      Function.comp_def,Int.zero_add]
    rw [List.cons.injEq]
    refine ⟨by omega,List.map_congr_left ?_⟩
    intro j _
    omega

theorem Panel.closed_entries (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hy : Y≤X+v.1) (hn : e+1+P≤n) : eastEntries Y s n=eastEntries Y s (e+1+P) := by
  have he : T≤e := Nat.le_of_not_lt (fun ht =>
    Int.not_le_of_gt (h.far (e+1) (by omega)) hl.1.2)
  have hh := last_crossing_shift h.shift he hl
  exact entries_flat hn (fun j hj _ hc => hc.1 (Int.le_trans hy (hh.2 j (by omega))))

theorem Panel.unpack (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hc : Emits s X c) :
    ∃ a l, eastEntries X s (e+1+P)=a::l ∧ row s a=c.1 ∧
      l.map (fun j => row s j-row s a)=c.2 := by
  obtain ⟨N,hN⟩ := hc
  have hv := h.advance
  have hh := hN (e+1+P+N) (by omega)
  rw [h.closed_entries hl (by omega) (by omega),heights,List.map_cons,Int.zero_add] at hh
  cases he : eastEntries X s (e+1+P) with
  | nil => rw [he,List.map_nil] at hh;contradiction
  | cons a l =>
    rw [he,List.map_cons] at hh
    obtain ⟨ha,hl⟩ := List.cons.inj hh
    refine ⟨a,l,rfl,ha,?_⟩
    have hu := congrArg (List.map (fun y => y-c.1)) hl
    simp only [List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id'] at hu
    rwa [ha]

theorem Panel.emits_test (h : Panel s T P v X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) (hc : Emits s X c) :
    test v P c.2=true := by
  obtain ⟨e,hl⟩ := h.last
  obtain ⟨a,l,he,_,hL⟩ := h.unpack hl hc
  obtain ⟨b,r,hb,ht⟩ := h.replay hl (fun p hp => hw p hp.1)
  obtain ⟨rfl,rfl⟩ := List.cons.inj (he.symm.trans hb)
  rwa [hL] at ht

theorem Panel.successor (h : Panel s T P v X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) (hc : Emits s X c) :
    output P c.2≠[] ∧ Emits s (X+1) (column P c) := by
  obtain ⟨e,hl⟩ := h.last
  obtain ⟨a,l,he,ha,hL⟩ := h.unpack hl hc
  have hh := h.output_eq hl hw he
  rw [hL,ha] at hh
  have hv := h.advance
  have ho : output P c.2≠[] := by
    intro hn
    have hx : s.pos.1<X := h.far 0 (Nat.zero_le _)
    have hu := congrArg List.length hh
    rw [hn,List.length_map,List.length_map,List.length_nil] at hu
    have hz := peak_of_no_entries (X:=X+1) (s:=s) (by omega) hu (Nat.le_refl _)
    have := (h.terminal_pose hl).1
    omega
  refine ⟨ho,e+1+P,?_⟩
  intro n hn
  rw [h.closed_entries hl (by omega) hn,hh,column_heights ho]

#print axioms heights_injective
#print axioms Emits.unique
#print axioms Panel.emits_test
#print axioms Panel.successor

end LangtonsAnt.FreshPieces.Fold
