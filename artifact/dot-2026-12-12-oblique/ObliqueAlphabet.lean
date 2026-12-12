import ObliqueEdges

/-! A cut-local origin replaces the unjustified assumption of a common
affine height alphabet. A horizontal shift of the entire picture is
accompanied by the difference of the two local vertical origins. -/

namespace LangtonsAnt.Oblique
open DiagonalStrip EastExcursionReplay

variable {s : State} {r W i j : Nat} {X : Int}

def row (s : State) (e : Nat) := (run s e).pos.2

theorem row_gap (h : Cone s r W) (hi : Crossing X s i) (hj : Crossing X s j)
    (hy : row s i ≤ row s j) :
    row s j - row s i + r + 1 ≤ W ∧ (row s j - row s i) % 2 = 0 := by
  obtain ⟨hi',_,hpi⟩ := crossing_source hi
  obtain ⟨hj',he,hpj⟩ := crossing_source hj
  unfold row at hy ⊢
  have hx : NE (run s i).pos (run s (j+1)).pos := by
    rw [he]
    change (run s i).pos.1 ≤ (run s j).pos.1 + 1 ∧ (run s i).pos.2 ≤ (run s j).pos.2
    omega
  have hm := h _ _ (seen_at _ i) (seen_at _ (j+1)) hx
  rw [he] at hm
  simp only [cost, move, Int.mul_add, Int.mul_one, hi', hj'] at hm
  unfold weight at hpi hpj
  omega

def alphabet (r W : Nat) := (List.range (slots r W)).map (fun k : Nat => 2*(k : Int))

theorem Cone.origin (h : Cone s r W) (X : Int) :
    ∃ Y : Int, ∀ e, Crossing X s e → row s e - Y ∈ alphabet r W := by
  by_cases ha : ∃ e, Crossing X s e
  · obtain ⟨e,he⟩ := ha
    let p := fun n : Nat => ∃ j, Crossing X s j ∧ row s e = row s j + n
    have hz : p 0 := ⟨e,he,by simp⟩
    have hb (n : Nat) (hn : p n) : n ≤ W := by
      obtain ⟨j,hj,hn⟩ := hn
      have hh := (row_gap h hj he (by omega)).1
      omega
    obtain ⟨m,⟨j,hj,hm⟩,hmax⟩ := attained_max p W hz hb
    refine ⟨row s j, ?_⟩
    intro k hk
    have hl : row s j ≤ row s k := by
      by_cases hy : row s k ≤ row s e
      · have hh := hmax (row s e - row s k).toNat ⟨k,hk,by omega⟩
        omega
      · omega
    obtain ⟨hw,hpar⟩ := row_gap h hj hk hl
    exact List.mem_map.mpr ⟨(row s k - row s j).toNat / 2,
      List.mem_range.mpr (by unfold slots; omega), by omega⟩
  · exact ⟨0,fun e he => (ha ⟨e,he⟩).elim⟩

abbrev shift (X Y : Int) (s : State) := translate (-X,-Y) s

theorem shift_east (X Y : Int) (s : State) : East 0 (shift X Y s) ↔ East X s := by
  change 0 ≤ -X + s.pos.1 ↔ X ≤ s.pos.1
  omega

theorem shift_crossing (X Y : Int) (s : State) (e : Nat) :
    Crossing 0 (shift X Y s) e ↔ Crossing X s e := by
  unfold Crossing
  rw [translate_run, translate_run, shift_east, shift_east]

theorem shift_height (Y : Int) (hi : Crossing X s i) :
    height (shift X Y s) i = row s i - Y := by
  unfold height row
  rw [translate_run]
  change -X + (run s (i+1)).pos.1 + (-Y + (run s (i+1)).pos.2) = _
  obtain ⟨hx,he,_⟩ := crossing_source hi
  rw [he]
  simp only [move]
  omega

structure LocalTrace (s : State) (X : Int) (A : List Int) (K : Nat) where
  origin : Int
  seq : List Int
  time : Nat
  replay : Replay 0 (shift X origin s).board seq (shift X origin (run s time))
  mem : seq ∈ words A K

theorem Cone.trace (h : Cone s r W) (X : Int) (h0 : s.pos.1 < X)
    (he : EscapesEast s) : Nonempty (LocalTrace s X (alphabet r W) (entryCap r W)) := by
  obtain ⟨f,hf⟩ := h.rank
  obtain ⟨Y,hY⟩ := h.origin X
  obtain ⟨T,hT⟩ := he X
  obtain ⟨es,t,hpair,hm,_,hr⟩ := trace_replay 0 T (shift X Y s)
    (fun hh => by have := (shift_east X Y s).1 hh; unfold East at this; omega)
    (fun n hn => by
      rw [translate_run, shift_east]
      exact Int.le_of_lt (hT n hn))
  have hmem (e : Nat) (hx : e ∈ es) : e < T ∧ Crossing X s e := by
    obtain ⟨h1,h2⟩ := hm e hx
    exact ⟨h1,(shift_crossing X Y s e).mp h2⟩
  have hl : es.length ≤ entryCap r W := by
    have hn : es.Nodup := List.nodup_iff_pairwise_ne.mpr (hpair.imp (fun hh => by omega))
    exact Nat.le_trans (hn.length_le_of_subset
      (fun {e} hh => mem_eastEntries.mpr (hmem e hh))) (entry_bound hf X T)
  have hs : es.map (height (shift X Y s)) ∈ words (alphabet r W) (entryCap r W) := by
    apply mem_words (by simpa using hl)
    intro a ha
    obtain ⟨e,hh,rfl⟩ := List.mem_map.mp ha
    have hc := (hmem e hh).2
    rw [shift_height Y hc]
    exact hY e hc
  exact ⟨⟨Y,_,t,by simpa only [translate_run] using hr,hs⟩⟩

end LangtonsAnt.Oblique
