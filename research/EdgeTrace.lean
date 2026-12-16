import EdgeCode

namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip EastExcursionReplay

structure Signature (s : State) (X Y : Int) (rate : Nat → Nat := costAt) where
  time : Nat
  seq : List Int
  tail : List Int
  valid : seq ++ tail ∈ catalogueFor rate
  replay : Replay 0 (shift X (Y-X) s).board seq (shift X (Y-X) (run s time))

private theorem count_map_eq (es : List Nat) (f : Nat → Int) (y : Int) :
    (es.map f).count y = (es.filter (fun i => decide (f i=y))).length := by
  induction es with
  | nil => simp
  | cons i es ih =>
    by_cases h : f i=y <;> simp [h,ih]

variable {s : State} {A B Y X : Int}

theorem Sill.trace_for {rate : Nat → Nat} (w : Sill s A B Y) (hc : Controls rate)
    (hl : A+7 ≤ X) (hr : X+7 ≤ B) (he : EscapesEast s) :
    Nonempty (Signature s X Y rate) := by
  obtain ⟨T,hT⟩ := he X
  obtain ⟨es,t,hpair,hm,_,hrep⟩ := trace_replay 0 T (shift X (Y-X) s)
    (fun h => by have := (shift_east X (Y-X) s).1 h;unfold East at this;have := w.band.west;omega)
    (fun n hn => by
      rw [translate_run,shift_east]
      exact Int.le_of_lt (hT n hn))
  let f := height (shift X (Y-X) s)
  have hx (e : Nat) (h : e ∈ es) : e < T ∧ Crossing X s e :=
    ⟨(hm _ h).1,(shift_crossing X (Y-X) s e).mp (hm _ h).2⟩
  have hh (e : Nat) (h : e ∈ es) : f e = weight (run s e).pos + 1 - Y := by
    have hc := (hx e h).2
    have := (crossing_source hc).1
    rw [show f e=height (shift X (Y-X) s) e from rfl,shift_height _ hc]
    unfold weight row
    omega
  have ok : ∀ x ∈ es.map f, ∃ k : Nat, k<7 ∧ x=3+2*(k:Int) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have := hh e he
    obtain ⟨k,hk,h⟩ := w.slot hl hr (hx e he).2
    exact ⟨k,hk,by omega⟩
  have bound (k : Nat) (hk : k<7) : (es.map f).count (3+2*(k:Int)) ≤ rate k := by
    rw [count_map_eq]
    have hn : es.Nodup := List.nodup_iff_pairwise_ne.mpr (hpair.imp (fun h => by omega))
    have hn' := (List.filter_sublist (p:=fun i => decide (f i=3+2*(k:Int)))).nodup hn
    apply Nat.le_trans _ (hc w hl hr T k hk)
    apply hn'.length_le_of_subset
    intro i hi
    obtain ⟨hi,h⟩ := List.mem_filter.mp hi
    have := hh i hi
    have := of_decide_eq_true h
    exact List.mem_filter.mpr ⟨mem_eastEntries.mpr (hx i hi),decide_eq_true (by omega)⟩
  obtain ⟨tail,valid⟩ := pad_for ok bound
  exact ⟨⟨t,es.map f,tail,valid,by simpa only [translate_run] using hrep⟩⟩

theorem Sill.trace (w : Sill s A B Y) (hb : Budgets) (hl : A+7 ≤ X) (hr : X+7 ≤ B)
    (he : EscapesEast s) : Nonempty (Signature s X Y) :=
  w.trace_for hb.controls hl hr he

#print axioms Sill.trace
end LangtonsAnt.Oblique.Flow
