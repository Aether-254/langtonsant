import SignWallStride

/-!
# Compress phase tickets using the same-site clock

All queries at one site have the same time modulo four. For
q dividing both P and 4, only P/q phases per sign can occur
there. No count of phases of other sites is discarded for free.
-/

namespace LangtonsAnt.SignTrace.Wall

def compact (s : State) (P q i : Nat) : Ticket :=
  ((run s i).pos,sign (run s i).dir,(i%P)/q)

def divisor (P : Nat) := if P%4=0 then 4 else 2

def copies (P : Nat) := 2*(P/divisor P)

variable {s : State} {R : Board} {X Y : List Point} {T P a b i q : Nat}

theorem clock (hx : (run s a).pos=(run s b).pos) : a%4=b%4 := by
  have ha := RecordFront.tick_run s a
  have hb := RecordFront.tick_run s b
  unfold RecordFront.tick at ha hb
  rw [hx,same_cell_same_axis s hx] at ha
  omega

theorem compact_injective (hs : Repeats (signal R s) T P)
    (h4 : q∣4) (hp : q∣P) (ha : T≤a) (hb : T≤b)
    (he : compact s P q a=compact s P q b) : a=b := by
  simp only [compact,Prod.mk.injEq] at he
  have hc : a%P%q=b%P%q := by
    rw [Nat.mod_mod_of_dvd _ hp,Nat.mod_mod_of_dvd _ hp,
      ←Nat.mod_mod_of_dvd a h4,←Nat.mod_mod_of_dvd b h4,clock he.1]
  have hm : a%P=b%P := by
    have hh := Nat.mod_add_div (a%P) q
    rw [hc,he.2.2,Nat.mod_add_div] at hh
    exact hh.symm
  exact injective hs ha hb (by simp [ticket,he.1,he.2.1,hm])

theorem valid_card (hp : 0<P) (hq : 0<q) (hd : q∣P)
    (hy : (run s i).pos∈Y) :
    compact s P q i∈cards Y (P/q) := by
  have hl : (i%P)/q<P/q := (Nat.div_lt_iff_lt_mul hq).mpr (by
    rw [Nat.div_mul_cancel hd]
    exact Nat.mod_lt _ hp)
  refine List.mem_flatMap.mpr ⟨_,hy,List.mem_append.mpr ?_⟩
  unfold compact
  cases sign (run s i).dir
  · exact Or.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr hl,rfl⟩)
  exact Or.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr hl,rfl⟩)

theorem count {I : List Nat} (hs : Repeats (signal R s) T P) (hp : 0<P)
    (hq : 0<q) (h4 : q∣4) (hd : q∣P) (hi : I.Nodup)
    (hh : ∀ i∈I, T≤i ∧ (run s i).pos∈Y) :
    I.length≤2*(P/q)*Y.length := by
  have hu : (I.map (compact s P q)).Nodup := by
    apply List.pairwise_map.mpr
    exact hi.imp_of_mem (fun ha hb hne he =>
      hne (compact_injective hs h4 hd (hh _ ha).1 (hh _ hb).1 he))
  have hs' : I.map (compact s P q)⊆cards Y (P/q) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact valid_card hp hq hd (hh _ hi).2
  simpa only [List.length_map,length_cards] using hu.length_le_of_subset hs'

theorem cost_cases (h : Driven s X T P) :
    copies P=(if P%4=0 then P/2 else P) := by
  have := parity h
  unfold copies divisor
  split <;> omega

theorem congestion {I : List Nat} (h : Driven s X T P) (hi : I.Nodup)
    (hh : ∀ i∈I, T≤i ∧ (run s i).pos∈Y) :
    I.length≤copies P*Y.length := by
  have he := parity h
  obtain ⟨hp,_,_,_,hs⟩ := h
  unfold copies divisor
  split
  · exact count hs hp (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by assumption)) hi hh
  exact count hs hp (by decide) (by decide) (Nat.dvd_of_mod_eq_zero he) hi hh

end LangtonsAnt.SignTrace.Wall
