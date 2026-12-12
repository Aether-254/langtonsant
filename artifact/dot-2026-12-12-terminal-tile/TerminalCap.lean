import PeriodicTerminal
import Profile126

/-!
# A width-independent cap for three-column periodic tails through period 134

Choose one cut among any three consecutive sufficiently far columns.
Both cumulative fees in the 42-clock transfer charge the same phase
class on this orbit. At a time with *any later return west*, the counts
at all three charged cuts must be strictly below their final values.
This makes the finite transfer impossible, so x is at most X+12. A
single period shift caps the whole final segment at X+15.
-/

namespace LangtonsAnt.FreshPieces

open DiagonalStrip EastExcursionReplay

variable {s : State} {P e n t : Nat} {X y : Int}

def LightThree (s : State) (P : Nat) (X : Int) : Prop :=
  (cutPhases s P X true).length ≤ 11 ∧
    (cutPhases s P X true).length + (cutPhases s P (X+2) true).length ≤ 23

theorem light_among_three (h : HighwayFrom s 0 P (3,y)) (hP : P≤134) (A : Int) :
    ∃ X : Int, A≤X ∧ X≤A+2 ∧ LightThree s P X := by
  have ht := four_mul_phase_mass h A
  have h₁ : cutPhases s P (A+1+2) true = cutPhases s P A true := by
    simp only [cutPhases,show (A+1+2)%3=A%3 by omega]
  have h₂ : cutPhases s P (A+2+2) true = cutPhases s P (A+1) true := by
    simp only [cutPhases,show (A+2+2)%3=(A+1)%3 by omega]
  by_cases ha : LightThree s P A
  · exact ⟨A,by omega,by omega,ha⟩
  by_cases hb : LightThree s P (A+1)
  · exact ⟨A+1,by omega,by omega,hb⟩
  refine ⟨A+2,by omega,by omega,?_⟩
  unfold LightThree at *
  rw [h₁] at hb
  rw [h₂]
  omega

private theorem mono_entries (s : State) (X : Int) {i j : Nat} (hij : i≤j) :
    (eastEntries X s i).length ≤ (eastEntries X s j).length := by
  have h : (eastEntries X s i).Nodup := List.filter_sublist.nodup List.nodup_range
  apply h.length_le_of_subset
  intro e he
  obtain ⟨hn,hc⟩ := mem_eastEntries.mp he
  exact mem_eastEntries.mpr ⟨by omega,hc⟩

private theorem tick {e : Nat} (hc : Crossing X s e) (ht : t ≤ e) :
    (eastEntries X s t).length+1 ≤ (eastEntries X s (e+1)).length := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  have hd : (e::eastEntries X s t).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by have := (mem_eastEntries.mp h).1; omega,hnd⟩
  have hsub : e::eastEntries X s t ⊆ eastEntries X s (e+1) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact mem_eastEntries.mpr ⟨by omega,hc⟩
    · obtain ⟨hn,h⟩ := mem_eastEntries.mp hi
      exact mem_eastEntries.mpr ⟨by omega,h⟩
  exact hd.length_le_of_subset hsub

theorem entry_phase_bound (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1 + (P:Int) < X) (N : Nat) :
    (eastEntries X s N).length ≤ (cutPhases s P X true).length := by
  obtain ⟨M,hM⟩ := cut_histogram (X:=X) (d:=true) h hp (by
    intro i hi
    have := x_le_xstart_add_time s (i+1)
    change (run s (i+1)).pos.1 ≤ X
    omega)
  have hle := mono_entries s X (show N≤M+N by omega)
  rw [east_is_times _ (M+N),hM (M+N) (by omega)] at hle
  exact hle

theorem three_farther (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (Z : Int) (t : Nat) :
    ∃ N≥t, Z ≤ (run s N).pos.1 := by
  let k := t+(Z-s.pos.1).toNat+1
  have hk : k≤P*k := Nat.le_mul_of_pos_left k hp
  have hb (j : Nat) (_ : 0≤j) : (run s (j+P)).pos.1=(run s j).pos.1+3 :=
    congrArg Prod.fst (h j (Nat.zero_le _)).1
  have hv := x_period_blocks hb k 0
  simp only [Nat.zero_add,Nat.add_zero,run_zero] at hv
  refine ⟨P*k,?_,?_⟩ <;> dsimp [k] at * <;> omega

theorem last_east_at_far_cut (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1 + (P:Int) < X) :
    ∃ e, LastEastCrossing s X e := by
  let A := (cutPhases s P X true).length
  have hb (N : Nat) : (eastEntries X s N).length ≤ A := entry_phase_bound h hp hfar N
  have seek (t k : Nat) (ht : (run s t).pos.1<X)
      (hk : A - (eastEntries X s t).length ≤ k) : ∃ e, LastEastCrossing s X e := by
    induction k generalizing t with
    | zero =>
      obtain ⟨N,hn,hn'⟩ := three_farther h hp X t
      obtain ⟨e,he,_,hc,_⟩ := entry hn' hn ht
      have := tick hc he
      have := hb (e+1)
      omega
    | succ k ih =>
      obtain ⟨N,hn,hn'⟩ := three_farther h hp X t
      obtain ⟨e,he,_,hc,_⟩ := entry hn' hn ht
      by_cases hwest : ∃ r>e, (run s r).pos.1<X
      · obtain ⟨r,hr,hw⟩ := hwest
        have h₁ := tick hc he
        have h₂ := mono_entries s X (show e+1≤r by omega)
        exact ih r hw (by omega)
      · refine ⟨e,hc,?_⟩
        intro r hr
        exact Int.le_of_not_gt (fun hw => hwest ⟨r,hr,hw⟩)
  exact seek 0 A (by rw [run_zero]; omega) (by omega)

/-- A later return west leaves at least one unused event in every
phase class represented on or to the east of this cut. -/
theorem reserved_entry (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1 + (P:Int) < X) (hnt : n≤t) (hw : (run s t).pos.1<X) :
    (eastEntries X s n).length + 1 ≤ (cutPhases s P X true).length := by
  obtain ⟨N,hn,hn'⟩ := three_farther h hp X t
  obtain ⟨e,he,_,hc,_⟩ := entry hn' hn hw
  exact Nat.le_trans (tick hc (Nat.le_trans hnt he)) (entry_phase_bound h hp hfar (e+1))

private theorem no_charge {a f e v w : Nat} (ha : a≤11) (hb : a+f≤23)
    (he : e+1≤a) (hv : v+1≤f) (hw : w+1≤f) :
    e+Tenth.credit₂ v+Tenth.credit₅ w < 11 := by
  have h := Tenth.disjoint_credit (f-1)
  unfold Tenth.credit₂ Tenth.credit₅ at *
  omega

theorem light_return_cap (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1 + (P:Int) < X)
    (hwhite : ∀ r : Point, X≤r.1 → s.board r=false)
    (hl : LightThree s P X) (hnt : n≤t) (hw : (run s t).pos.1<X) :
    (run s n).pos.1 ≤ X+12 := by
  have he := reserved_entry h hp hfar hnt hw
  have hv := reserved_entry (X:=X+2) h hp (by omega) hnt (by omega)
  have hq := reserved_entry (X:=X+5) h hp (by omega) hnt (by omega)
  rw [show cutPhases s P (X+5) true=cutPhases s P (X+2) true by
      simp only [cutPhases,show (X+5)%3=(X+2)%3 by omega]] at hq
  have hs := no_charge hl.1 hl.2 he hv hq
  apply Int.le_of_not_gt
  intro hhigh
  exact (Nat.not_lt_of_ge (Tenth.transfer (N:=n) (by omega) hwhite (by omega))) hs

structure LightTerminal (s : State) (P : Nat) (X : Int) (e : Nat) : Prop where
  far : s.pos.1 + (P:Int) < X
  white : ∀ r : Point, X≤r.1 → s.board r=false
  last : LastEastCrossing s X e
  light : LightThree s P X
  total : ∀ N, (eastEntries X s N).length ≤ 11
  prior : ∀ n≤e, (run s n).pos.1 ≤ X+12
  terminal : ∀ i≤P, X≤(run s (e+1+i)).pos.1 ∧ (run s (e+1+i)).pos.1≤X+15

theorem light_terminal (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1 + (P:Int) < X)
    (hwhite : ∀ r : Point, X≤r.1 → s.board r=false)
    (hl : LightThree s P X) :
    ∃ e, LightTerminal s P X e := by
  obtain ⟨e,he⟩ := last_east_at_far_cut h hp hfar
  have hbefore (n : Nat) (hn : n≤e) : (run s n).pos.1 ≤ X+12 :=
    light_return_cap h hp hfar hwhite hl hn (Int.lt_of_not_ge he.1.1)
  refine ⟨e,hfar,hwhite,he,hl,
    fun N => Nat.le_trans (entry_phase_bound h hp hfar N) hl.1,hbefore,?_⟩
  intro i hi
  refine ⟨he.2 _ (by omega),?_⟩
  have hstart : (run s (e+1)).pos.1=X := congrArg Prod.fst (crossing_pose he.1).1
  have hearly := x_le_xstart_add_time s (e+1)
  let j := e+1+i-P
  have hj : j+P=e+1+i := by dsimp [j]; omega
  have hx := congrArg Prod.fst (h j (Nat.zero_le _)).1
  change (run s (j+P)).pos.1=(run s j).pos.1+3 at hx
  rw [hj] at hx
  by_cases h₀ : j=e+1
  · rw [h₀,hstart] at hx; omega
  have := hbefore j (by dsimp [j] at *; omega)
  omega

/-- No restriction on the second drift coordinate or on a transverse
strip is imposed. The selected cut can be taken arbitrarily far out. -/
theorem far_light_terminal (h : HighwayFrom s 0 P (3,y)) (hp : 0<P) (hP : P≤134)
    (hf : FiniteSupport s.board) (L : Int) :
    ∃ X≥L, ∃ e, LightTerminal s P X e := by
  obtain ⟨A,_,ha⟩ := fresh_east_cut hf
  let B := max (max A L) (s.pos.1+(P:Int)+1)
  obtain ⟨X,hX,_,hl⟩ := light_among_three h hP B
  have hfar : s.pos.1+(P:Int)<X := by dsimp [B] at hX; omega
  refine ⟨X,by dsimp [B] at hX; omega,light_terminal h hp hfar ?_ hl⟩
  exact fun r hr => ha r (by dsimp [B] at hX; omega)

#print axioms light_among_three
#print axioms light_return_cap
#print axioms light_terminal
#print axioms far_light_terminal

end LangtonsAnt.FreshPieces
