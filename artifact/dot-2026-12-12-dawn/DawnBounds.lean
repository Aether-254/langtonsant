import AxisTenSpeed
import TerminalMirror

/-!
# Picking the launch cut and reserving its shifted image

At a short three-column period there is a cyclic choice of traffic
bounds A≤11, B≤13, 2A+C≤34 and A+B+C≤35. Once a launch crosses the
first cut, the shifted crossing one period later reserves an entry
three columns farther right. If the launch returns, there is a second
reservation at that farther cut. No information about the transverse
extent of the trajectory is required.
-/

namespace LangtonsAnt.FreshPieces.Dawn
open DiagonalStrip EastExcursionReplay
open Tenth (count)

variable {s : State} {P t e : Nat} {X y : Int}

theorem tick {e : Nat} (hc : Crossing X s e) (ht : t ≤ e) :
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


private def Cheap (a b c : Nat) : Prop :=
  a≤11 ∧ b≤13 ∧ 2*a+c≤34

private theorem pick {a b c : Nat} (hs : a+b+c≤35)
    (ha : 11≤a ∨ 22≤a+c) (hb : 11≤b ∨ 22≤b+a) (hc : 11≤c ∨ 22≤c+b) :
    Cheap a b c ∨ Cheap b c a ∨ Cheap c a b := by
  unfold Cheap
  omega

abbrev events (s : State) (P : Nat) (X : Int) : Nat :=
  (cutPhases s P X true).length

private theorem charge (h : HighwayFrom s 0 P (3,y)) (hp : 0<P)
    (hfar : s.pos.1+(P:Int)<X) (hw : ∀ r : Point, X≤r.1 → s.board r=false) :
    11≤events s P X ∨ 22≤events s P X+events s P (X+2) := by
  obtain ⟨N,_,hn⟩ := three_farther h hp (X+13) 0
  have hu := Tenth.transfer (X:=X) (by omega) hw hn
  have h₀ := entry_phase_bound h hp hfar N
  have h₂ := entry_phase_bound (X:=X+2) h hp (by omega) N
  have h₅ := entry_phase_bound (X:=X+5) h hp (by omega) N
  rw [show cutPhases s P (X+5) true=cutPhases s P (X+2) true by
    simp only [cutPhases,show (X+5)%3=(X+2)%3 by omega]] at h₅
  have hm := Tenth.paid_mono h₀ h₂ h₅
  have hd := Tenth.disjoint_credit (cutPhases s P (X+2) true).length
  unfold events
  omega

structure Data (s : State) (P : Nat) (X y : Int) : Prop where
  orbit : HighwayFrom s 0 P (3,y)
  pos : 0<P
  periods : P=126 ∨ P=130 ∨ P=134
  drift : -3≤y ∧ y≤3
  far : s.pos.1+(P:Int)<X
  white : ∀ r : Point, X≤r.1 → s.board r=false
  small : events s P X ≤11
  near : events s P (X+1) ≤13
  pair : 2*events s P X + events s P (X+2) ≤34
  mass : events s P X + events s P (X+1) + events s P (X+2) ≤35

theorem choose_cut (h : HighwayFrom s 0 P (3,y)) (hP : P≤134)
    (hf : FiniteSupport s.board) : ∃ X, Data s P X y := by
  have speed := h.forty_two_mul_linf hf
  have hₓ := Nat.le_max_left (3:Int).natAbs y.natAbs
  have hᵧ := Nat.le_max_right (3:Int).natAbs y.natAbs
  simp only at speed
  have hp : 0<P := by omega
  obtain ⟨B,_,hb⟩ := fresh_east_cut hf
  let L := max B (s.pos.1+(P:Int)+1)
  have hfar (X : Int) (hx : L≤X) : s.pos.1+(P:Int)<X := by dsimp [L] at hx; omega
  have hw (X : Int) (hx : L≤X) : ∀ r : Point, X≤r.1 → s.board r=false :=
    fun r hr => hb r (by dsimp [L] at hx; omega)
  have hm := four_mul_phase_mass h L
  have ha := charge h hp (hfar L (by omega)) (hw L (by omega))
  have hc := charge h hp (hfar (L+1) (by omega)) (hw _ (by omega))
  have hd := charge h hp (hfar (L+2) (by omega)) (hw _ (by omega))
  have e₀ : events s P (L+1+2) = events s P L := by
    simp only [events,cutPhases,show (L+1+2)%3=L%3 by omega]
  have e₁ : events s P (L+2+2) = events s P (L+1) := by
    simp only [events,cutPhases,show (L+2+2)%3=(L+1)%3 by omega]
  have e₂ : events s P (L+1+1)=events s P (L+2) := congrArg _ (by omega)
  have e₃ : events s P (L+2+1)=events s P L := by
    rw [show L+2+1=L+1+2 by omega,e₀]
  rw [e₀] at hc
  rw [e₁] at hd
  change 4*(events s P L + events s P (L+1) + events s P (L+2))=P+6 at hm
  have hmake (X : Int) (hx : L≤X)
      (hl : Cheap (events s P X) (events s P (X+1)) (events s P (X+2))) :
      Data s P X y := by
    have ht := four_mul_phase_mass h X
    exact ⟨h,hp,by omega,by omega,hfar X hx,hw X hx,hl.1,hl.2.1,hl.2.2,
      by unfold events; omega⟩
  rcases pick (by omega) ha hc hd with h'|h'|h'
  · exact ⟨L,hmake _ (by omega) h'⟩
  · exact ⟨L+1,hmake _ (by omega) (by rw [e₂,e₀]; exact h')⟩
  · exact ⟨L+2,hmake _ (by omega) (by rw [e₃,e₁]; exact h')⟩

theorem image_crossing (a : Data s P X y) (hc : Crossing X s e) :
    Crossing (X+3) s (e+P) := by
  have hz := congrArg Prod.fst (a.orbit e (Nat.zero_le _)).1
  have hz' := congrArg Prod.fst (a.orbit (e+1) (Nat.zero_le _)).1
  change (run s (e+P)).pos.1=(run s e).pos.1+3 at hz
  change (run s (e+1+P)).pos.1=(run s (e+1)).pos.1+3 at hz'
  rw [show e+1+P=e+P+1 by omega] at hz'
  unfold Crossing East at *
  omega

theorem Data.first_bound (a : Data s P X y) (N : Nat) : count s N X ≤11 :=
  Nat.le_trans (entry_phase_bound a.orbit a.pos a.far N) a.small

theorem Data.reserves (a : Data s P X y) (hc : Crossing X s e)
    (ht : e+1≤t) (ht' : t<e+1+P) :
    count s t (X+1) ≤ 13 ∧
    2*count s t X + count s t (X+2) ≤ 34 ∧
    count s t X + count s t (X+1) + count s t (X+2) ≤ 35 ∧
    count s t (X+3) ≤ 10 ∧
    ((run s t).pos.1<X →
      count s t X ≤ 10 ∧
      count s t (X+1) ≤ 12 ∧
      2*count s t X + count s t (X+2) ≤ 31 ∧
      count s t X + count s t (X+1) + count s t (X+2) ≤ 32 ∧
      count s t (X+3) ≤ 9) := by
  have h₀ := entry_phase_bound a.orbit a.pos a.far t
  have hf := a.far
  have h₁ := entry_phase_bound (X:=X+1) a.orbit a.pos (by omega) t
  have h₂ := entry_phase_bound (X:=X+2) a.orbit a.pos (by omega) t
  have h₃ := entry_phase_bound (X:=X+3) a.orbit a.pos (by omega) (e+P+1)
  have hi := tick (image_crossing a hc) (show t≤e+P by omega)
  have hcycle : cutPhases s P (X+3) true=cutPhases s P X true := by
    simp only [cutPhases,show (X+3)%3=X%3 by omega]
  rw [hcycle] at h₃
  have hs := a.small
  have hn := a.near
  have hp := a.pair
  have hm := a.mass
  unfold events at hs hn hp hm
  unfold count
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro hw
  have r₀ := reserved_entry a.orbit a.pos hf (Nat.le_refl _) hw
  have r₁ := reserved_entry (X:=X+1) a.orbit a.pos (by omega) (Nat.le_refl t) (by omega)
  have r₂ := reserved_entry (X:=X+2) a.orbit a.pos (by omega) (Nat.le_refl t) (by omega)
  have hshift := congrArg Prod.fst (a.orbit t (Nat.zero_le _)).1
  change (run s (t+P)).pos.1=(run s t).pos.1+3 at hshift
  have r₃ := reserved_entry (X:=X+3) a.orbit a.pos (by omega)
    (show e+P+1≤t+P by omega) (by omega)
  rw [hcycle] at r₃
  omega

#print axioms choose_cut
#print axioms Data.reserves

end LangtonsAnt.FreshPieces.Dawn
