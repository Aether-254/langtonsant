import HaloBounds

namespace LangtonsAnt.FreshPieces.Halo
open DiagonalStrip EastExcursionReplay
open Tenth (count)
open Dawn (events tick)

def Cheap150 (a b c : Nat) : Prop :=
  a≤12 ∧ b≤17 ∧ 2*a+c≤39 ∧ 3*a+b≤50

theorem select_150 {a b c : Nat} (hs : a+b+c=39)
    (ha : 11≤a ∨ 22≤a+c) (hb : 11≤b ∨ 22≤b+a) (hc : 11≤c ∨ 22≤c+b) :
    (a=13 ∧ b=13 ∧ c=13) ∨ Cheap150 a b c ∨ Cheap150 b c a ∨ Cheap150 c a b := by
  unfold Cheap150
  by_cases ea : a≤11
  · omega
  by_cases eb : b≤11
  · omega
  by_cases ec : c≤11
  · omega
  by_cases fa : a=12
  · by_cases fb : b=12 <;> omega
  by_cases fb : b=12 <;> omega

private theorem charge_150 {s : State} {X y : Int}
    (h : HighwayFrom s 0 150 (3,y))
    (hfar : s.pos.1+(150:Int)<X) (hw : ∀ r : Point, X≤r.1 → s.board r=false) :
    11≤events s 150 X ∨ 22≤events s 150 X+events s 150 (X+2) := by
  obtain ⟨N,_,hn⟩ := three_farther h (by decide) (X+13) 0
  have hu := Tenth.transfer (X:=X) (by omega) hw hn
  have h₀ := entry_phase_bound h (by decide) hfar N
  have h₂ := entry_phase_bound (X:=X+2) h (by decide) (by omega) N
  have h₅ := entry_phase_bound (X:=X+5) h (by decide) (by omega) N
  rw [show cutPhases s 150 (X+5) true=cutPhases s 150 (X+2) true by
    simp only [cutPhases,show (X+5)%3=(X+2)%3 by omega]] at h₅
  have hm := Tenth.paid_mono h₀ h₂ h₅
  have hd := Tenth.disjoint_credit (cutPhases s 150 (X+2) true).length
  unfold events
  omega

structure Data150 (s : State) (X y : Int) : Prop where
  orbit : HighwayFrom s 0 150 (3,y)
  drift : -3≤y ∧ y≤3
  far : s.pos.1+(150:Int)<X
  white : ∀ r : Point, X≤r.1 → s.board r=false
  mass : events s 150 X + events s 150 (X+1) + events s 150 (X+2) = 39
  traffic :
    (events s 150 X=13 ∧ events s 150 (X+1)=13 ∧ events s 150 (X+2)=13) ∨
    Cheap150 (events s 150 X) (events s 150 (X+1)) (events s 150 (X+2))

theorem choose_cut_150 {s : State} {y : Int} (h : HighwayFrom s 0 150 (3,y))
    (hf : FiniteSupport s.board) : ∃ X, Data150 s X y := by
  have speed := h.forty_two_mul_linf hf
  have hᵧ := Nat.le_max_right (3:Int).natAbs y.natAbs
  simp only at speed
  obtain ⟨B,_,hb⟩ := fresh_east_cut hf
  let L := max B (s.pos.1+(150:Int)+1)
  have hfar (X : Int) (hx : L≤X) : s.pos.1+(150:Int)<X := by dsimp [L] at hx; omega
  have hw (X : Int) (hx : L≤X) : ∀ r : Point, X≤r.1 → s.board r=false :=
    fun r hr => hb r (by dsimp [L] at hx; omega)
  have hm := four_mul_phase_mass h L
  have ha := charge_150 h (hfar L (by omega)) (hw L (by omega))
  have hc := charge_150 h (hfar (L+1) (by omega)) (hw _ (by omega))
  have hd := charge_150 h (hfar (L+2) (by omega)) (hw _ (by omega))
  have e₀ : events s 150 (L+1+2) = events s 150 L := by
    simp only [events,cutPhases,show (L+1+2)%3=L%3 by omega]
  have e₁ : events s 150 (L+2+2) = events s 150 (L+1) := by
    simp only [events,cutPhases,show (L+2+2)%3=(L+1)%3 by omega]
  have e₂ : events s 150 (L+1+1)=events s 150 (L+2) := congrArg _ (by omega)
  have e₃ : events s 150 (L+2+1)=events s 150 L := by
    rw [show L+2+1=L+1+2 by omega,e₀]
  rw [e₀] at hc
  rw [e₁] at hd
  change 4*(events s 150 L + events s 150 (L+1) + events s 150 (L+2))=150+6 at hm
  have make (X : Int) (hx : L≤X) (ht :
      (events s 150 X=13 ∧ events s 150 (X+1)=13 ∧ events s 150 (X+2)=13) ∨
      Cheap150 (events s 150 X) (events s 150 (X+1)) (events s 150 (X+2))) :
      Data150 s X y := by
    have hm := four_mul_phase_mass h X
    exact ⟨h,by omega,hfar X hx,hw X hx,by unfold events; omega,ht⟩
  rcases select_150 (by omega) ha hc hd with hh|hh|hh|hh
  · exact ⟨L,make L (by omega) (.inl hh)⟩
  · exact ⟨L,make L (by omega) (.inr hh)⟩
  · exact ⟨L+1,make _ (by omega) (.inr (by rwa [e₂,e₀]))⟩
  · exact ⟨L+2,make _ (by omega) (.inr (by rwa [e₃,e₁]))⟩

theorem Data150.image {s : State} {X y : Int} {e : Nat}
    (a : Data150 s X y) (hc : Crossing X s e) : Crossing (X+3) s (e+150) := by
  have h₀ := congrArg Prod.fst (a.orbit e (Nat.zero_le _)).1
  have h₁ := congrArg Prod.fst (a.orbit (e+1) (Nat.zero_le _)).1
  change (run s (e+150)).pos.1=(run s e).pos.1+3 at h₀
  change (run s (e+1+150)).pos.1=(run s (e+1)).pos.1+3 at h₁
  rw [show e+1+150=e+150+1 by omega] at h₁
  unfold Crossing East at *
  omega

theorem Data150.image_reserve {s : State} {X y : Int} {e t : Nat}
    (a : Data150 s X y) (hc : Crossing X s e) (ht : t<e+1+150) :
    count s t (X+3)+1≤events s 150 X := by
  have hf := a.far
  have hu := entry_phase_bound (X:=X+3) a.orbit (by decide) (by omega) (e+150+1)
  have hi := tick (a.image hc) (show t≤e+150 by omega)
  rw [show cutPhases s 150 (X+3) true=cutPhases s 150 X true by
    simp only [cutPhases,show (X+3)%3=X%3 by omega]] at hu
  unfold count events at *
  omega

#print axioms select_150
#print axioms choose_cut_150
#print axioms Data150.image
#print axioms Data150.image_reserve
end LangtonsAnt.FreshPieces.Halo
