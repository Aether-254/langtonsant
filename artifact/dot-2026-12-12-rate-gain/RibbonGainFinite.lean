import RibbonGainPeriods

/-!
# A finite local certificate for a 104-divisible tail

Before the first local witness use the count bound for a whole
L-block. At the first witness either retain its period and the
universal divisibility property, or charge the suffix by a
nonmultiple of length at most L. The endpoint reserve is 4L.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

def Found (s : State) (t n L : Nat) : Prop :=
  (∀ u P v, HighwayFrom s u P v → 104∣P) ∧
  ∃ u P v, t≤u ∧ 0<P ∧ P≤L ∧ u+P≤t+n ∧ 104∣P ∧ HighwayFrom s u P v ∧
    ∀ j, readColor s (u+j+P)=readColor s (u+j)

variable {s : State} {a b c d : Int} {t p n D L : Nat}

theorem Found.back (h : Found s (t+L) (n-L) L) (hn : L≤n) : Found s t n L := by
  obtain ⟨he,u,P,v,hu,hp,hl,hb,hd,hh,hc⟩ := h
  exact ⟨he,u,P,v,by omega,hp,hl,by omega,hd,hh,hc⟩

theorem local_control (hw : Witnessed (run s t) L) (hn : L≤n)
    (hf : ¬Found s t n L) (a b c d : Int) (p : Nat) :
    marks p n≤errors s a b c d t p n+4*L := by
  obtain ⟨u,P,v,hu,hp,hl,hh,hc⟩ := period_inside hw
  have hx : ¬(∀ z Q w, HighwayFrom s z Q w → 104∣Q) :=
    fun ha => hf ⟨ha,u,P,v,hu,hp,by omega,by omega,ha _ _ _ hh,hh,hc⟩
  simp only [Classical.not_forall] at hx
  obtain ⟨z,Q,w,hw',hd⟩ := hx
  obtain ⟨R,v',hr,hb,he,hh'⟩ := reduce hh hp hw' hd
  have hi := translating (t:=t+L) hh' hr he (by omega) a b c d (p+L) (n-L)
  have hm : marks p L≤L := count_le pulse p L
  rw [show n=L+(n-L) by omega,marks_add,errors_add]
  omega

theorem envelope (hs : InkRectangle s a b c d) (hl : 0<L) (hd : 2*D≤recordCharge L)
    (hf : ¬Found s t n L) (p : Nat) :
    D*marks p n≤D*errors s a b c d t p n+n+4*(D*L) := by
  induction n using Nat.strongRecOn generalizing t p with
  | ind n ih =>
    by_cases hn : L≤n
    · by_cases hw : Witnessed (run s t) L
      · have hx := Nat.mul_le_mul_left D (local_control hw hn hf a b c d p)
        rw [Nat.mul_add,Nat.mul_left_comm D 4] at hx
        omega
      have hb := local_event_scale hs hw hd
      have hx := Nat.mul_le_mul_left D (raw s a b c d t p L)
      rw [Nat.mul_add] at hx
      have hh := ih (n-L) (by omega) (t:=t+L) (fun h => hf (h.back hn)) (p+L)
      rw [show n=L+(n-L) by omega,marks_add,errors_add,Nat.mul_add D,Nat.mul_add D]
      omega
    have hm := Nat.mul_le_mul_left D (Nat.le_trans (count_le pulse p n) (by omega : n≤L))
    unfold marks
    omega

theorem finite (hs : InkRectangle s a b c d) (hl : 0<L) (hd : 2*D≤recordCharge L)
    (h : D*errors s a b c d t p n+n+4*(D*L)<D*marks p n) : Found s t n L :=
  Classical.byContradiction (fun hf => Nat.not_le.mpr h (envelope hs hl hd hf p))

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Found.back
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.local_control
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.envelope
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.finite
