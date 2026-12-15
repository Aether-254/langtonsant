import RibbonForever

/-!
# Arbitrary phase and finite discrepancies

The comparison starts at any phase p of the 104-periodic bit word
with marks 0, 14, 47 and 57. Each 104 clean ticks contribute two
units of width on *each* axis, regardless of the phase or heading.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def pulse (j : Nat) : Bool :=
  decide (j%104=0 ∨ j%104=14 ∨ j%104=47 ∨ j%104=57)

def Perfect (s : State) (a b c d : Int) (t p n : Nat) : Prop :=
  ∀ i<n, record s a b c d (t+i)=true ↔ beat (p+i)

def errors (s : State) (a b c d : Int) (t p n : Nat) : Nat :=
  ((List.range n).filter (fun i => record s a b c d (t+i) != pulse (p+i))).length

variable {s : State} {a b c d : Int} {t p n m i j : Nat}

theorem zero_errors :
    errors s a b c d t p n=0 ↔ Perfect s a b c d t p n := by
  rw [errors,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp only [List.mem_range,bne_iff_ne,ne_eq,Decidable.not_not,Perfect]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Bool.eq_iff_iff,pulse,decide_eq_true_eq,beat]

theorem errors_add (s : State) (a b c d : Int) (t p n m : Nat) :
    errors s a b c d t p (n+m)=errors s a b c d t p n+errors s a b c d (t+n) (p+n) m := by
  simp only [errors,List.range_add,List.filter_append,List.length_append,
    List.filter_map,List.length_map,Function.comp_def,Nat.add_assoc]

theorem Perfect.drop (h : Perfect s a b c d t p n) (hm : i+m≤n) :
    Perfect s a b c d (t+i) (p+i) m := by
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc,h _ (by omega)]

private theorem ordered (hi : i<j) (hj : j<104)
    (hi' : newColumn s a b (t+i)=true) (hj' : newColumn s a b (t+j)=true) :
    width s a b t+2≤width s a b (t+104) := by
  have ha := width_mono s a b (show t≤t+i by omega)
  have hb := width_mono s a b (show t+i+1≤t+j by omega)
  have hc := width_mono s a b (show t+j+1≤t+104 by omega)
  rw [width_step,hi',ite_eq_left rfl] at hb
  rw [width_step,hj',ite_eq_left rfl] at hc
  omega

private theorem two (hi : i<104) (hj : j<104) (hne : i≠j)
    (hi' : newColumn s a b (t+i)=true) (hj' : newColumn s a b (t+j)=true) :
    width s a b t+2≤width s a b (t+104) := by
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact ordered h hj hi' hj'
  exact ordered h hi hj' hi'

def delay (p : Nat) := (104-p%104)%104

theorem delay_spec (p : Nat) : delay p<104 ∧ (p+delay p)%104=0 := by
  unfold delay;omega

theorem Perfect.first (h : Perfect s a b c d t p 104) :
    width s a b t+2≤width s a b (t+104) ∧
    width (rotateState .east s) c d t+2≤width (rotateState .east s) c d (t+104) := by
  let u := delay p
  let v := (u+14)%104
  let x := (u+47)%104
  let y := (u+57)%104
  obtain ⟨hu,h0⟩ := delay_spec p
  change u<104 at hu
  change (p+u)%104=0 at h0
  have hv : v<104 := Nat.mod_lt _ (by decide)
  have hx : x<104 := Nat.mod_lt _ (by decide)
  have hy : y<104 := Nat.mod_lt _ (by decide)
  have huv : u≠v := by unfold v;omega
  have hxy : x≠y := by unfold x y;omega
  have f (r : Nat) (hr : r<104) (hb : beat (p+r)) :
      newColumn s a b (t+r)=arrivalX s (t+r) ∧
      newColumn (rotateState .east s) c d (t+r)= !arrivalX s (t+r) := by
    obtain ⟨h₁,h₂⟩ := record_axes s a b c d (t+r)
    rw [(h _ hr).mpr hb,Bool.true_and] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have h₀ := f u hu (Or.inl h0)
  have h₁ := f v hv (by unfold beat v;omega)
  have h₂ := f x hx (by unfold beat x;omega)
  have h₃ := f y hy (by unfold beat y;omega)
  have e₁ : arrivalX s (t+v)=arrivalX s (t+u) := by
    rw [arrival_shift,arrival_shift];unfold v;split <;> split <;> first | rfl | omega
  have e₂ : arrivalX s (t+x)= !arrivalX s (t+u) := by
    rw [arrival_shift,arrival_shift];unfold x;split <;> split <;> first | simp;done | omega
  have e₃ : arrivalX s (t+y)= !arrivalX s (t+u) := by
    rw [arrival_shift,arrival_shift];unfold y;split <;> split <;> first | simp;done | omega
  rw [e₁] at h₁
  rw [e₂,Bool.not_not] at h₂
  rw [e₃,Bool.not_not] at h₃
  cases he : arrivalX s (t+u) <;> rw [he] at h₀ h₁ h₂ h₃
  · exact ⟨two hx hy hxy h₂.1 h₃.1,two hu hv huv h₀.2 h₁.2⟩
  exact ⟨two hu hv huv h₀.1 h₁.1,two hx hy hxy h₂.2 h₃.2⟩

theorem Perfect.growth (h : Perfect s a b c d t p (104*n)) :
    width s a b t+2*n≤width s a b (t+104*n) ∧
    width (rotateState .east s) c d t+2*n≤width (rotateState .east s) c d (t+104*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := ih (fun i hi => h _ (by omega))
    have hb := (h.drop (i:=104*n) (m:=104) (by omega)).first
    rw [show t+104*(n+1)=t+104*n+104 by omega]
    omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.zero_errors
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_add
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Perfect.first
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Perfect.growth
