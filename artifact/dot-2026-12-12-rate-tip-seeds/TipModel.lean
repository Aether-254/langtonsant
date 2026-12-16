import TipDecision

/-!
# Constructing an explicit finite initial black list
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

def patch (m w : Nat) :=
  ((triangle m).map (fun p => (-(p.1:Int),(p.2:Int)))).filter (pixel m w)

def model (m i w : Nat) : FiniteState := ⟨patch m w,(0,↑(m-2*i)),.east⟩

def box (m : Nat) (s : FiniteState) : View := ⟨s.toState,-↑m,0,0,↑m⟩

def synth (m : Nat) : Option FiniteState :=
  (witness m).map (fun z => model m z.1 z.2)

variable {m i w : Nat} {s : FiniteState}

theorem patch_iff (m w : Nat) (p : Point) : p ∈ patch m w ↔ pixel m w p=true := by
  rw [patch,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  unfold pixel at h
  split at h
  · apply List.mem_map.mpr
    exact ⟨((-p.1).toNat,p.2.toNat),inside (by omega) (by omega),
      Prod.ext (by dsimp only;omega) (by dsimp only;omega)⟩
  contradiction

theorem patch_size (m w : Nat) : (patch m w).length≤area m := by
  unfold patch
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map,length_triangle];exact Nat.le_refl _

theorem box_model (m i w : Nat) : box m (model m i w)=canonical m i w := by
  have h : (fun p => decide (p ∈ patch m w))=pixel m w := by
    funext p
    rw [Bool.eq_iff_iff,decide_eq_true_eq,patch_iff]
  unfold box model FiniteState.toState
  dsimp only
  rw [h];rfl

theorem synth_sound (hm : 0<m) (he : synth m=some s) :
    s.black.length≤area m ∧ (box m s).Legit ∧ Silent (box m s) (delay m-1) ∧
      Train (box m s) (delay m-1) (delay m) := by
  unfold synth at he
  obtain ⟨⟨i,w⟩,hw,rfl⟩ := Option.map_eq_some_iff.mp he
  dsimp only
  rw [box_model]
  exact ⟨patch_size m w,(witness_sound hm hw).2.2⟩

/-- Quantification over all pasts and mark times is equivalent to one
explicit finite black list in the fixed new box, starting after exactly
q−1 unmarked departures. -/
theorem finite_iff (hm : 0<m) :
    Occurs m ↔ ∃ s : FiniteState, s.black.length≤area m ∧ (box m s).Legit ∧
        Silent (box m s) (delay m-1) ∧ Train (box m s) (delay m-1) (delay m) := by
  constructor
  · intro h
    have hp : (synth m).isSome=true := by
      rw [synth,Option.isSome_map]
      exact (verdict_iff hm).mpr h
    obtain ⟨s,he⟩ := Option.isSome_iff_exists.mp hp
    exact ⟨s,synth_sound hm he⟩
  rintro ⟨s,_,hl,_,ht⟩
  exact ⟨box m s,_,hl,ht⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.patch_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.patch_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.box_model
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.synth_sound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.finite_iff
