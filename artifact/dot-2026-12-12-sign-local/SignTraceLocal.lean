import SignLocalScalar

/-!
# A fixed pair of phases must carry escaping splits

The same pair is used for every requested lateness and length. Its
query sites, time offsets and the sizes of the gaps may all change.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Unbounded (R : Nat → Nat → Prop) :=
  ∀ B, ∃ i j, B≤i ∧ B<j-i ∧ R i j

variable {s : State} {P r t : Nat}

theorem pigeon (hp : 0<P) (f : Nat → Nat → Nat)
    {R : Nat → Nat → Prop} (hh : Unbounded R) :
    ∃ r, Unbounded (fun i j => R i j ∧ (f i j)%P=r) := by
  let A := fun r B => ∃ i j, B≤i ∧ B<j-i ∧ R i j ∧ (f i j)%P=r
  apply Classical.byContradiction
  intro hn
  have he (r : Nat) : ∃ B, ∀ C, B≤C → ¬ A r C := by
    apply Classical.byContradiction
    intro hm
    apply hn
    refine ⟨r,?_⟩
    intro B
    apply Classical.byContradiction
    intro hx
    apply hm
    refine ⟨B,?_⟩
    rintro C hc ⟨i,j,hi,hj,hr,hf⟩
    exact hx ⟨_,_,by omega,by omega,hr,hf⟩
  obtain ⟨B,hb⟩ := Blink.union A (List.range P) he
  obtain ⟨i,j,hi,hj,hr⟩ := hh B
  exact hb ((f i j)%P) (List.mem_range.mpr (Nat.mod_lt _ hp)) B (Nat.le_refl _)
    ⟨_,_,hi,hj,hr,rfl⟩

def Escapes (s : State) (P r t : Nat) :=
  Unbounded fun i j => Split s P i j ∧ i%P=r ∧ j%P=t

theorem escaped (h : Stable s P) (hp : 0<P) (hf : Delta.ActiveFinite s)
    (hn : ¬∃ U v, HighwayFrom s U P v) :
    ∃ r t, r<P ∧ t<P ∧ Sink s P r ∧ Source s P t ∧ Escapes s P r t := by
  let R := fun i j => Split s P i j ∧ Sink s P (i%P) ∧ Source s P (j%P)
  have hu : Unbounded R := long_split h hp hf hn
  obtain ⟨r,hr⟩ := pigeon hp (fun i _ => i) hu
  obtain ⟨t,ht⟩ := pigeon hp (fun _ j => j) hr
  obtain ⟨i,j,_,_,⟨⟨_,hs,hd⟩,rfl⟩,rfl⟩ := ht 0
  refine ⟨_,_,Nat.mod_lt _ hp,Nat.mod_lt _ hp,hs,hd,?_⟩
  intro B
  obtain ⟨a,b,ha,hb,⟨⟨hh,_⟩,hm⟩,hk⟩ := ht B
  exact ⟨_,_,ha,hb,hh,hm,hk⟩

theorem Escapes.color (h : Escapes s P r t) {q : Nat} (hq : q∣P) (h4 : q∣4) :
    r%q=t%q := by
  obtain ⟨i,j,_,_,he,rfl,rfl⟩ := h 0
  rw [Nat.mod_mod_of_dvd _ hq,Nat.mod_mod_of_dvd _ hq,
    ←Nat.mod_mod_of_dvd i h4,←Nat.mod_mod_of_dvd j h4,Wall.clock he.same]

theorem Escapes.impossible (h : Escapes s P r t) :
    ¬∃ U v, HighwayFrom s U P v := by
  rintro ⟨U,v,he⟩
  obtain ⟨i,j,hi,_,hs,_⟩ := h U
  exact detect.mp (next (physical he)) ⟨_,_,hi,hs⟩

theorem obstruction (h : Stable s P) (hp : 0<P) (hf : FiniteSupport s.board) :
    (¬∃ U v, HighwayFrom s U P v) ↔
      ∃ r t, r<P ∧ t<P ∧ Sink s P r ∧ Source s P t ∧ Escapes s P r t := by
  constructor
  · exact escaped h hp (active hf)
  exact fun ⟨_,_,_,_,_,_,he⟩ => he.impossible

end LangtonsAnt.SignTrace.Grid.Local
