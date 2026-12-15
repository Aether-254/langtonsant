import ChordOrbit
import BoundedMemory

/-!
# One canonical profile for every start time and every width

A validated positive-period return with arbitrary drift suffices.
The denominator is the smaller absolute component of the drift;
zero denominator denotes an axial orbit, which fits no bounded
strip with both coefficients nonzero.
-/
namespace LangtonsAnt.Oblique.Chord

structure Profile where
  scale : Nat
  values : Track
  deriving Repr

def Profile.cost (c : Profile) (T : Nat) : Nat := (c.values.get T).span

def Profile.passes (c : Profile) (T α β : Nat) : Prop :=
  0<c.scale ∧ β * c.cost T ≤ α * c.scale

def profile (f : FiniteState) (t P : Nat) (v : Point) : Profile :=
  let m := v.1
  let n := v.2
  let c := min n.natAbs m.natAbs
  if (0<m ∧ n<0) ∨ (m<0 ∧ 0<n) then
    ⟨c,trace f n.natAbs m.natAbs t P⟩
  else
    ⟨c,trace (f.rotate .east) m.natAbs n.natAbs t P⟩

variable {f : FiniteState} {s : State} {t P T α β : Nat} {m n : Int} {v : Point}

theorem profile_scale (f : FiniteState) (t P : Nat) (v : Point) :
    (profile f t P v).scale = min v.2.natAbs v.1.natAbs := by
  unfold profile
  dsimp only
  split <;> rfl

theorem profile_stable (h : t≤T) (f : FiniteState) (P : Nat) (v : Point) :
    (profile f t P v).cost T = (profile f t P v).cost t := by
  unfold profile Profile.cost
  dsimp only
  split <;> exact congrArg Band.span (trace_stable h _ _ _ _)

private theorem axial_exact (hh : HighwayFrom s t P (m,n)) (hp : 0<P)
    (h : Exact s T α β) : m≠0 ∧ n≠0 := by
  obtain ⟨a,b,W,B,ha,hb,_,ht⟩ := h
  have he := ht.tangent hh
  change (a:Int)*m+(b:Int)*n=0 at he
  have hne := hh.drift_ne_zero hp
  constructor
  · intro hm
    rw [hm,Int.mul_zero,Int.zero_add] at he
    have hn := (Int.mul_eq_zero.mp he).resolve_left (by omega)
    exact hne (Prod.ext hm hn)
  · intro hn
    rw [hn,Int.mul_zero,Int.add_zero] at he
    have hm := (Int.mul_eq_zero.mp he).resolve_left (by omega)
    exact hne (Prod.ext hm hn)

theorem Strip.nonaxial (h : Strip s T α β) (hh : HighwayFrom s t P (m,n)) (hp : 0<P) :
    m≠0 ∧ n≠0 := by
  rcases h with h|h
  · exact axial_exact hh hp h
  · have hr : HighwayFrom (rotateState .east s) t P (n,-m) := hh.rotate .east
    obtain ⟨hn,hm⟩ := axial_exact hr hp h
    omega

private theorem price_iff (hβ : 0<β) (hp : 0<P)
    (hh : HighwayFrom f.toState t P (m,n)) (ho : Opposite m n) :
    Free f.toState T α β ↔
      β * ((trace f n.natAbs m.natAbs t P).get T).span ≤ α * min n.natAbs m.natAbs := by
  rw [Nat.mul_comm β,←Nat.le_div_iff_mul_le hβ,←trace_span hp hh ho.normal]
  constructor
  · intro h
    exact (h.allowed hβ ho hh).prefixes.samples.normal hβ ho hh
  · rintro ⟨B,hB⟩
    apply (free_iff hβ f.finiteSupport).mpr
    exact .inl ⟨n.natAbs,m.natAbs,_,B,by unfold Opposite at ho;omega,
      by unfold Opposite at ho;omega,Nat.mul_div_le _ _,hB⟩

private theorem rotated_iff (hβ : 0<β) (hh : HighwayFrom f.toState t P (m,n))
    (ho : Opposite n (-m)) : Strip f.toState T α β ↔
      Free (f.rotate .east).toState T α β := by
  rw [FiniteState.toState_rotate]
  constructor
  · intro h
    exact ((free_iff hβ f.finiteSupport).mpr h).rotate
  · intro h
    exact .inr (h.allowed hβ ho (hh.rotate .east))

theorem profile_iff (hβ : 0<β) (hp : 0<P) (hh : HighwayFrom f.toState t P v) :
    Strip f.toState T α β ↔ (profile f t P v).passes T α β := by
  obtain ⟨m,n⟩ := v
  unfold Profile.passes
  rw [profile_scale]
  by_cases hs : 0 < min n.natAbs m.natAbs
  · rw [and_iff_right hs]
    unfold Profile.cost profile
    dsimp only
    split
    next ho =>
      rw [←free_iff hβ f.finiteSupport]
      exact price_iff hβ hp hh ho
    next ho =>
      have hr : HighwayFrom (f.rotate .east).toState t P (n,-m) := by
        rw [FiniteState.toState_rotate];exact hh.rotate .east
      have h₀ : Opposite n (-m) := by unfold Opposite;omega
      rw [rotated_iff hβ hh h₀,price_iff hβ hp hr h₀,Int.natAbs_neg,Nat.min_comm]
  · constructor
    · intro h
      obtain ⟨hm,hn⟩ := h.nonaxial hh hp
      omega
    · intro h;exact (hs h.1).elim

theorem profile_checked (hβ : 0<β) (hp : 0<P) (hc : Footprint.check f t P v=true) :
    Strip f.toState T α β ↔ (profile f t P v).passes T α β :=
  profile_iff hβ hp (Footprint.check_any.mp hc)

#print axioms profile_stable
#print axioms Strip.nonaxial
#print axioms profile_iff
#print axioms profile_checked
end LangtonsAnt.Oblique.Chord
