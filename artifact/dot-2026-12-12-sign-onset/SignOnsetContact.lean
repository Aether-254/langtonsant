import SignOnsetJoin

/-!
# Contact with a finite observation reference

The time L is zero if there is no reference-black query and
one past the last such query otherwise. It does not depend on
an arbitrary finite superset used to establish finite support.
-/

namespace LangtonsAnt.SignTrace.Onset

structure Clocks (s : State) (R : Board) (u a L p : Nat) (v : Point) : Prop where
  motion : Oblique.Clock.Fundamental s u p v
  observed : Primitive (signal R s) a p
  joined : Join (readColor s) (signal R s) L

variable {s : State} {R : Board} {u a L p i T P : Nat} {v : Point}

theorem white (R : Board) (s : State) (i : Nat) :
    readColor s i=signal R s i ↔ R (run s i).pos=false := by
  rw [signal]
  cases readColor s i <;> cases R (run s i).pos <;> decide

theorem cofinal (h : Oblique.Clock.Fundamental s u p v) (hf : FiniteSupport R) :
    ∃ N, Agree (readColor s) (signal R s) N := by
  obtain ⟨X,hx⟩ := hf
  have he : Repeats (signal plain s) u p := by
    rw [reads]
    exact base (physical h)
  obtain ⟨N,_,hn⟩ := tail he h.pos X
  refine ⟨N,?_⟩
  intro i hi
  rw [white]
  exact Bool.eq_false_iff.mpr (fun hb => hn i hi (hx _ hb))

theorem clocks (h : Oblique.Clock.Fundamental s u p v) (hf : FiniteSupport R) :
    ∃ a L, Clocks s R u a L p v := by
  obtain ⟨a,ha⟩ := observed h hf
  obtain ⟨L,hl⟩ := join_of (cofinal h hf)
  exact ⟨a,L,h,ha,hl⟩

theorem exists_clocks (h : HighwayFrom s T P v) (hp : 0<P) (hf : FiniteSupport R) :
    ∃ u a L p w, Clocks s R u a L p w := by
  obtain ⟨u,p,w,hw⟩ := Oblique.Clock.fundamental_of h hp
  obtain ⟨a,L,ha⟩ := clocks hw hf
  exact ⟨u,a,L,p,w,ha⟩

theorem determined {a' L' p' u' : Nat} {v' : Point}
    (h : Clocks s R u a L p v) (g : Clocks s R u' a' L' p' v') :
    u=u' ∧ a=a' ∧ L=L' ∧ p=p' ∧ v=v' := by
  obtain ⟨hu,hp,hv⟩ := h.motion.eq g.motion
  exact ⟨hu,(unique h.observed g.observed).1,
    Nat.le_antisymm (h.joined.first _ g.joined.after) (g.joined.first _ h.joined.after),
    hp,hv⟩

theorem contact (h : Clocks s R u a L p v) (hi : L≤i) :
    R (run s i).pos=false :=
  (white _ _ _).mp (h.joined.after _ hi)

theorem last (h : Clocks s R u a (i+1) p v) : R (run s i).pos=true := by
  cases hw : R (run s i).pos
  · exact (mismatch h.joined ((white _ _ _).mpr hw)).elim
  rfl

theorem absent (h : Clocks s R u a L p v) :
    L=0 ↔ ∀ j, R (run s j).pos=false := by
  constructor
  · intro hz j
    exact contact h (by omega)
  intro he
  have hh := h.joined.first 0 (fun j _ => (white _ _ _).mpr (he j))
  omega

theorem shape (h : Clocks s R u a L p v) : Fork u a L :=
  trichotomy (physical h.motion) h.observed h.joined

theorem comparison (h : Clocks s R u a L p v) :
    (L=0 → a=u) ∧ (L≠u → a=max u L) ∧ (0<L → L=u → a<u) := by
  have hs := shape h
  unfold Fork at hs
  omega

end LangtonsAnt.SignTrace.Onset
