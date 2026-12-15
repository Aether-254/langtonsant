import RippleForecast
import PeriodicGrowthResidue

/-!
# Counting full translation classes from the first-visit volume

Do not confuse the range increment, which counts all occupied
classes of the physical drift, with the increase of black-site mass,
which counts only odd classes. The phase origin need not be north.
-/
namespace LangtonsAnt.Ripple.Fibre

variable {a : State} {v : Point} {P K T i : Nat}

theorem block_fresh (h : HighwayFrom a 0 P v) (hp : 0<P)
    (hK : 2*P≤K) (hi : i<P) :
    Fresh a (P*K+i) ↔ Drift.stableRank P (readColor a) i=0 := by
  have hc : HighwayFrom (canonical a) 0 P (rotatePoint (inverseRotation a.dir) v) :=
    (h.translate (negPoint a.pos)).rotate (inverseRotation a.dir)
  have he : readColor (canonical a)=readColor a := funext (normalize_readColor a.dir a.pos a)
  rw [exact_fresh he.symm,←he]
  have iff0 := hc.visits_phase_iff (canonical_pos _) (canonical_dir _) hp hK hi
  rw [Drift.stableRank,List.length_eq_zero_iff]
  constructor
  · intro hf
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨n,hn,heq,_⟩ := (iff0 j).mpr hj
    exact hf n hn heq
  · intro hem j hj heq
    have := (iff0 (j%P)).mp ⟨j,hj,heq,rfl⟩
    simp only [hem,List.not_mem_nil] at this

theorem volume_filter (i d : Nat) (f : Nat → Bool)
    (h : ∀ j, j<d → (Fresh a (i+j) ↔ f j=true)) :
    volume a (i+d)=volume a i+((List.range d).filter f).length := by
  induction d with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := h n (by omega)
    rw [show i+n.succ=i+n+1 by omega,List.range_succ,List.filter_append,List.length_append]
    by_cases hj : Fresh a (i+n)
    · rw [(counted _ _).mpr hj,h₁]
      simp [h₂.mp hj,Nat.add_assoc]
    · rw [(retained _ _).mpr hj,h₁]
      simp [mt h₂.mpr hj]

theorem block_gain (h : HighwayFrom a 0 P v) (hp : 0<P) (hK : 2*P≤K) :
    volume a (P*K+P)=volume a (P*K)+(rankZeroReps P (readColor a)).length := by
  apply volume_filter
  intro i hi
  simpa only [decide_eq_true_eq] using block_fresh h hp hK hi

theorem class_count (h : HighwayFrom a 0 P v) (hp : 0<P) :
    Grows (volume a) P K ↔ (rankZeroReps P (readColor a)).length=K := by
  have fix {L : Nat} (hg : Grows (volume a) P L) :
      (rankZeroReps P (readColor a)).length=L := by
    obtain ⟨N,hN⟩ := hg
    have he := block_gain h hp (K:=2*P+N) (by omega)
    have hl := Nat.le_mul_of_pos_left (2*P+N) hp
    rw [hN _ (by omega)] at he
    exact (Nat.add_left_cancel he).symm
  refine ⟨fix,fun he => ?_⟩
  obtain ⟨L,hL⟩ := translated (U:=0) (fun _ hn => h.reads_periodic hn)
  rw [←he,fix hL]
  exact hL

theorem onset (h : HighwayFrom a T P v) : HighwayFrom (run a T) 0 P v := by
  intro n _
  simp only [←run_add,←Nat.add_assoc]
  exact h (T+n) (by omega)

theorem occupied (h : HighwayFrom a T P v) (hp : 0<P) :
    Grows (volume a) P K ↔ (rankZeroReps P (readColor (run a T))).length=K :=
  (tail_invariant (a:=a) (U:=T) (b:=run a T) (V:=0) rfl).trans (class_count (onset h) hp)

theorem Profile.occupied_classes {U : Nat} (h : Profile a U) (hr : HighwayFrom a T P v)
    (hp : 0<P) : ∃ k, 0<k ∧ P=104*k ∧
      (rankZeroReps P (readColor (run a T))).length=22*k := by
  obtain ⟨k,he⟩ := h.physical hr
  exact ⟨k,by omega,he,(occupied hr hp).mp (h.growth.mpr ⟨k,he,rfl⟩)⟩

end LangtonsAnt.Ripple.Fibre
