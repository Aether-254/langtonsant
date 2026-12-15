import ChordInspect
import EntranceChecker

/-!
# The positive side: a finite repeating witness and an exact width check

Given a verified return, project only the preperiod and one block.
The finite width test uses the physical drift itself as an orthogonal
normal. Both coefficient orders and both signs are permitted.
-/
namespace LangtonsAnt.Oblique.Chord

def block (f : FiniteState) (T t P a b W : Nat) : Bool :=
  let ys := (List.range (t+P)).map (fun j => linear a b (f.run (T+j)).pos)
  if h : ys ≠ [] then decide (ys.max h≤ys.min h+W) else false

def offset (f : FiniteState) (t P : Nat) : Point :=
  subPoint (f.run (t+P)).pos (f.run t).pos

def positive (f : FiniteState) (T α β t P : Nat) : Bool :=
  let v := offset f t P
  decide (0<P ∧ ((0<v.1 ∧ v.2<0) ∨ (v.1<0 ∧ 0<v.2))) &&
    Footprint.check f t P v &&
    block f T t P v.2.natAbs v.1.natAbs (α*min v.2.natAbs v.1.natAbs/β)

def yes (f : FiniteState) (T α β t P : Nat) : Bool :=
  positive f T α β t P || positive (f.rotate .east) T α β t P

variable {s : State} {f : FiniteState} {T α β t P i a b W : Nat} {m n : Int}

theorem projected (hp : 0<P) (hh : HighwayFrom s t P (m,n))
    (hz : linear a b (m,n)=0) (hi : T≤i) :
    ∃ j, j<t+P ∧ linear a b (run s i).pos=linear a b (run s (T+j)).pos := by
  by_cases ht : i<T+t
  · exact ⟨i-T,by omega,by rw [show T+(i-T)=i by omega]⟩
  let z := i-(T+t)
  let j := t+z%P
  have hj : t≤T+j := by unfold j;omega
  have hh' : HighwayFrom s (T+j) P (m,n) := fun k hk => hh k (by omega)
  have he : T+j+P*(z/P)=i := by
    unfold j
    rw [Nat.add_assoc T, Nat.add_assoc t, Nat.mod_add_div]
    unfold z
    omega
  have h := linear_blocks hh' a b (z/P)
  rw [hz,Int.mul_zero,Int.add_zero,he] at h
  exact ⟨j,by have := Nat.mod_lt z hp;unfold j;omega,h⟩

theorem block_iff (hp : 0<P) (hh : HighwayFrom f.toState t P (m,n))
    (hz : linear a b (m,n)=0) :
    block f T t P a b W=true ↔ ∃ B, Tube f.toState T a b B W := by
  let ys := (List.range (t+P)).map (fun j => linear a b (f.run (T+j)).pos)
  have hm (x : Int) : x∈ys ↔ ∃ j, j<t+P ∧ linear a b (run f.toState (T+j)).pos=x := by
    simp only [ys,List.mem_map,List.mem_range,←FiniteState.toState_run]
    rfl
  have hn : ys≠[] := by
    have h := (hm _).mpr ⟨0,by omega,rfl⟩
    intro he
    rw [he] at h
    contradiction
  unfold block
  dsimp only
  rw [dite_eq_left hn,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨ys.min hn,?_⟩
    intro i hi
    obtain ⟨j,hj,he⟩ := projected hp hh hz hi
    rw [he]
    have hv := (hm _).mpr ⟨j,hj,rfl⟩
    exact ⟨List.min_le_of_mem hv,Int.le_trans (List.le_max_of_mem hv) h⟩
  · rintro ⟨B,hB⟩
    obtain ⟨j,hj,he⟩ := (hm _).mp (List.min_mem hn)
    obtain ⟨k,hk,hf⟩ := (hm _).mp (List.max_mem hn)
    have hl := (hB (T+j) (by omega)).1
    have hu := (hB (T+k) (by omega)).2
    change ys.max hn≤ys.min hn+W
    omega

theorem offset_eq (h : HighwayFrom f.toState t P (m,n)) : offset f t P=(m,n) := by
  have hh := (h t (Nat.le_refl _)).1
  rw [←FiniteState.toState_run,←FiniteState.toState_run] at hh
  change (f.run (t+P)).pos=((f.run t).pos.1+m,(f.run t).pos.2+n) at hh
  unfold offset
  rw [hh]
  apply Prod.ext <;> simp only [subPoint] <;> omega

theorem positive_iff (hβ : 0<β) :
    (∃ t P, positive f T α β t P=true) ↔ Exact f.toState T α β := by
  constructor
  · rintro ⟨t,P,h⟩
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,ho⟩,hc⟩,hw⟩ := h
    let m := (offset f t P).1
    let n := (offset f t P).2
    have hg : Opposite m n := ho
    have hs : HighwayFrom f.toState t P (m,n) := (Footprint.check_iff hp).mp hc
    obtain ⟨B,hB⟩ := (block_iff hp hs hg.normal).mp hw
    exact ⟨n.natAbs,m.natAbs,_,B,by unfold Opposite at hg;omega,by unfold Opposite at hg;omega,
      Nat.mul_div_le _ _,hB⟩
  · intro h
    have hd := h.prefixes.samples
    obtain ⟨t,P,m,n,hp,ho,_,_,hh,_⟩ := effective_tail (hd.cone hβ) f.finiteSupport
    refine ⟨t,P,?_⟩
    simp only [positive,offset_eq hh,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨hp,ho⟩,(Footprint.check_iff hp).mpr hh⟩,(block_iff hp hh ho.normal).mpr
      (hd.normal hβ ho hh)⟩

theorem yes_iff (hβ : 0<β) :
    (∃ t P, yes f T α β t P=true) ↔ Strip f.toState T α β := by
  rw [Strip,←FiniteState.toState_rotate,←positive_iff hβ,←positive_iff hβ]
  simp only [yes,Bool.or_eq_true]
  constructor
  · rintro ⟨t,P,h|h⟩
    · exact .inl ⟨t,P,h⟩
    · exact .inr ⟨t,P,h⟩
  · rintro (⟨t,P,h⟩|⟨t,P,h⟩)
    · exact ⟨t,P,.inl h⟩
    · exact ⟨t,P,.inr h⟩

#print axioms block_iff
#print axioms positive_iff
#print axioms yes_iff
end LangtonsAnt.Oblique.Chord

/-!
# Dovetailing two finite tests gives a total algorithm

A positive answer includes a verified start time and period.
A negative answer includes three indices at or after the requested
starting time. A proof of eventual success is erased by code generation:
the search examines successive finite stages, not a chosen bound.
-/
namespace LangtonsAnt.Oblique.Chord

inductive Answer where
  | accepts (t P : Nat)
  | rejects (i j k : Nat)
  deriving Repr, DecidableEq

def Answer.verdict : Answer → Bool
  | .accepts _ _ => true
  | .rejects _ _ _ => false

def verify (f : FiniteState) (T α β : Nat) : Answer → Bool
  | .accepts t P => yes f T α β t P
  | .rejects i j k => decide (T≤i ∧ T≤j ∧ T≤k) &&
      !anyTest α β (f.run i).pos (f.run j).pos (f.run k).pos

/-- At stage n, all positive candidates with t+P=n+1 and all
negative candidates with i+j+k=3T+n. -/
def stage (T n : Nat) : List Answer :=
  (List.range (n+1)).map (fun t => .accepts t (n+1-t)) ++
  (List.range (n+1)).flatMap fun i =>
    (List.range (n-i+1)).map (fun j => .rejects (T+i) (T+j) (T+(n-i-j)))

def probe (f : FiniteState) (T α β n : Nat) : Option Answer :=
  (stage T n).find? (verify f T α β)

variable {f : FiniteState} {T α β t P i j k n : Nat} {a : Answer}

theorem verify_sound (hβ : 0<β) (h : verify f T α β a=true) :
    a.verdict=true ↔ Strip f.toState T α β := by
  cases a with
  | accepts t P =>
    exact ⟨fun _ => (yes_iff hβ).mp ⟨t,P,h⟩, fun _ => rfl⟩
  | rejects i j k =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    have hn : ¬Strip f.toState T α β := by
      apply (any_obstruction hβ f.finiteSupport).mpr
      refine ⟨i,j,k,h.1.1,h.1.2.1,h.1.2.2,?_⟩
      rw [←FiniteState.toState_run,←FiniteState.toState_run,←FiniteState.toState_run]
      exact h.2
    exact ⟨fun h => by contradiction,fun h => (hn h).elim⟩

theorem probed (h : probe f T α β n = some a) : verify f T α β a=true :=
  List.find?_some h

theorem stage_accepts (hp : 0<P) : Answer.accepts t P ∈ stage T (t+P-1) := by
  apply List.mem_append.mpr
  exact .inl (List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),by
    rw [show t+P-1+1-t=P by omega]⟩)

theorem stage_rejects (hi : T≤i) (hj : T≤j) (hk : T≤k) :
    Answer.rejects i j k ∈ stage T (i-T+(j-T)+(k-T)) := by
  let n := i-T+(j-T)+(k-T)
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨i-T,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨j-T,List.mem_range.mpr (by omega),?_⟩⟩
  change Answer.rejects (T+(i-T)) (T+(j-T)) (T+(n-(i-T)-(j-T))) = _
  rw [show T+(n-(i-T)-(j-T))=k by unfold n;omega,
    show T+(i-T)=i by omega,show T+(j-T)=j by omega]

theorem eventually (f : FiniteState) (T α β : Nat) (hβ : 0<β) :
    ∃ n, (probe f T α β n).isSome=true := by
  by_cases hs : Strip f.toState T α β
  · obtain ⟨t,P,h⟩ := (yes_iff hβ).mpr hs
    have hp : 0<P := by
      simp only [yes,positive,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.elim (fun h => h.1.1.1) (fun h => h.1.1.1)
    exact ⟨_,List.find?_isSome.mpr ⟨.accepts t P,stage_accepts hp,h⟩⟩
  · obtain ⟨i,j,k,hi,hj,hk,h⟩ := (any_obstruction hβ f.finiteSupport).mp hs
    refine ⟨_,List.find?_isSome.mpr ⟨.rejects i j k,stage_rejects hi hj hk,?_⟩⟩
    rw [←FiniteState.toState_run,←FiniteState.toState_run,←FiniteState.toState_run] at h
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    exact ⟨⟨hi,hj,hk⟩,h⟩

private def seek (p : Nat → Bool) (h : ∃ n, p n=true) (i : Nat)
    (hi : i≤Classical.choose h) : {j : Nat // p j=true} :=
  if e : p i=true then ⟨i,e⟩
  else seek p h (i+1) (by
    have hn : i≠Classical.choose h := fun he => e (he.symm ▸ Classical.choose_spec h)
    omega)
termination_by Classical.choose h - i
decreasing_by
  have hn : i≠Classical.choose h := fun he => e (he.symm ▸ Classical.choose_spec h)
  omega

def solve (f : FiniteState) (T α β : Nat) (hβ : 0<β) : Answer :=
  let n := seek (fun j => (probe f T α β j).isSome) (eventually f T α β hβ) 0 (Nat.zero_le _)
  (probe f T α β n.val).get n.property

theorem verified (f : FiniteState) (T α β : Nat) (hβ : 0<β) :
    verify f T α β (solve f T α β hβ)=true := by
  let n := seek (fun j => (probe f T α β j).isSome) (eventually f T α β hβ) 0 (Nat.zero_le _)
  exact probed (n:=n.val) (Option.some_get n.property).symm

theorem solve_iff (f : FiniteState) (T α β : Nat) (hβ : 0<β) :
    (solve f T α β hβ).verdict=true ↔ Strip f.toState T α β :=
  verify_sound hβ (verified f T α β hβ)

#print axioms verify_sound
#print axioms probed
#print axioms eventually
#print axioms verified
#print axioms solve_iff
end LangtonsAnt.Oblique.Chord
