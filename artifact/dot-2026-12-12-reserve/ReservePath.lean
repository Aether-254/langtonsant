import ReserveCount

/-!
# Exact support spectra without choosing a pose

Matching the read stream transports any finite collection of
omitted sites along a rigid motion. The precise minimum cost of
the tape, not the stated support of an arbitrary representative,
is the offset in the exact-count formula.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger Fuse
set_option maxHeartbeats 0
variable {s t : State} {C d k : Nat}

theorem transport (e : readColor s=readColor t) (h : Room s k) : Room t k := by
  obtain ⟨r,v,a,b⟩ := align s t
  let g := translate v (rotateState r s)
  let act := fun p => addPoint v (rotatePoint r p)
  have inj : ∀ {x y}, act x=act y → x=y := by
    intro x y w
    have z : rotatePoint r x=rotatePoint r y := by
      have e₁ : v.1+(rotatePoint r x).1=v.1+(rotatePoint r y).1 := congrArg Prod.fst w
      have e₂ : v.2+(rotatePoint r x).2=v.2+(rotatePoint r y).2 := congrArg Prod.snd w
      exact Prod.ext (Int.add_left_cancel e₁) (Int.add_left_cancel e₂)
    simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation r)) z
  have path (i : Nat) : act (run s i).pos=(run t i).pos := by
    have w : Same g t i := by
      intro j _
      rw [show g=translate v (rotateState r s) from rfl,translate_readColor,rotate_readColor,e]
    have y := (route a b w).1
    rw [translate_run,rotate_run] at y
    exact y
  obtain ⟨ps,u,w,l⟩ := h
  refine ⟨ps.map act,u.map act (fun _ _ b a => b (inj a)),by simp [w],?_⟩
  intro p m
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
  exact fun i a => l q n i (inj ((path i).trans a))

theorem intrinsic (e : readColor s=readColor t) : Room s k ↔ Room t k :=
  ⟨transport e,transport e.symm⟩

theorem spectrum (h : Minimal d (readColor s)) :
    Exact (d+k) (readColor s) ↔ Room s k := by
  obtain ⟨f,a,u,v,r,n,t⟩ := min_present h
  have b := exact_iff (k:=k) a t u
  rw [v,r] at b
  exact b.trans (intrinsic (s:=f.toState) r)

theorem interval (h : Minimal d (readColor s)) :
    Exact C (readColor s) ↔ d≤C ∧ Room s (C-d) := by
  constructor
  · intro a
    have e : Cap C (readColor s) := by
      obtain ⟨f,_,_,u,w⟩ := a
      exact ⟨f,Nat.le_of_eq u,w⟩
    have l := Nat.le_of_not_lt (fun m => h.2 C m e)
    exact ⟨l,(spectrum h).mp (by rwa [Nat.add_sub_cancel' l])⟩
  rintro ⟨l,w⟩
  have z := (spectrum h).mpr w
  rwa [Nat.add_sub_cancel' l] at z

theorem above (h : Minimal d (readColor s)) :
    (∀ C, d≤C → Exact C (readColor s)) ↔ Infinite s := by
  rw [all_sizes]
  constructor
  · exact fun q k => (spectrum h).mp (q _ (Nat.le_add_right _ _))
  exact fun q _ l => (interval h).mpr ⟨l,q _⟩

#print axioms transport
#print axioms intrinsic
#print axioms spectrum
#print axioms interval
#print axioms above
end LangtonsAnt.Pigment.Reserve
