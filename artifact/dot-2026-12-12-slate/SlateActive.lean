import SlateCode

/-!
# Each surviving row records the final discovery of initial ink

The cost of a complete tape row is minimal and every other
realization at that budget shares its whole future, not merely the
finite sample checked here.
-/
namespace LangtonsAnt.Pigment.Slate
open Strata Ledger Scribe
set_option maxHeartbeats 0
variable {n d : Nat} {x : Stream} {xs : List Bool}

structure Last (x : Stream) (n d : Nat) : Prop where
  cap : Cap (d+1) x
  before : price x n=d
  full : price x (n+1)=d+1

theorem paid (f : FiniteState) (n : Nat) :
    price (trace f) n=(code f.toState n).count true :=
  (realized f n).trans (spent _ _).symm

theorem Last.minimal (h : Last x n d) : Minimal (d+1) x :=
  isolated_minimal.mp (isolate h.cap (Nat.le_of_eq h.full.symm))

theorem Last.frozen (h : Last x n d) : trace (model (word x (n+1)))=x :=
  (lock_all (by_prefix.mp h.cap _) (Nat.le_of_eq h.full.symm) h.cap (.refl _ _)).symm

theorem complete (h : Last x n d) : word x (n+1)∈layer n d := by
  obtain ⟨f,_,rfl⟩ := h.cap
  have e : decide (online f.toState n ≠ readColor f.toState n)=true := by
    have a := h.before
    have b := h.full
    rw [paid] at a
    rw [paid,code] at b
    cases w : decide (online f.toState n≠readColor f.toState n)
    · simp [w,a] at b
    rfl
  have u : code f.toState n∈Tiles.fixed n d :=
    Tiles.occurs.mpr ⟨extent _ _,(paid _ _).symm.trans h.before⟩
  have b : code f.toState (n+1)=true::code f.toState n := by rw [code,e]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,u,?_⟩,?_⟩
  · change emit (true::code f.toState n) = tape f.toState (n+1)
    rw [←b,replay]
  exact (List.mem_filter.mp (by_prefix.mp h.cap (n+1))).2

theorem sound (h : xs∈layer n d) :
    Last (trace (model xs)) n d ∧ word (trace (model xs)) (n+1)=xs := by
  obtain ⟨p,w,u,a,b⟩ := member h
  let f := model xs
  have z : xs.length=n+1 := by rw [←a,width,List.length_cons,w]
  unfold Gloss.legal at b
  rw [beq_iff_eq,z] at b
  have t : word (trace f) (n+1)=xs := b
  have r : code f.toState (n+1)=true::p :=
    inject ((replay _ _).trans (b.trans a.symm))
  have c : price (trace f) (n+1)=d+1 := by rw [paid,r];simp [u]
  have g : price (trace f) n=d := by
    rw [code] at r
    rw [paid,(List.cons.inj r).2,u]
  have y : f.black.length=d+1 := by
    unfold price board at c
    rw [t] at c
    exact c
  exact ⟨⟨⟨f,Nat.le_of_eq y,rfl⟩,g,c⟩,t⟩

theorem codes :
    Last x n d ↔ ∃ xs∈layer n d, trace (model xs)=x := by
  constructor
  · exact fun h => ⟨_,complete h,h.frozen⟩
  rintro ⟨_,m,rfl⟩
  exact (sound m).1

#print axioms Last.minimal
#print axioms Last.frozen
#print axioms complete
#print axioms sound
#print axioms codes
end LangtonsAnt.Pigment.Slate
