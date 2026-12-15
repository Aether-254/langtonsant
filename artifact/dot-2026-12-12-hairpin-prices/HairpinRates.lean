import HairpinScreen

/-!
# Mandatory dots for a shortest hairpin

For each residual ordered pair (forward endpoint phase, reversed
endpoint phase), display a normalized finite witness. The dot list
contains two central cells and the two finite masks. A half-turn
swaps the endpoints and interchanges the ordered phases.
-/
namespace LangtonsAnt.Bilateral.Hairpin
open TimeReversal Onset Onset.Cost Plate

def shift : Point := (-1,-2)
def foot : Point := (-1,-1)
def gate : Point := (0,-1)
def low (i : Nat) := (film i .south).map (addPoint shift)
def stock (i j : Nat) := foot::(fore j ++ low i)
def dots (i j : Nat) := (0,0)::stock i j
def seed (i j : Nat) : FiniteState := ⟨dots i j,(0,0),.west⟩

def cost : Nat → Nat → Nat × Nat
  | 7,49 => (36,7)
  | 7,67 => (35,6)
  | 49,7 => (36,8)
  | 49,97 => (35,8)
  | 67,7 => (35,7)
  | 67,97 => (34,7)
  | 97,49 => (35,7)
  | 97,67 => (34,7)
  | _,_ => (0,0)

def Valid (i j : Nat) :=
  i<104 ∧ j<104 ∧ (j,i) ∈ exceptions ∧
  wind i .south=wind j .north ∧ weight (wind j .north)=0 ∧
  certifiedColor j=false ∧
  (∀ k : Fin 104, -1≤weight (project j .north (dial k.val))) ∧
  (∀ p ∈ low i, weight p≤ -3) ∧
  (dots i j).Nodup ∧ Exact (dots i j) (0,0) (cost i j).1 (cost i j).2

instance (i j : Nat) : Decidable (Valid i j) := by unfold Valid;infer_instance

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem prices : exceptions.length=8 ∧ exceptions.Nodup ∧
    ∀ t ∈ exceptions, Valid t.1 t.2 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem reflections : ∀ t ∈ exceptions,
    Same (reverseF ((seed t.1 t.2).run 3)) (((seed t.2 t.1).rotate .south).translate shift) := by
  decide +kernel

variable {i j : Nat}

theorem valid (h : (i,j) ∈ exceptions) : Valid i j := prices.2.2 _ h

theorem rate (h : (i,j) ∈ exceptions) :
    (dots i j).Nodup ∧ Exact (dots i j) (0,0) (cost i j).1 (cost i j).2 :=
  (valid h).2.2.2.2.2.2.2.2

theorem swapped (h : (i,j) ∈ exceptions) : (j,i) ∈ exceptions :=
  (valid h).2.2.1

theorem low_bound (h : (i,j) ∈ exceptions) (p : Point) (hp : p ∈ low i) :
    weight p≤ -3 := (valid h).2.2.2.2.2.2.2.1 p hp

theorem active_bound (h : (i,j) ∈ exceptions) {p : Point} (hp : live j .north p) :
    -1≤weight p := by
  have hv := valid h
  obtain ⟨k,hk⟩ := live_digit hv.2.2.2.2.1 hp
  rw [hk]
  exact hv.2.2.2.2.2.2.1 k

theorem reflected (h : (i,j) ∈ exceptions) :
    returning (seed i j).toState 3=pose .south shift (seed j i).toState := by
  have he := LangtonsAnt.Bilateral.same_state (reflections _ h)
  change (reverseF ((seed i j).run 3)).toState=
    (((seed j i).rotate .south).translate shift).toState at he
  rw [reverseF_correct,FiniteState.toState_run,FiniteState.toState_translate,
    FiniteState.toState_rotate] at he
  exact he

end LangtonsAnt.Bilateral.Hairpin
