import SignBlinkLoss

/-!
# Counting losses and recovering a truly forward tail

Each loss i<j is identified by i mod P and gap j−i. The latter is
a positive multiple of four bounded by W. Thus at most P⌊W/4⌋
losses are possible, over the *entire* suffix. No effective bound
on their absolute times follows merely from their count.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

def Label (P : Nat) (x : Nat × Nat) := (x.1%P,(x.2-x.1)/4-1)

def labels (P W : Nat) :=
  (List.range P).flatMap fun i => (List.range (W/4)).map fun j => (i,j)

def Log (s : State) (T P : Nat) (L : List (Nat × Nat)) :=
  ∀ i j, (i,j)∈L ↔ Loss s T P i j

variable {s : State} {T P W i j a b V : Nat} {L : List (Nat × Nat)}

theorem size (P W : Nat) : (labels P W).length=P*(W/4) := by
  have len (L : List Nat) : (L.flatMap fun i =>
      (List.range (W/4)).map fun j => (i,j)).length=L.length*(W/4) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [labels,len,List.length_range]

theorem enough (h : NoPulse s T P) (hl : Loss s T P i j) (hr : Loss s T P a b)
    (he : Label P (i,j)=Label P (a,b)) : (i,j)=(a,b) := by
  simp only [Label,Prod.mk.injEq] at he ⊢
  have ha := Wall.clock hl.yes
  have hb := Wall.clock hr.yes
  have hh := hl.order
  have hg := hr.order
  exact unique h hl hr he.1 (by omega)

theorem losses (h : NoPulse s T P) (hp : 0<P) (hw : Width s T P W) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length≤P*(W/4) ∧ Log s T P L := by
  obtain ⟨L,hn,hl,he⟩ := roster (fun x : Nat × Nat => Loss s T P x.1 x.2)
    (Label P) (labels P W) (by
      rintro ⟨i,j⟩ ⟨a,b⟩ hl hr e
      exact enough h hl hr e)
  rw [size] at hl
  refine ⟨L,hn,hl,?_⟩
  intro i j
  rw [he]
  refine ⟨And.left,fun hl => ⟨hl,?_⟩⟩
  have hx := Wall.clock hl.yes
  have hu := hl.order
  have hh := bounded h hp hw hl
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt i hp),
    List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩⟩
  dsimp only
  omega

theorem settle (hr : Log s T P L) (hv : T≤V) :
    Forward s V P ↔ start T L≤V := by
  constructor
  · intro h
    apply cutoff.mpr
    refine ⟨hv,?_⟩
    rintro ⟨i,j⟩ hm
    have hl := (hr i j).mp hm
    have ho := hl.order
    change i<V
    exact Nat.lt_of_not_le (fun hi => hl.no (h _ _ hi (by omega) hl.yes))
  intro hc
  have he (i j : Nat) (hi : V≤i) (hj : i<j) (hh : Meets s i j) :
      Meets s (i+P) (j+P) := by
    apply Classical.byContradiction
    intro hn
    have hl := (hr i j).mpr ⟨by omega,hj,hh,hn⟩
    have : i<V := (cutoff.mp hc).2 _ hl
    omega
  intro i j hi hj hm
  by_cases hl : i<j
  · exact he _ _ hi hl hm
  by_cases hr : j<i
  · exact Eq.symm (he _ _ hj hr hm.symm)
  rw [show i=j by omega]

end LangtonsAnt.SignTrace.Grid.Blink
