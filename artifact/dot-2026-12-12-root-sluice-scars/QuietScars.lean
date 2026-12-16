import QuietActive

/-!
# A conditional, permanent supply of distinct black sites

Assume a scar exists for every finite seed. Restart after any
given transition, retaining the whole board. Successive scars
found this way are distinct because earlier scar sites cannot
be queried again. The same chosen sites persist at every later
snapshot, not just at a sequence of selected times.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Scars
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)

def Frequent (s : State) := ∀ t, ∃ j≥t, Scar s j

def Placed (s : State) (A T : Nat) (p : Point) :=
  ∃ j, A≤j ∧ j<T ∧ Scar s j ∧ (run s j).pos=p

def Stock (s : State) (A K : Nat) :=
  ∃ T≥A, ∃ ps : List Point, ps.Nodup ∧ ps.length=K ∧
    (∀ p∈ps, Placed s A T p) ∧
    (∀ n≥T, ∀ p∈ps, (run s n).board p=true ∧ (run s n).pos≠p)

def Growth (s : State) :=
  ∀ K, ∃ T, ∀ n≥T, ∀ xs : List Point,
    (∀ p, (run s n).board p=true → p∈xs) → K≤xs.length

variable {s : State} {t j A K T : Nat}

theorem shift : Scar (run s t) j ↔ Scar s (t+j) := by
  rw [Scar,Scar,Exact.shifted]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro k hk he
    have ht := h.2 (k-t) (by omega)
    rw [←run_add,←run_add,Nat.add_sub_of_le (by omega : t≤k)] at ht
    exact ht he
  · exact fun h => ⟨h.1,fun k hk => by
      rw [←run_add,←run_add]
      exact h.2 _ (by omega)⟩

theorem frequent (h : Permanent) (hs : FiniteSupport s.board) : Frequent s := by
  intro t
  obtain ⟨j,hj⟩ := h _ (finiteSupport_run _ hs t)
  exact ⟨t+j,by omega,shift.mp hj⟩

theorem inventory (h : Frequent s) (A K : Nat) :
    ∃ T≥A, ∃ ps : List Point, ps.Nodup ∧ ps.length=K ∧ ∀ p∈ps, Placed s A T p := by
  induction K with
  | zero => exact ⟨A,Nat.le_refl _,[],by simp⟩
  | succ K ih =>
    obtain ⟨T,ht,ps,hd,hl,hp⟩ := ih
    obtain ⟨j,hj,hc⟩ := h T
    have fresh : (run s j).pos∉ps := by
      intro he
      obtain ⟨i,_,hi,hs,eq⟩ := hp _ he
      exact hs.2 j (by omega) eq.symm
    refine ⟨j+1,by omega,(run s j).pos::ps,List.nodup_cons.mpr ⟨fresh,hd⟩,
      by rw [List.length_cons,hl],?_⟩
    intro p he
    rcases List.mem_cons.mp he with rfl|hm
    · exact ⟨j,by omega,by omega,hc,rfl⟩
    obtain ⟨i,hi,hu,hs,eq⟩ := hp p hm
    exact ⟨i,hi,by omega,hs,eq⟩

theorem stock (h : Frequent s) (A K : Nat) : Stock s A K := by
  obtain ⟨T,ht,ps,hd,hl,hp⟩ := inventory h A K
  refine ⟨T,ht,ps,hd,hl,hp,?_⟩
  intro n hn p hm
  obtain ⟨i,_,hi,hc,rfl⟩ := hp p hm
  exact ⟨retained hc (by omega),hc.2 _ (by omega)⟩

theorem supply : Law ↔
    ∀ s : State, FiniteSupport s.board → ∀ A K, Stock s A K := by
  constructor
  · exact fun h _ hs => stock (frequent (global.mp h) hs)
  · intro h
    apply global.mpr
    intro s hs
    obtain ⟨T,_,ps,_,hl,hp,_⟩ := h s hs 0 1
    obtain ⟨p,hm⟩ := List.exists_mem_of_ne_nil ps (List.length_pos_iff.mp (by omega))
    obtain ⟨j,_,_,hj,_⟩ := hp p hm
    exact ⟨j,hj⟩

theorem grows (h : Frequent s) : Growth s := by
  intro K
  obtain ⟨T,_,ps,hd,hl,_,hb⟩ := stock h 0 K
  refine ⟨T,?_⟩
  intro n hn xs hx
  rw [←hl]
  exact hd.length_le_of_subset (fun {p} hp => hx p (hb n hn p hp).1)

theorem black (h : Law) (hs : FiniteSupport s.board) : Growth s :=
  grows (frequent (global.mp h) hs)

theorem finite_black (h : Law) (f : FiniteState) (K : Nat) :
    ∃ T, ∀ n≥T, K≤(f.run n).black.length := by
  obtain ⟨T,ht⟩ := black h f.finiteSupport K
  refine ⟨T,?_⟩
  intro n hn
  apply ht n hn
  intro p hp
  rw [←f.toState_run] at hp
  exact of_decide_eq_true hp

theorem obstruction (hs : FiniteSupport s.board) (hn : ¬Growth s) :
    ∃ a, ∃ x∈tree a, (¬∃ j, Scar (model x).toState j) ∧
      ∀ b≥a, ¬Bounded b ∧ Long (model x).toState b := by
  have hu : ¬Law := fun h => hn (black h hs)
  have he : ∃ a, ¬Bounded a := by
    apply Classical.byContradiction
    intro hf
    exact hu (fun a => Classical.byContradiction (fun hh => hf ⟨a,hh⟩))
  obtain ⟨a,ha⟩ := he
  obtain ⟨x,hx,hc,_⟩ := (failure a).mp ha
  refine ⟨a,x,hx,hc,?_⟩
  intro b hb
  have hl := survives ((Exact.model_initial hx).2.2.1.mono hb) hc
  exact ⟨divergent hl,hl⟩

end LangtonsAnt.BlackCountBound.Sluice.Scars
