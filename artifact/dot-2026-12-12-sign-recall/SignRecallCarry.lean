import SignRecallWindow

/-!
# Site thresholds, and discarding the initial portion

All bounds on i are bounds on the earlier occurrence. To turn one
such bound into one on the later occurrence, discard all immediate
successors of the finitely many indices below it, not all later visits
to those symbols.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

variable {α : Type} {f : Nat → α} {s : State} {P T U B W d e i j k n r : Nat}

theorem Kept.all (h : Kept f P n T) (hi : T≤i) (ho : i≤j) (hd : j-i<n)
    (he : f i=f j) : f (i+P)=f (j+P) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hh : i=j
    · rw [hh]
    have hs : Seen f j (j-i) := ⟨i,by omega,Nat.le_refl _,he⟩
    obtain ⟨k,hk,hg⟩ := hs.prev
    have hl := hk.order
    exact (ih k hl (by omega) (by omega) (he.trans hk.same.symm)).trans
      (h k j (by omega) (by omega) hk)

theorem site_local : Stable s P ↔ Thresholds (Edge.node s) P := by
  constructor
  · intro h d
    obtain ⟨T,ht⟩ := (edge_local.mp h) d
    refine ⟨T+d+1,?_⟩
    intro j hj
    rw [adjacent (by omega : d<j),adjacent (by omega : d<j+P),
      show j+P-1=j-1+P by omega,ht (j-1) (by omega),ht j (by omega)]
  intro h
  apply Local.finite.mpr
  intro d
  obtain ⟨T,ht⟩ := thresholds_iff.mp h (d+1)
  apply Edge.stabilize (T:=T)
  intro i hi he
  have hx := ht.all (i:=i) (j:=i+d) hi (by omega) (by omega) (Eq.symm he)
  rw [Hit,Delta.Same,show i+P+d=i+d+P by omega]
  exact hx.symm

theorem Prev.unique (h : Prev f i j) (g : Prev f i k) : j=k := by
  by_cases hx : j<k
  · exact False.elim (g.clear j h.order hx h.same.symm)
  by_cases hy : k<j
  · exact False.elim (h.clear k g.order hy g.same.symm)
  omega

theorem discard (f : Nat → α) (T : Nat) :
    ∃ B, ∀ i j, B≤j → Prev f i j → T≤i := by
  have hx (i : Nat) : ∃ B, ∀ j, B≤j → ¬Prev f i j := by
    by_cases he : ∃ j, Prev f i j
    · obtain ⟨k,hk⟩ := he
      refine ⟨k+1,?_⟩
      intro j hj hh
      have := hk.unique hh
      omega
    exact ⟨0,fun j _ hh => he ⟨j,hh⟩⟩
  obtain ⟨B,hb⟩ := Blink.union (Prev f) (List.range T) hx
  refine ⟨B,?_⟩
  intro i j hj hh
  by_cases hi : i<T
  · exact False.elim (hb i (List.mem_range.mpr hi) j hj hh)
  omega

def Keeps (f : Nat → α) (P T : Nat) :=
  ∀ i j, T≤i → Prev f i j → f (i+P)=f (j+P)

def NoOlder (f : Nat → α) (P T : Nat) :=
  ∀ j, T≤j → ∀ d, Seen f j d → Seen f (j+P) d

def Exact (f : Nat → α) (P T : Nat) :=
  ∀ j, T≤j → ∀ d, (Seen f j d ↔ Seen f (j+P) d)

theorem Keeps.noOlder (h : Keeps f P T) : ∃ B, NoOlder f P B := by
  obtain ⟨B,hb⟩ := discard f T
  refine ⟨B,?_⟩
  intro j hj d he
  obtain ⟨i,hi,hd⟩ := he.prev
  have := hi.order
  exact ⟨i+P,by omega,by omega,h i j (hb i j hj hi) hi⟩

theorem Exact.keeps (h : Exact f P T) : Keeps f P T := by
  intro i j hi he
  have := he.order
  exact (he.transfer (P:=P) (h j (by omega) _).mp (h j (by omega) _).mpr).same

end LangtonsAnt.SignTrace.Grid.Local.Recall
