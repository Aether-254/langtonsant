import CriticalSwing

/-!
# From separate prefix estimates to one uniform gap

The starting boards in these pointwise tests are not required to
have finite support. For a single given orbit use the recentered
limit states, not just its individual actual snapshots.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s t : State} {m a b K D N : Nat}

def Mild (A : List Point) (t : State) (a b : Nat) : Prop :=
  ∃ K, ∀ n, a*inside A t n ≤ b*n+K

def Deficit (A : List Point) (t : State) (a b : Nat) : Prop :=
  ∃ n, a*inside A t n < b*n

theorem mild_iff (hb : 0<b) : Uniform m a b ↔
    ∀ t, Canonical t → ∀ A, A.length≤m → A.Nodup → Mild A t a b := by
  constructor
  · intro h t _ A hl _
    obtain ⟨K,hK⟩ := (affine_iff hb).mp h
    exact ⟨K,hK t A hl⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,A,hc,hl,hd,hu⟩ := (no_uniform hb).mp hn
    obtain ⟨K,hK⟩ := h _ hc _ hl hd
    obtain ⟨i,_,hi,_⟩ := hu.late hb 0 K 1
    exact Nat.not_lt_of_ge (hK i) hi

theorem deficit_iff (hb : 0<b) : Uniform m a b ↔
    ∀ t, Canonical t → ∀ A, A.length≤m → A.Nodup → Deficit A t a b := by
  rw [←Classical.not_not (a:=Uniform m a b),no_uniform hb]
  simp only [Deficit,Full,not_exists,not_and,Classical.not_forall,Nat.not_le]
  exact ⟨fun h t hc A => h t A hc,fun h t A hc => h t hc A⟩

theorem echo_mild_iff (hb : 0<b) : Along s m a b ↔
    ∀ t, Canonical t → Echo s t → ∀ A, A.length≤m → A.Nodup → Mild A t a b := by
  constructor
  · intro h t _ he A hl _
    obtain ⟨D,N,hd,hs⟩ := h
    exact ⟨a*N,relaxed hd (he.margin hs _ hl)⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,A,hc,he,hl,hd,hu⟩ := (no_along hb).mp hn
    obtain ⟨K,hK⟩ := h _ hc he _ hl hd
    obtain ⟨i,_,hi,_⟩ := hu.late hb 0 K 1
    exact Nat.not_lt_of_ge (hK i) hi

theorem echo_deficit_iff (hb : 0<b) : Along s m a b ↔
    ∀ t, Canonical t → Echo s t → ∀ A, A.length≤m → A.Nodup → Deficit A t a b := by
  rw [←Classical.not_not (a:=Along s m a b),no_along hb]
  simp only [Deficit,Full,not_exists,not_and,Classical.not_forall,Nat.not_le]
  exact ⟨fun h t hc he A => h t A hc he,fun h t A hc he => h t hc he A⟩

theorem first_budget (hb : 0<b) (hs : ∀ t, Margin t m a b D N) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ A, A.length=m+1 → A.Nodup →
        A⊆probes t (N+1) → t.pos∈A → Deficit A t a b := by
  constructor
  · intro h t hc A hl hn _ _
    exact (deficit_iff hb).mp h t hc _ (Nat.le_of_eq hl) hn
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,A,hc,⟨hl,hd,hp,_⟩,hu,_⟩ := critical hb hs hn
    have ht : Tall A t a b 1 := fun n _ => hu n
    obtain ⟨n,hn⟩ := h t hc A hl hd hp (ht.start hb (by decide))
    exact Nat.not_lt_of_ge (hu n) hn

theorem first_check (hb : 0<b) (hk : check m a b K=true) :
    Uniform (m+1) a b ↔
      ∀ t, Canonical t → ∀ A, A.length=m+1 → A.Nodup →
        A⊆probes t (onset m a b K+1) → t.pos∈A → Deficit A t a b :=
  first_budget hb (fun t _ hl _ => ((check_iff hb).mp hk).strict hb t hl)

end
end LangtonsAnt.RangePower.Root.Adaptive
