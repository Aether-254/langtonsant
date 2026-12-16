import BasinFloodCharge

/-!
# Count columns, not pairs of visits

The roster contains exactly the columns in the indicated extended
slab with a witnessed diameter-nine pair strictly before the target.
Many choices of the witnessing pair never duplicate a column.
-/
namespace LangtonsAnt.Basin.Flood
open Grid Cone.Shelf

def Nine (s : State) (N : Nat) (c : Int) : Prop :=
  ∃ i j, i<j ∧ j<N ∧ (run s i).pos.1=c ∧ (run s j).pos.1=c ∧
    ((run s j).pos.2-(run s i).pos.2).natAbs=9

def Roster (s : State) (N : Nat) (A B : Int) (W : List Int) : Prop :=
  W.Nodup ∧ ∀ c, c∈W ↔ A≤c ∧ c<B+12 ∧ Nine s N c

def Limit (s : State) (N : Nat) (A B : Int) : Prop :=
  ∀ x, A≤x → x<B+12 → Wharf.Slim s N x 9

structure Slab (s : State) (N : Nat) (A B : Int) (W : List Int) : Prop where
  west : s.pos.1<A
  white : Clear s A
  target : B+12≤(run s N).pos.1
  cap : Limit s N A B
  listed : ∀ c, A≤c → c<B+12 → Nine s N c → c∈W

variable {s : State} {N : Nat} {A B t : Int} {W : List Int}

theorem roster (s : State) (N : Nat) (A B : Int) : ∃ W, Roster s N A B W := by
  let P := fun c : Int => A≤c ∧ c<B+12 ∧ Nine s N c
  have aux (m : Nat) : ∃ W : List Int, W.Nodup ∧ ∀ c, c∈W ↔ c<A+m ∧ P c := by
    induction m with
    | zero =>
      refine ⟨[],.nil,?_⟩
      intro c
      constructor
      · intro h;contradiction
      rintro ⟨h,h',_⟩
      omega
    | succ m ih =>
      obtain ⟨W,hn,hw⟩ := ih
      by_cases ht : P (A+m)
      · have hh : A+(m:Int)∉W := by intro hm;have := ((hw _).mp hm).1;omega
        refine ⟨(A+m)::W,List.nodup_cons.mpr ⟨hh,hn⟩,?_⟩
        intro c
        rw [List.mem_cons,hw]
        constructor
        · rintro (rfl|⟨h₁,h₂⟩)
          · exact ⟨by omega,ht⟩
          exact ⟨by omega,h₂⟩
        rintro ⟨h₁,h₂⟩
        by_cases hh : c=A+m
        · exact .inl hh
        exact .inr ⟨by omega,h₂⟩
      refine ⟨W,hn,?_⟩
      intro c
      rw [hw]
      constructor
      · exact fun h => ⟨by omega,h.2⟩
      rintro ⟨h₁,h₂⟩
      have hh : c≠A+m := fun he => ht (he ▸ h₂)
      exact ⟨by omega,h₂⟩
  obtain ⟨W,hn,hw⟩ := aux (B+12-A).toNat
  exact ⟨W,hn,fun c => (hw c).trans ⟨And.right,fun h => ⟨by omega,h⟩⟩⟩

theorem Slab.bad (h : Slab s N A B W) (hl : A≤t) (hu : t≤B)
    (hg : Cone.Shelf.Gap s N t) : due W (t-2)+6≤due W t := by
  obtain ⟨i,j,hi,hj,h₀,h₁,hp,hy⟩ := hg
  let c := (run s i).pos.1
  have hc : A≤c := by unfold c;omega
  have hc' : c<B+12 := by unfold c;omega
  have h₂ : Hit s N c (run s i).pos.2 := ⟨i,by omega,rfl⟩
  have h₃ : Hit s N c (run s j).pos.2 := ⟨j,hj,Prod.ext hp.symm rfl⟩
  have h₄ := h.cap c hc hc' h₂ h₃
  have h₅ := h.cap c hc hc' h₃ h₂
  exact due_window (h.listed c hc hc' ⟨i,j,hi,hj,rfl,hp.symm,by omega⟩) h₀ h₁

end LangtonsAnt.Basin.Flood
