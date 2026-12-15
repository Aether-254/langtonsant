import CriticalEcho

/-!
# Critical obstructions have no unused sites

If the smaller budget has a strict upper margin, every member of a
critical patch carries a positive lower frequency and must already
occur by the onset of the smaller-budget bound.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s t : State} {A : List Point} {m a b M D N n : Nat}

def Margin (t : State) (m a b D N : Nat) : Prop :=
  ∀ B : List Point, B.length≤m → ∀ n≥N, D*(a*inside B t n)+n ≤ D*(b*n)

def Essential (A : List Point) (t : State) (m a D N : Nat) : Prop :=
  A.length=m ∧ A.Nodup ∧ A⊆probes t (N+1) ∧
    ∀ p∈A, ∀ n≥N, n ≤ D*(a*visits t n p)

theorem Echo.margin (he : Echo s t) (h : ∀ T B, B.length≤m →
    ∀ n≥N, D*(a*inside B (run s T) n)+n ≤ D*(b*n)) :
    Margin t m a b D N := by
  intro B hl n hn
  obtain ⟨T,_,C,hc,hu⟩ := he.transfer B n 0
  rw [←hu _ (Nat.le_refl _)]
  exact h T _ (hc ▸ hl) _ hn

theorem Tall.start (h : Tall A t a b M) (hb : 0<b) (hm : 0<M) : t.pos∈A := by
  apply Classical.byContradiction
  intro hn
  have hz : inside A t 1=0 := by
    rw [Phase.inside,Mouth.tally_step,ite_eq_right hn]
    rfl
  have hu := h 1 hm
  rw [hz,Nat.mul_zero,Nat.mul_one] at hu
  omega

theorem Tall.mass (h : Tall A t a b M) (hs : Margin t m a b D N) (ha : A.length≤m+1)
    (hn : N≤n) (hu : n≤M) (p : Point) (hp : p∈A) :
    n≤D*(a*visits t n p) := by
  have hl : (A.erase p).length≤m := by rw [List.length_erase_of_mem hp];omega
  have hc : inside A t n ≤ inside (A.erase p) t n + visits t n p := by
    unfold visits
    rw [Mouth.visits_eq]
    apply Mouth.tally_le
    intro q hq
    by_cases he : q=p
    · exact Or.inr he
    · exact Or.inl ((List.mem_erase_of_ne he).mpr hq)
  have ht := hs _ hl n hn
  have hv := Nat.mul_le_mul_left D
    (Nat.le_trans (h n hu) (Nat.mul_le_mul_left a hc))
  rw [Nat.mul_add,Nat.mul_add] at hv
  omega

private theorem shorter (h : ¬A.Nodup) : ∃ B, B.length<A.length ∧ A⊆B := by
  induction A with
  | nil => simp at h
  | cons p xs ih =>
    by_cases hp : p∈xs
    · exact ⟨xs,by simp,List.cons_subset.mpr ⟨hp,fun _ he => he⟩⟩
    obtain ⟨B,hb,hm⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨hp,hn⟩))
    exact ⟨p::B,by simpa using hb,List.cons_subset.mpr
      ⟨by simp,fun _ he => List.mem_cons_of_mem _ (hm he)⟩⟩

theorem Tall.size (h : Tall A t a b M) (hs : Margin t m a b D N) (ha : A.length≤m+1)
    (hm : N+1≤M) :
    A.length=m+1 ∧ A.Nodup ∧ A⊆probes t (N+1) := by
  have bad (B : List Point) (hl : B.length≤m) (hb : A⊆B) : False := by
    have hv : inside A t (N+1)≤inside B t (N+1) := Mouth.tally_mono (fun _ he => hb he) _ _
    exact incompatible (Nat.succ_pos _) (Nat.le_trans (h _ hm) (Nat.mul_le_mul_left _ hv))
      (hs _ hl _ (Nat.le_succ N))
  refine ⟨by apply Nat.le_antisymm ha;exact Nat.lt_of_not_ge (fun hl => bad A hl (fun _ he => he)),?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨B,hl,hb⟩ := shorter hn
    exact bad B (by omega) hb
  · intro p hp
    have hu := h.mass hs ha (Nat.le_succ _) hm p hp
    have ht : 0<visits t (N+1) p := by
      apply Nat.lt_of_not_ge
      intro hz
      rw [show visits t (N+1) p=0 by omega,Nat.mul_zero,Nat.mul_zero] at hu
      omega
    obtain ⟨i,hi,he⟩ := Mouth.Pocket.Ten.Track.seen_mem.mp (mem_sites ht)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩

theorem Full.essential (h : Full A t a b) (hs : Margin t m a b D N) (ha : A.length≤m+1) :
    Essential A t (m+1) a D N := by
  have hw (i : Nat) : Tall A t a b i := fun n _ => h n
  obtain ⟨hl,hn,hp⟩ := (hw _).size hs ha (Nat.le_refl _)
  exact ⟨hl,hn,hp,fun p hq n ht => (hw n).mass hs ha ht (Nat.le_refl _) p hq⟩

end
end LangtonsAnt.RangePower.Root.Adaptive
