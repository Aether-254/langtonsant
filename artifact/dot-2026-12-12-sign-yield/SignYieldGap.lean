import SignYieldCharge

/-!
# A common positive deficit against limits and against distant windows

Each source start a is fixed first; C may depend on a. Against limit
orbits every start b and length n work. In the source itself every
length n has its own distant cutoff for b.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Behind (s z : State) (D a b n C : Nat) :=
  D*size s a n + n ≤ D*size z b n + C

structure Deficit (s : State) (D a C : Nat) : Prop where
  limits : ∀ z, Cluster s z → ∀ b n, Behind s z D a b n C
  far : ∀ n, ∃ B, ∀ b, B≤b → Behind s s D a b n C

theorem Loss.lower (h : Loss s P D a C) (he : quota s P a n ≤ size z b n + (P-1)) :
    Behind s z D a b n (C+D*(P-1)) := by
  have hx := Nat.mul_le_mul_left D he
  rw [Nat.mul_add] at hx
  have := h n
  unfold Behind
  omega

theorem Loss.deficit (hl : Loss s P D a C) (h : Stable s P) (hp : 0<P) :
    Deficit s D a (C+D*(P-1)) := by
  constructor
  · exact fun _ hz b n => hl.lower (limit_floor h hp hz a b n)
  intro n
  obtain ⟨B,hb⟩ := late_floor h hp n
  exact ⟨B,fun b hh => hl.lower (hb b hh a)⟩

theorem deficit (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ ∀ a, ∃ C, Deficit s D a C := by
  obtain ⟨D,hd,hh⟩ := lost hs h hp hu
  refine ⟨D,hd,?_⟩
  intro a
  obtain ⟨C,hc⟩ := hh a
  exact ⟨_,hc.deficit h hp⟩

def Tracks (s z : State) (a b : Nat) :=
  ∀ d, 0<d → ∀ B, ∃ n, B≤n ∧ d*size z b n ≤ d*size s a n+n

def Follows (s : State) (a : Nat) :=
  ∀ d, 0<d → ∀ B, ∃ n, B≤n ∧
    ∀ T, ∃ b, T≤b ∧ d*size s b n ≤ d*size s a n+n

def AtSlope (s : State) (P a : Nat) :=
  ∀ d, 0<d → ∀ B, ∃ m, B≤m ∧ d*(m*rate s P) ≤ d*size s a (m*P)+m*P

theorem gap {x y : Nat} (h : D*x+n≤D*y+C)
    (hh : (2*D)*y≤(2*D)*x+n) : n≤2*C := by
  rw [Nat.mul_assoc,Nat.mul_assoc] at hh
  omega

theorem Deficit.no_tracks (h : Deficit s D a C) (hd : 0<D)
    (hz : Cluster s z) (b : Nat) : ¬Tracks s z a b := by
  intro he
  obtain ⟨n,hn,hh⟩ := he (2*D) (by omega) (2*C+1)
  have := gap (h.limits z hz b n) hh
  omega

theorem Deficit.no_follows (h : Deficit s D a C) (hd : 0<D) : ¬Follows s a := by
  intro he
  obtain ⟨n,hn,hh⟩ := he (2*D) (by omega) (2*C+1)
  obtain ⟨B,hb⟩ := h.far n
  obtain ⟨b,ht,hf⟩ := hh B
  have := gap (hb b ht) hf
  omega

theorem Loss.no_slope (h : Loss s P D a C) (hd : 0<D) (hp : 0<P) :
    ¬AtSlope s P a := by
  intro he
  obtain ⟨m,hm,hh⟩ := he (2*D) (by omega) (2*C+1)
  have hx := h (m*P)
  rw [blocks] at hx
  have := gap hx hh
  have := Nat.le_mul_of_pos_right m hp
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
