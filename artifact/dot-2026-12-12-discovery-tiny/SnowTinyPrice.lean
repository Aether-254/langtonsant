import SnowTinyStems

/-!
# Exact support above 7/11 for zero, one or two initial black sites

The two extremizers are (t,m) and (z,z). At the breakpoint there
is exactly one more possible winning pair, and only for B=2.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny
open Survey

def Joint (B n V : Nat) :=
  (n=t B ∧ V=m B) ∨ (n=z B ∧ V=z B) ∨ (B=2 ∧ n=13 ∧ V=12)

variable {B n V p q C : Nat}

theorem joint (hb : B≤2) :
    (Realized B n V ∧ b B*V=a B*n+z B) ↔ Joint B n V := by
  constructor
  · rintro ⟨h,he⟩
    rcases (upper hb h).2.mp he with ht|hz|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl ht
    · exact .inr (.inl hz)
    · exact .inr (.inr ⟨rfl,rfl,rfl⟩)
    exact (missing h).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨last _,vertex hb⟩
    · exact ⟨first hb,by rw [b,Nat.succ_mul]⟩
    exact ⟨extra,rfl⟩

theorem left (hb : B≤2) (hq : 0<q) (hl : 7*q≤11*p) (hh : b B*p≤a B*q)
    (h : Realized B n V) :
    q*V+p*t B≤p*n+q*m B ∧
    (q*V+p*t B=p*n+q*m B ↔ n=t B ∧ V=m B ∨ b B*p=a B*q ∧ Joint B n V) := by
  obtain ⟨hu,he⟩ := lower hb h
  have hc := vertex hb
  have hs := (upper hb h).1
  have ht : b B*V+a B*t B≤a B*n+b B*m B := by omega
  have hg := Square.sandwich (by decide : 0<11) (show 0<b B from Nat.succ_pos _) hq
    hl hh hu ht
  rw [he] at hg
  have hj : b B*V+a B*t B=a B*n+b B*m B ↔ Joint B n V := by
    rw [←joint hb]
    exact ⟨fun hx => ⟨h,by omega⟩,fun ⟨_,hx⟩ => by omega⟩
  rw [hj] at hg
  refine ⟨hg.1,hg.2.trans ?_⟩
  constructor
  · rintro (h₁|⟨_,h₂⟩|h₃)
    · exact .inl h₁
    · exact .inl h₂
    exact .inr h₃
  · rintro (h₁|h₂)
    · exact .inl h₁
    exact .inr (.inr h₂)

theorem right (hb : B≤2) (hq : 0<q) (hl : a B*q≤b B*p) (hh : p≤q)
    (h : Realized B n V) :
    q*V+p*z B≤p*n+q*z B ∧
    (q*V+p*z B=p*n+q*z B ↔
      n=z B ∧ V=z B ∨ a B*q=b B*p ∧ Joint B n V ∨ p=q ∧ V=n) := by
  have hv : V≤n := by
    obtain ⟨f,_,_,rfl⟩ := h
    exact size _ _
  have hc : b B*z B=a B*z B+z B := by rw [b,Nat.succ_mul]
  have hs := (upper hb h).1
  have ht : b B*V+a B*z B≤a B*n+b B*z B := by omega
  have hj : b B*V+a B*z B=a B*n+b B*z B ↔ Joint B n V := by
    rw [←joint hb]
    exact ⟨fun hx => ⟨h,by omega⟩,fun ⟨_,hx⟩ => by omega⟩
  have hg := Square.sandwich (show 0<b B from Nat.succ_pos _) (by decide : 0<1) hq
    hl (show 1*p≤1*q by omega) ht (show 1*V+1*z B≤1*n+1*z B by omega)
  rw [hj] at hg
  simp only [Nat.one_mul] at hg
  rw [show V+z B=n+z B ↔ V=n by omega] at hg
  exact hg

theorem fixed (hb : B≤2) (hq : 0<q) (hl : 7*q≤11*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔
    q*m B≤p*t B+C ∧ q*z B≤p*z B+C := by
  constructor
  · intro h
    obtain ⟨f,hd,hf,hv⟩ := last B
    obtain ⟨g,he,hg,hw⟩ := first hb
    have h₁ := h f hd hf (t B)
    have h₂ := h g he hg (z B)
    rw [hv] at h₁
    rw [hw] at h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨ha,hb'⟩ f hd hf n
    have h : Realized B n (reach f.toState n) := ⟨f,hd,hf,rfl⟩
    by_cases hm : q≤p
    · have := Nat.mul_le_mul hm (size f.toState n)
      omega
    rcases Nat.le_total (b B*p) (a B*q) with hx|hx
    · have := (left hb hq hl hx h).1
      omega
    · have := (right hb hq hx (by omega) h).1
      omega

#print axioms joint
#print axioms left
#print axioms right
#print axioms fixed
end LangtonsAnt.Oblique.Clock.Snow.Tiny
