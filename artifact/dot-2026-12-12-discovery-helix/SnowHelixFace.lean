import SnowHelixPrice

/-!
# Contacts on the 7/11 and upper supporting lines

At the odd counts where the final contact is available the
upper face has exactly two points. At B=4,6 keep the list as
a measurement test, without a new realizability assumption.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)

variable {B p q n V : Nat}

theorem middle (h : Square.Window B p q) :
    Best B p q n V ↔ Realized B n V ∧
      ((n=Rise.time B ∧ V=Rise.count B) ∨
      (7*q=11*p ∧ Rise.Face B n V) ∨
      (Square.scale B*p=Square.top B*q ∧ Square.Earlier B n V)) := by
  have ht := h.hi
  have ha : Realized B (Rise.time B) (Rise.count B) := Rise.sample h.lo (by omega)
  constructor
  · rintro ⟨⟨f,hd,hf,rfl⟩,hg⟩
    have := hg _ _ ha
    have hs := Square.blend h f hd hf n
    exact ⟨⟨f,hd,hf,rfl⟩,hs.2.mp (by omega)⟩
  · rintro ⟨⟨f,hd,hf,rfl⟩,he⟩
    have := (Square.blend h f hd hf n).2.mpr he
    refine ⟨⟨f,hd,hf,rfl⟩,?_⟩
    rintro i _ ⟨g,hg,hb,rfl⟩
    have := (Square.blend h g hg hb i).1
    omega

theorem base_face (hb : 0<B) (ht : B≤15) (hq : 0<q) (hl : 7*q=11*p) :
    Best B p q n V ↔ Rise.Face B n V := by
  have hg : Square.scale B*p<Square.top B*q := by
    unfold Square.scale Square.top
    split <;> omega
  have hd := Rise.data hb (by omega : B≤16)
  rw [middle (show Square.Window B p q from ⟨hb,ht,hq,by omega,by omega⟩)]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩|⟨_,ha⟩|⟨he,_⟩⟩
    · exact ⟨Rise.index B,hd.member,hd.clock,hd.volume⟩
    · exact ha
    omega
  · intro he
    refine ⟨?_,.inr (.inl ⟨hl,he⟩)⟩
    obtain ⟨k,⟨hu,hk⟩,hn,hv⟩ := he
    obtain ⟨f,hf,hb',hr,_⟩ := (Offsets.sixteen hb (by omega) (n:=n) (V:=V)).mpr
      ⟨k,hu,hk,hn,hv⟩
    exact ⟨f,hf,hb',hr⟩

theorem contact_odd (hf : Square.Fine B) (hi : Full B) (hq : 0<q) (hl : 4*p=3*q) :
    Best B p q n V ↔
    n=Rise.time B ∧ V=Rise.count B ∨ n=z B ∧ V=z B := by
  have hB := hf.1
  have hm := hf.2
  have hw : Square.Window B p q := by
    refine ⟨by omega,by omega,hq,by omega,?_⟩
    unfold Square.scale Square.top
    rw [ite_eq_left hf,ite_eq_left hf,hl]
    exact Nat.le_refl _
  have hx : Square.Earlier B n V ↔ n=z B ∧ V=z B := by
    have hs : z B+4=Rise.time B := by
      unfold z Rise.time Rise.index
      rw [ite_eq_right (by omega : B≠0),ite_eq_left (by omega : B≤13)]
      omega
    unfold Square.Earlier
    rw [ite_eq_left hf]
    omega
  rw [middle hw,hx]
  constructor
  · rintro ⟨_,ha|⟨he,_⟩|⟨_,hz⟩⟩
    · exact .inl ha
    · omega
    exact .inr hz
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨Rise.sample hw.lo (by omega),.inl ⟨rfl,rfl⟩⟩
    · have he : Square.scale B*p=Square.top B*q := by
        unfold Square.scale Square.top
        rw [ite_eq_left hf,ite_eq_left hf,hl]
      exact ⟨hi,.inr (.inr ⟨he,rfl,rfl⟩)⟩

theorem contact_even (hb : B=4 ∨ B=6) (hq : 0<q) (hl : 3*p=2*q) :
    Best B p q n V ↔ Realized B n V ∧
      ∃ j, j≤3 ∧ n+3*j=Rise.time B ∧ V+2*j=Rise.count B := by
  have hf : ¬Square.Fine B := by unfold Square.Fine;omega
  have he : Square.scale B*p=Square.top B*q := by
    unfold Square.scale Square.top
    rw [ite_eq_right hf,ite_eq_right hf,hl]
  have hw : Square.Window B p q := ⟨by omega,by omega,hq,by omega,by omega⟩
  have hd : Rise.count B+3=Rise.time B := by
    rcases hb with rfl|rfl <;> rfl
  rw [middle hw,Square.Earlier,ite_eq_right hf]
  constructor
  · rintro ⟨hr,⟨hn,hv⟩|⟨he',_⟩|⟨_,j,_,hu,hn,hv⟩⟩
    · exact ⟨hr,0,by omega,by omega,by omega⟩
    · omega
    exact ⟨hr,j,by omega,hn,hv⟩
  · rintro ⟨hr,j,hj,hn,hv⟩
    by_cases hz : j=0
    · exact ⟨hr,.inl ⟨by omega,by omega⟩⟩
    exact ⟨hr,.inr (.inr ⟨he,j,by omega,by omega,hn,hv⟩)⟩

#print axioms middle
#print axioms base_face
#print axioms contact_odd
#print axioms contact_even
end LangtonsAnt.Oblique.Clock.Snow.Helix
