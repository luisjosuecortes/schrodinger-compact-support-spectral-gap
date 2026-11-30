import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact algebraic components of the zero-energy transfer-matrix argument.
The analytic transfer construction and spectral asymptotics are not formalized here. -/

namespace CampaignII

/-- The determinant-one transfer matrix has a strictly positive impedance discriminant. -/
theorem impedance_discriminant (A B C D : ℝ) (hdet : A*D-B*C=1) :
    (A+D)^2-4*B*C=(A-D)^2+4 := by nlinarith

theorem impedance_discriminant_pos (A B C D : ℝ) (hdet : A*D-B*C=1) :
    0 < (A+D)^2-4*B*C := by
  rw [impedance_discriminant A B C D hdet]
  nlinarith [sq_nonneg (A-D)]

/-- Multiplication by zero-energy free propagators on both sides preserves determinant. -/
theorem zero_energy_padding_det (A B C D p q : ℝ) :
    (A+q*C)*(D+p*C)-(B+p*A+q*D+p*q*C)*C=A*D-B*C := by ring

/-- The translated endpoint combination in the gap constant is independent of padding. -/
theorem zero_energy_padding_invariant (A C D l r p q : ℝ) :
    (A+q*C)-(D+p*C)-((l-p)+(r+q))*C=A-D-(l+r)*C := by ring

/-- The squared separation of two real impedance roots, from their sum and product. -/
theorem impedance_root_separation (A B C D u v : ℝ)
    (hdet : A*D-B*C=1) (hsum : C*(u+v)=-(A+D))
    (hprod : C*u*v=B) :
    C^2*(u-v)^2=(A-D)^2+4 := by
  have hsum2 : (C*(u+v))^2=(A+D)^2 := by rw [hsum]; ring
  have hprod2 : C^2*u*v=B*C := by
    calc
      _ = (C*u*v)*C := by ring
      _ = _ := by rw [hprod]
  calc
    C^2*(u-v)^2=(C*(u+v))^2-4*(C^2*u*v) := by ring
    _=(A+D)^2-4*B*C := by rw [hsum2,hprod2]; ring
    _=(A-D)^2+4 := impedance_discriminant A B C D hdet

#print axioms impedance_discriminant
#print axioms impedance_discriminant_pos
#print axioms zero_energy_padding_det
#print axioms zero_energy_padding_invariant
#print axioms impedance_root_separation

end CampaignII
