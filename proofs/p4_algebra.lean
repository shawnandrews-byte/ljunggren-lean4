theorem p4_algebra (q Pf Pa Pb Pc Gb Gc Ga Cp Cab Xb Xc Xa : ℤ)
    (hpow : Pa = Pb * Pc)
    (h1 : q ^ 4 ∣ Xb * Pf - Pb * (Pf + q ^ 3 * Gb))
    (h2 : q ^ 4 ∣ Xc * Pf - Pc * (Pf + q ^ 3 * Gc))
    (h3 : q ^ 4 ∣ Xa * Pf - Pa * (Pf + q ^ 3 * Ga))
    (hex : Cp * (Xb * Xc) = Cab * Xa) :
    q ^ 4 ∣ (Cp * (Pf + q ^ 3 * (Gb + Gc)) - Cab * (Pf + q ^ 3 * Ga)) * (Pa * Pf) := by
  have k1 : q ^ 4 ∣ Cp * ((Xb * Pf) * (Xc * Pf))
      - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))) := by
    have h := dvd_mul_sub_mul h1 h2
    have e : (Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))
        = (Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)) := rfl
    have := h.mul_left Cp
    have e2 : Cp * ((Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        = Cp * ((Xb * Pf) * (Xc * Pf)) - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))) := by
      ring
    rwa [e2] at this
  have k2 : q ^ 4 ∣ Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by
    have h := (h3.mul_right Pf).mul_left Cab
    have e : Cab * ((Xa * Pf - Pa * (Pf + q ^ 3 * Ga)) * Pf)
        = Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by ring
    rwa [e] at h
  have hzero : Cp * ((Xb * Pf) * (Xc * Pf)) - Cab * ((Xa * Pf) * Pf) = 0 := by
    linear_combination Pf ^ 2 * hex
  have k3 : q ^ 4 ∣ Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
      - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by
    have h := dvd_sub k1 k2
    have e : Cp * ((Xb * Pf) * (Xc * Pf)) - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        - (Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf))
        = -(Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
            - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf)) := by linear_combination hzero
    rw [e] at h
    exact (dvd_neg).mp h
  have e2 : (Cp * (Pf + q ^ 3 * (Gb + Gc)) - Cab * (Pf + q ^ 3 * Ga)) * (Pa * Pf)
      = (Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf)) - q ^ 4 * (q ^ 2 * Cp * Pa * Gb * Gc) := by
    first
      | linear_combination (-(Cp * (Pf + q ^ 3 * Gb) * (Pf + q ^ 3 * Gc))) * hpow
      | linear_combination (Cp * (Pf + q ^ 3 * Gb) * (Pf + q ^ 3 * Gc)) * hpow
  rw [e2]
  exact dvd_sub k3 ⟨q ^ 2 * Cp * Pa * Gb * Gc, rfl⟩
