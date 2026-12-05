"""Horizons read as crossings: temperatures from regularity, the constant as a count, the Hubble sphere as its own horizon,
and where the entropy sits. Constants are CODATA 2018 and Planck 2018 values (from training); every number below is
computed from them here."""
import math

G, c, hbar, kB = 6.67430e-11, 299792458.0, 1.054571817e-34, 1.380649e-23
Msun = 1.98847e30
Mpc = 3.0856775814913673e22
H0 = 67.4e3 / Mpc                 # Planck 2018, s^-1
OmegaL = 0.6847
TCMB = 2.7255
lP = math.sqrt(hbar * G / c ** 3)

print("== The constant as a count")
Lam = 3 * OmegaL * H0 ** 2 / c ** 2
ell = math.sqrt(3 / Lam)
S_dS = math.pi * ell ** 2 / lP ** 2
print(f"Planck length {lP:.6e} m; Lambda = 3 Omega_L H0^2/c^2 = {Lam:.4e} m^-2")
print(f"Lambda lP^2 = {Lam * lP ** 2:.4e};  de Sitter radius sqrt(3/Lambda) = {ell:.4e} m")
print(f"horizon count S = pi ell^2/lP^2 = {S_dS:.4e};  3 pi / S = {3 * math.pi / S_dS:.4e} (= Lambda lP^2)")
rho_L = Lam * c ** 2 / (8 * math.pi * G)
rho_P = c ** 5 / (hbar * G ** 2)
print(f"vacuum density Lambda c^2/(8 pi G) = {rho_L:.4e} kg/m^3; in Planck densities {rho_L / rho_P:.4e}")

print("\n== Temperatures from regularity at the crossing, T = hbar kappa c/(2 pi kB)")
T_dS = hbar * c / (2 * math.pi * kB * ell)
print(f"de Sitter horizon (kappa = 1/ell): {T_dS:.4e} K;  CMB {TCMB} K is {TCMB / T_dS:.3e} times hotter")
for name, M in (("Sun", Msun), ("Sgr A* (4.30e6 Msun)", 4.30e6 * Msun), ("M87* (6.5e9 Msun)", 6.5e9 * Msun)):
    T = hbar * c ** 3 / (8 * math.pi * G * M * kB)
    S = 4 * math.pi * G * M ** 2 / (hbar * c)
    print(f"{name:>22}: r_s = {2 * G * M / c ** 2:.4e} m, T = {T:.4e} K, S/kB = {S:.4e}")
Mcross = hbar * c ** 3 / (8 * math.pi * G * kB * TCMB)
print(f"a hole is colder than the CMB above {Mcross:.4e} kg = {Mcross / 5.9722e24:.4f} Earth masses: every star-born hole absorbs")

print("\n== The Hubble sphere is its own horizon")
RH = c / H0
rho_c = 3 * H0 ** 2 / (8 * math.pi * G)
MH = 4 / 3 * math.pi * RH ** 3 * rho_c
print(f"R = c/H0 = {RH:.4e} m, critical density {rho_c:.4e} kg/m^3, mass inside {MH:.4e} kg")
print(f"2 G M / c^2 = {2 * G * MH / c ** 2:.4e} m;  ratio to R = {2 * G * MH / c ** 2 / RH:.12f}")

print("\n== Where the entropy sits in the Hubble sphere")
x = kB * TCMB / (hbar * c)
s_gamma = 4 * math.pi ** 2 / 45 * x ** 3          # photon entropy density / kB, two polarizations
n_gamma = 2 * 1.2020569031595942 / math.pi ** 2 * x ** 3
V = 4 / 3 * math.pi * RH ** 3
print(f"CMB photons {n_gamma:.4e} m^-3, entropy {s_gamma:.4e} kB m^-3; in the sphere {s_gamma * V:.4e} kB")
SgrA = 4 * math.pi * G * (4.30e6 * Msun) ** 2 / (hbar * c)
print(f"one Sgr A* holds {SgrA / (s_gamma * V):.2f} times the CMB's entropy in the whole sphere")
print(f"horizon bound: pi RH^2 / lP^2 = {math.pi * RH ** 2 / lP ** 2:.4e} kB")
